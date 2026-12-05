module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Naoki Marumo, Takeru Matsuda, and Yuto Miyatake, "Modelling the discretization error of initial
value problems using the Wishart distribution", arXiv:2306.04084 (v1),
https://arxiv.org/abs/2306.04084v1. Original paper copyright (c) 2023 Naoki Marumo, Takeru Matsuda,
and Yuto Miyatake, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Optimization.Conic.SymmFrobenius

import Mathlib.Data.EReal.BigOperators

/-!
# Rooted DAG Covariance Estimation Problem and Precision Reformulation

This module formalizes the rooted directed acyclic graph (DAG) setup, strongly connected component
(SCC) condensation reduction (Footnote 1), vertex-arc incidence algebra, primal covariance
estimation problem `(4)`, extended-real precision reformulation `(5)` on both `Matrix` and
`Matrix.SymmFrobenius`, and uniqueness of the primal minimizer from Section 3 of Naoki Marumo,
Takeru Matsuda, and Yuto Miyatake, *Modelling the discretization error of initial value problems
using the Wishart distribution* (`arXiv:2306.04084v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2306_04084`.

- **Rooted DAG structure & SCC condensation**: `IsRootedDag`, `IsRootedDag.isLoopless`,
  `IsRootedDag.not_adj_zero`, `IsRootedDag.exists_adj_of_ne_zero`,
  `eq_of_stronglyConnectedComponent_eq_of_adj_le`, `monotone_along_adj_iff_exists_condensation`,
  `condensation_isAcyclic_and_reachable`, `dagPrimalFeasible_condensation_iff`.
- **Vertex-arc incidence & walk telescoping**: `instFintypeArcSet` (scoped), `digraphIncidence`,
  `digraphIncidence_fst_of_isLoopless`, `digraphIncidence_snd_of_isLoopless`,
  `digraphIncidence_of_ne`, `digraphIncidence_zero_of_isRootedDag`, `sum_digraphIncidence_smul_eq`,
  `sum_digraphIncidence_smul_symmFrobenius_eq`, `sum_trace_mul_sum_digraphIncidence`,
  `walkEdgeCount`, `sum_walkEdgeCount_smul_digraphIncidence`.
- **DAG primal problem, precision reformulation, and uniqueness**: `dagPrimalFeasible`,
  `posDef_of_dagPrimalFeasible`, `dagPrimalObj`, `psdIndicatorEReal`, `dagPrecisionObj`,
  `dagPrecision_of_dagPrimalFeasible`, `dagPrimalFeasible_of_dagPrecisionObj_lt_top`,
  `dagPrimal_iff_dagPrecision`, `eq_of_isMinOn_dagPrimalObj`, `dagPrecisionSymmObj`,
  `dagPrecisionSymmObj_eq_dagPrecisionObj`, `isSymm_of_dagPrecisionObj_lt_top`,
  `dagPrimal_iff_dagPrecisionSymm`.

## Source correspondence

- `arxiv_v2.tex` (`arXiv:2306.04084v1`, Section 3):
  - Lines 346–348, 379, footnote on line 528: `IsRootedDag`, `IsRootedDag.not_adj_zero`,
    `IsRootedDag.exists_adj_of_ne_zero`, `digraphIncidence`, `sum_digraphIncidence_smul_eq`,
    `sum_trace_mul_sum_digraphIncidence`.
  - Line 346 Footnote 1 (SCC condensation reduction): `monotone_along_adj_iff_exists_condensation`,
    `condensation_isAcyclic_and_reachable`, `dagPrimalFeasible_condensation_iff`.
  - Lines 453–458 (path-update incidence telescoping): `walkEdgeCount`,
    `sum_walkEdgeCount_smul_digraphIncidence`.
  - Lines 349–363: `dagPrimalFeasible`, `posDef_of_dagPrimalFeasible`,
    `dagPrimalObj`.
  - Lines 367–394: `psdIndicatorEReal`, `dagPrecisionObj`,
    `dagPrecision_of_dagPrimalFeasible`, `dagPrimalFeasible_of_dagPrecisionObj_lt_top`,
    `dagPrimal_iff_dagPrecision`, `eq_of_isMinOn_dagPrimalObj`, `dagPrecisionSymmObj`,
    `dagPrimal_iff_dagPrecisionSymm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_04084

noncomputable section

open Finset Function Relation
open scoped MatrixOrder

/-! ### Rooted Directed Acyclic Graphs -/

section RootedDag

/-- A digraph `G` on `Fin (n + 1)` is a rooted DAG if `G` is acyclic and every vertex is reachable
from the root `0`. -/
def IsRootedDag {n : ℕ} (G : Digraph (Fin (n + 1))) : Prop :=
  G.IsAcyclic ∧ ∀ v : Fin (n + 1), ReflTransGen G.Adj 0 v

/-- Definitional unfolding of `IsRootedDag`. -/
theorem isRootedDag_def {n : ℕ} (G : Digraph (Fin (n + 1))) :
    IsRootedDag G = (G.IsAcyclic ∧ ∀ v : Fin (n + 1), ReflTransGen G.Adj 0 v) :=
  (rfl)

/-- Characterization of `IsRootedDag`. -/
@[simp, grind =]
theorem isRootedDag_iff {n : ℕ} {G : Digraph (Fin (n + 1))} :
    IsRootedDag G ↔ G.IsAcyclic ∧ ∀ v : Fin (n + 1), ReflTransGen G.Adj 0 v :=
  .rfl

/-- Every rooted DAG is loopless. -/
theorem IsRootedDag.isLoopless {n : ℕ} {G : Digraph (Fin (n + 1))} (hG : IsRootedDag G) :
    G.IsLoopless :=
  hG.1.isLoopless

/-- In a rooted DAG on `Fin (n + 1)`, no directed arc enters the root `0`. -/
theorem IsRootedDag.not_adj_zero {n : ℕ} {G : Digraph (Fin (n + 1))} (hG : IsRootedDag G) :
    ∀ i : Fin (n + 1), ¬ G.Adj i 0 :=
  fun i hi ↦ hG.1 0 (TransGen.tail' (hG.2 i) hi)

/-- In a rooted DAG on `Fin (n + 1)`, every non-root vertex has at least one incoming arc. -/
theorem IsRootedDag.exists_adj_of_ne_zero {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) :
    ∀ v : Fin (n + 1), v ≠ 0 → ∃ u : Fin (n + 1), G.Adj u v := by
  intro v hv
  cases hG.2 v with
  | refl => exact (hv rfl).elim
  | @tail u _ _ huv => exact ⟨u, huv⟩

end RootedDag

/-! ### Strongly Connected Component Condensation Reduction (Section 3, Footnote 1) -/

section Condensation

/-- Any map `Q : V → α` into a partial order that is monotone along arcs of `D` is constant on
strongly connected components of `D`. -/
theorem eq_of_stronglyConnectedComponent_eq_of_adj_le {V α : Type*} [PartialOrder α]
    {D : Digraph V} {Q : V → α} (hmono : ∀ u v, D.Adj u v → Q u ≤ Q v) {u v : V}
    (hscc : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u =
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) :
    Q u = Q v := by
  have hreach : ∀ {a b : V}, ReflTransGen D.Adj a b → Q a ≤ Q b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @tail c d _ hcd ih => exact ih.trans (hmono c d hcd)
  obtain ⟨huv, hvu⟩ := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hscc
  exact le_antisymm (hreach huv) (hreach hvu)

/-- A map `Q : V → α` into a partial order is monotone along all arcs of an arbitrary (possibly
cyclic) digraph `D` if and only if it factors through a map `Qbar` on the acyclic condensation
`D.condensation` that is monotone along all condensation arcs. -/
theorem monotone_along_adj_iff_exists_condensation {V α : Type*} [PartialOrder α]
    (D : Digraph V) (Q : V → α) :
    (∀ u v, D.Adj u v → Q u ≤ Q v) ↔
      ∃ Qbar : (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) → α,
        (∀ v, Q v = Qbar (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v)) ∧
        ∀ C₁ C₂, D.condensation.Adj C₁ C₂ → Qbar C₁ ≤ Qbar C₂ := by
  let mk := @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩
  have hsurj := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩
  constructor
  · intro hmono
    let Qbar : (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) → α :=
      fun C ↦ Q (Classical.choose (hsurj C))
    refine ⟨Qbar, fun v ↦ ?_, fun C₁ C₂ hC ↦ ?_⟩
    · exact eq_of_stronglyConnectedComponent_eq_of_adj_le hmono
        (Classical.choose_spec (hsurj (mk v))).symm
    · obtain ⟨-, u, v, hu, hv, huv⟩ := (Digraph.condensation_adj D C₁ C₂).mp hC
      have hmk₁ : mk (Classical.choose (hsurj C₁)) = mk u :=
        (Classical.choose_spec (hsurj C₁)).trans hu.symm
      have hmk₂ : mk v = mk (Classical.choose (hsurj C₂)) :=
        hv.trans (Classical.choose_spec (hsurj C₂)).symm
      calc
        Qbar C₁ = Q u := eq_of_stronglyConnectedComponent_eq_of_adj_le hmono hmk₁
        _ ≤ Q v := hmono u v huv
        _ = Qbar C₂ := eq_of_stronglyConnectedComponent_eq_of_adj_le hmono hmk₂
  · rintro ⟨Qbar, hQ, hC⟩ u v huv
    rw [hQ u, hQ v]
    by_cases hEq : mk u = mk v
    · dsimp only [mk] at hEq
      rw [hEq]
    · exact hC _ _ ((Digraph.condensation_adj D _ _).mpr ⟨hEq, u, v, rfl, rfl, huv⟩)

/-- For any digraph `D` where every vertex is reachable from a root `r`, `D.condensation` is
acyclic and every strongly connected component is reachable from the root component. -/
theorem condensation_isAcyclic_and_reachable {V : Type*} (D : Digraph V) (r : V)
    (hreach : ∀ v : V, ReflTransGen D.Adj r v) :
    D.condensation.IsAcyclic ∧
      ∀ C : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩,
        ReflTransGen D.condensation.Adj
          (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ r) C := by
  refine ⟨D.isAcyclic_condensation, fun C ↦ ?_⟩
  obtain ⟨v, rfl⟩ := @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩ C
  exact D.reflTransGen_condensation_iff_le.mpr
    (Digraph.stronglyConnectedComponent_mk_le_mk_iff.mpr (hreach v))

end Condensation

/-! ### Vertex–Arc Incidence Algebra -/

section Incidence

/-- Classical `Fintype` instance on `G.arcSet` for a digraph on a finite vertex type, scoped to
`Papers.arxiv_2306_04084`. -/
scoped instance instFintypeArcSet {V : Type*} [Fintype V] (G : Digraph V) : Fintype G.arcSet := by
  classical
  exact Fintype.ofFinite G.arcSet

/-- Vertex-arc incidence coefficient `b_{v,e}` of a digraph `G` on `Fin (n + 1)`: `+1` if `v` is
the tail `e.1.1`, `-1` if `v` is the head `e.1.2` (with `v ≠ e.1.1`), and `0` otherwise. -/
def digraphIncidence {n : ℕ} (G : Digraph (Fin (n + 1))) (v : Fin (n + 1)) (e : G.arcSet) : ℝ :=
  if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0

/-- Definitional unfolding of `digraphIncidence`. -/
theorem digraphIncidence_def {n : ℕ} (G : Digraph (Fin (n + 1))) (v : Fin (n + 1))
    (e : G.arcSet) :
    digraphIncidence G v e = if v = e.1.1 then 1 else if v = e.1.2 then -1 else 0 :=
  (rfl)

private lemma digraphIncidence_eq_sub_of_isLoopless {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (v : Fin (n + 1)) (e : G.arcSet) :
    digraphIncidence G v e = (if v = e.1.1 then 1 else 0) - (if v = e.1.2 then 1 else 0) := by
  have hne : e.1.1 ≠ e.1.2 := hG.ne_of_adj e.2
  rw [digraphIncidence_def]
  split_ifs with h1 h2
  · exact (hne (h1.symm.trans h2)).elim
  · ring
  · ring
  · ring

/-- In a loopless digraph, the incidence of an arc `e` at its tail `e.1.1` equals `1`. -/
@[simp]
theorem digraphIncidence_fst_of_isLoopless {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (e : G.arcSet) : digraphIncidence G e.1.1 e = 1 := by
  have hne : e.1.1 ≠ e.1.2 := hG.ne_of_adj e.2
  simp [digraphIncidence_eq_sub_of_isLoopless hG, hne]

/-- In a loopless digraph, the incidence of an arc `e` at its head `e.1.2` equals `-1`. -/
@[simp]
theorem digraphIncidence_snd_of_isLoopless {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (e : G.arcSet) : digraphIncidence G e.1.2 e = -1 := by
  have hne : e.1.2 ≠ e.1.1 := (hG.ne_of_adj e.2).symm
  simp [digraphIncidence_def, hne]

/-- The incidence of an arc `e` at any vertex distinct from both endpoints vanishes. -/
theorem digraphIncidence_of_ne {n : ℕ} (G : Digraph (Fin (n + 1))) {v : Fin (n + 1)} {e : G.arcSet}
    (h₁ : v ≠ e.1.1) (h₂ : v ≠ e.1.2) : digraphIncidence G v e = 0 := by
  simp [digraphIncidence_def, h₁, h₂]

/-- In a rooted DAG, the incidence of an arc `e` at the root `0` is `1` if `e.1.1 = 0` and `0`
otherwise. -/
theorem digraphIncidence_zero_of_isRootedDag {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) (e : G.arcSet) :
    digraphIncidence G 0 e = if e.1.1 = 0 then 1 else 0 := by
  have hne : (0 : Fin (n + 1)) ≠ e.1.2 := fun h ↦ hG.not_adj_zero e.1.1 (h ▸ e.2)
  by_cases h1 : e.1.1 = 0
  · simp [digraphIncidence_def, h1]
  · have h1' : (0 : Fin (n + 1)) ≠ e.1.1 := Ne.symm h1
    simp [digraphIncidence_def, h1, h1', hne]

/-- In a loopless digraph, summing `digraphIncidence G v e • P v` over all vertices `v` yields
`P e.1.1 - P e.1.2`. -/
theorem sum_digraphIncidence_smul_eq {p n : ℕ} {G : Digraph (Fin (n + 1))} (hG : G.IsLoopless)
    (e : G.arcSet) (P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    ∑ v : Fin (n + 1), digraphIncidence G v e • P v = P e.1.1 - P e.1.2 := by
  simp_rw [digraphIncidence_eq_sub_of_isLoopless hG, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- Symmetric Frobenius-space version of `sum_digraphIncidence_smul_eq`:
`∑ v, digraphIncidence G v e • P v = P e.1.1 - P e.1.2` in `Matrix.SymmFrobenius (Fin p)`. -/
theorem sum_digraphIncidence_smul_symmFrobenius_eq {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) (e : G.arcSet) (P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p)) :
    ∑ v : Fin (n + 1), digraphIncidence G v e • P v = P e.1.1 - P e.1.2 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp only [map_sum, map_smul, map_sub]
  exact sum_digraphIncidence_smul_eq hG e (fun v ↦ (P v).toMatrix)

/-- Discrete summation-by-parts / adjoint identity between arc incidence differences and vertex
incidence sums under the Frobenius trace pairing. -/
theorem sum_trace_mul_sum_digraphIncidence {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (Y : G.arcSet → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    ∑ e : G.arcSet, (Y e * ∑ v : Fin (n + 1), digraphIncidence G v e • P v).trace =
      ∑ v : Fin (n + 1), ((∑ e : G.arcSet, digraphIncidence G v e • Y e) * P v).trace := by
  have hL : ∀ e : G.arcSet, (Y e * ∑ v : Fin (n + 1), digraphIncidence G v e • P v).trace =
      ∑ v : Fin (n + 1), digraphIncidence G v e * (Y e * P v).trace := fun e ↦ by
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hR : ∀ v : Fin (n + 1),
      ((∑ e : G.arcSet, digraphIncidence G v e • Y e) * P v).trace =
        ∑ e : G.arcSet, digraphIncidence G v e * (Y e * P v).trace := fun v ↦ by
    rw [Matrix.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  simp_rw [hL, hR]
  exact Finset.sum_comm

end Incidence

/-! ### Directed Walk Edge Multiplicity and Telescoping -/

section WalkEdgeCount

/-- Number of times a directed walk `w` traverses each arc `e : G.arcSet`. -/
def walkEdgeCount {n : ℕ} {G : Digraph (Fin (n + 1))} {u v : Fin (n + 1)}
    (w : TauCeti.ArrowWalk G.AdjHom u v) (e : G.arcSet) : ℕ :=
  @Quiver.Path.rec (Fin (n + 1)) ⟨G.AdjHom⟩ u
    (fun _ _ ↦ G.arcSet → ℕ)
    (fun _ ↦ 0)
    (fun {x y} _ h count ↦ Function.update count ⟨(x, y), h.down⟩ (count ⟨(x, y), h.down⟩ + 1))
    v w e

/-- Edge multiplicity along the zero-length walk vanishes for every arc. -/
@[simp]
theorem walkEdgeCount_nil {n : ℕ} {G : Digraph (Fin (n + 1))} (u : Fin (n + 1)) (e : G.arcSet) :
    walkEdgeCount (TauCeti.ArrowWalk.nil (Q := G.AdjHom) u) e = 0 :=
  (rfl)

/-- Appending an arc `(x, v)` increments its multiplicity by `1` and leaves all other arcs
unchanged. -/
@[simp]
theorem walkEdgeCount_cons {n : ℕ} {G : Digraph (Fin (n + 1))} {u x v : Fin (n + 1)}
    (q : TauCeti.ArrowWalk G.AdjHom u x) (h : G.AdjHom x v) (e : G.arcSet) :
    walkEdgeCount (q.cons h) e =
      Function.update (walkEdgeCount q) ⟨(x, v), h.down⟩
        (walkEdgeCount q ⟨(x, v), h.down⟩ + 1) e :=
  (rfl)

private lemma sum_walkEdgeCount_smul_digraphIncidence_eq_sub {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {s v : Fin (n + 1)} (w : TauCeti.ArrowWalk G.AdjHom s v)
    (u : Fin (n + 1)) :
    ∑ e : G.arcSet, (walkEdgeCount w e : ℝ) * digraphIncidence G u e =
      (if u = s then 1 else 0) - (if u = v then 1 else 0) := by
  refine @Quiver.Path.rec (Fin (n + 1)) ⟨G.AdjHom⟩ s
    (fun z q ↦ ∑ e : G.arcSet, (walkEdgeCount q e : ℝ) * digraphIncidence G u e =
      (if u = s then 1 else 0) - (if u = z then 1 else 0))
    (by simp)
    (fun {x y} q h ih ↦ ?_)
    v w
  have hstep : ∀ e : G.arcSet,
      (walkEdgeCount (TauCeti.ArrowWalk.cons q h) e : ℝ) * digraphIncidence G u e =
        (walkEdgeCount q e : ℝ) * digraphIncidence G u e +
          (if e = ⟨(x, y), h.down⟩ then digraphIncidence G u ⟨(x, y), h.down⟩ else 0) := by
    intro e
    rw [walkEdgeCount_cons]
    by_cases he : e = ⟨(x, y), h.down⟩
    · subst he
      simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte]
      ring
    · simp [he]
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  simp only [↓reduceIte, ih, digraphIncidence_eq_sub_of_isLoopless hG u ⟨(x, y), h.down⟩]
  ring

/-- Along any directed walk `w` from `0` to `v ≠ 0` in a loopless digraph, the incidence-weighted
arc multiplicity sum equals `1` at `0`, `-1` at `v`, and `0` at all intermediate vertices. -/
theorem sum_walkEdgeCount_smul_digraphIncidence {n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : G.IsLoopless) {v : Fin (n + 1)} (hv : v ≠ 0)
    (w : TauCeti.ArrowWalk G.AdjHom 0 v) (u : Fin (n + 1)) :
    ∑ e : G.arcSet, (walkEdgeCount w e : ℝ) * digraphIncidence G u e =
      if u = 0 then 1 else if u = v then -1 else 0 := by
  rw [sum_walkEdgeCount_smul_digraphIncidence_eq_sub hG w u]
  split_ifs with h0 hv_eq
  · exact (hv (hv_eq.symm.trans h0)).elim
  · ring
  · ring
  · ring

end WalkEdgeCount

/-! ### DAG Primal Problem and Extended-Real Precision Reformulation -/

section DagOptimization

/-- Primal feasibility for the DAG covariance estimation problem: `Q 0 = Γ`, each `Q v` is
positive semidefinite, and `Q u ≤ Q v` in the Loewner order along every directed arc `(u, v)`. -/
def dagPrimalFeasible {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Q 0 = Γ ∧ (∀ v, (Q v).PosSemidef) ∧ (∀ u v, G.Adj u v → Q u ≤ Q v)

/-- Definitional unfolding of `dagPrimalFeasible`. -/
theorem dagPrimalFeasible_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (Γ : Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalFeasible G Γ Q =
      (Q 0 = Γ ∧ (∀ v, (Q v).PosSemidef) ∧ (∀ u v, G.Adj u v → Q u ≤ Q v)) :=
  (rfl)

/-- Characterization of `dagPrimalFeasible`. -/
@[simp, grind =]
theorem dagPrimalFeasible_iff {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {Γ : Matrix (Fin p) (Fin p) ℝ} {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} :
    dagPrimalFeasible G Γ Q ↔
      Q 0 = Γ ∧ (∀ v, (Q v).PosSemidef) ∧ (∀ u v, G.Adj u v → Q u ≤ Q v) :=
  .rfl

/-- In a rooted DAG with positive-definite root covariance `Γ`, every primal-feasible family `Q`
satisfies `Γ ≤ Q v` and `(Q v).PosDef` at all vertices `v`. -/
theorem posDef_of_dagPrimalFeasible {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ : dagPrimalFeasible G Γ Q) :
    ∀ v : Fin (n + 1), Γ ≤ Q v ∧ (Q v).PosDef := by
  have hle : ∀ v : Fin (n + 1), Γ ≤ Q v := fun v ↦ by
    induction hG.2 v with
    | refl => exact hQ.1 ▸ le_rfl
    | @tail u w _ huw ih => exact le_trans ih (hQ.2.2 u w huw)
  intro v
  refine ⟨hle v, ?_⟩
  simpa only [add_sub_cancel] using hΓ.add_posSemidef (Matrix.le_iff.mp (hle v))

/-- Footnote 1 condensation equivalence for an arbitrary (possibly cyclic) digraph `G`: `Q` is
primal-feasible on `G` if and only if it factors through a covariance assignment `Qbar` on
`G.condensation` satisfying the root condition and condensation Loewner monotonicity. -/
theorem dagPrimalFeasible_condensation_iff {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (Γ : Matrix (Fin p) (Fin p) ℝ) (Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalFeasible G Γ Q ↔
      ∃ Qbar :
          (@Quiver.StronglyConnectedComponent (Fin (n + 1)) ⟨G.AdjHom⟩) →
            Matrix (Fin p) (Fin p) ℝ,
        (∀ v, Q v = Qbar (@Quiver.StronglyConnectedComponent.mk _ ⟨G.AdjHom⟩ v)) ∧
        Qbar (@Quiver.StronglyConnectedComponent.mk _ ⟨G.AdjHom⟩ 0) = Γ ∧
        (∀ C, (Qbar C).PosSemidef) ∧
        ∀ C₁ C₂, G.condensation.Adj C₁ C₂ → Qbar C₁ ≤ Qbar C₂ := by
  constructor
  · rintro ⟨hQ0, hQpsd, hQmono⟩
    obtain ⟨Qbar, hfac, hC⟩ := (monotone_along_adj_iff_exists_condensation G Q).mp hQmono
    refine ⟨Qbar, hfac, ?_, fun C ↦ ?_, hC⟩
    · rw [← hfac 0, hQ0]
    · obtain ⟨v, rfl⟩ :=
        @Quiver.StronglyConnectedComponent.mk_surjective (Fin (n + 1)) ⟨G.AdjHom⟩ C
      rw [← hfac v]
      exact hQpsd v
  · rintro ⟨Qbar, hfac, hroot, hCpsd, hC⟩
    refine ⟨(hfac 0).trans hroot, fun v ↦ (hfac v) ▸ hCpsd _, ?_⟩
    exact (monotone_along_adj_iff_exists_condensation G Q).mpr ⟨Qbar, hfac, hC⟩

/-- Primal objective function for the DAG covariance estimation problem. -/
def dagPrimalObj {p n : ℕ} (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ i : Fin n, k i * (-Real.log (Q i.succ)⁻¹.det + (S i * (Q i.succ)⁻¹).trace)

/-- Definitional unfolding of `dagPrimalObj`. -/
theorem dagPrimalObj_def {p n : ℕ} (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    dagPrimalObj k S Q =
      ∑ i : Fin n, k i * (-Real.log (Q i.succ)⁻¹.det + (S i * (Q i.succ)⁻¹).trace) :=
  (rfl)

/-- Extended-real indicator function of the positive-semidefinite matrix cone: `0` when
`X.PosSemidef`, and `⊤` otherwise. -/
def psdIndicatorEReal {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) : EReal := by
  classical
  exact if X.PosSemidef then 0 else ⊤

/-- Definitional unfolding of `psdIndicatorEReal`. -/
theorem psdIndicatorEReal_def {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) [Decidable X.PosSemidef] :
    psdIndicatorEReal X = if X.PosSemidef then 0 else ⊤ := by
  dsimp [psdIndicatorEReal]
  congr!

/-- Evaluation of `psdIndicatorEReal` on a positive-semidefinite matrix. -/
@[simp, grind =]
theorem psdIndicatorEReal_of_posSemidef {p : ℕ} {X : Matrix (Fin p) (Fin p) ℝ}
    (hX : X.PosSemidef) : psdIndicatorEReal X = 0 := by
  classical simp [psdIndicatorEReal, hX]

/-- Evaluation of `psdIndicatorEReal` on a non-positive-semidefinite matrix. -/
@[simp, grind =]
theorem psdIndicatorEReal_of_not_posSemidef {p : ℕ} {X : Matrix (Fin p) (Fin p) ℝ}
    (hX : ¬ X.PosSemidef) : psdIndicatorEReal X = ⊤ := by
  classical simp [psdIndicatorEReal, hX]

/-- `psdIndicatorEReal` never takes the value `⊥`. -/
@[simp]
theorem psdIndicatorEReal_ne_bot {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    psdIndicatorEReal X ≠ ⊥ := by
  by_cases hX : X.PosSemidef
  · rw [psdIndicatorEReal_of_posSemidef hX]; exact EReal.coe_ne_bot 0
  · rw [psdIndicatorEReal_of_not_posSemidef hX]; exact top_ne_bot

/-- `psdIndicatorEReal X < ⊤` if and only if `X` is positive semidefinite. -/
theorem psdIndicatorEReal_lt_top_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    psdIndicatorEReal X < ⊤ ↔ X.PosSemidef := by
  by_cases hX : X.PosSemidef
  · rw [psdIndicatorEReal_of_posSemidef hX]; exact ⟨fun _ ↦ hX, fun _ ↦ EReal.coe_lt_top 0⟩
  · simp [hX]

/-- `psdIndicatorEReal X = ⊤` if and only if `X` is not positive semidefinite. -/
theorem psdIndicatorEReal_eq_top_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ) :
    psdIndicatorEReal X = ⊤ ↔ ¬ X.PosSemidef := by
  by_cases hX : X.PosSemidef
  · rw [psdIndicatorEReal_of_posSemidef hX]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top 0), fun h ↦ absurd hX h⟩
  · simp [hX]

/-- Extended-real objective function of the precision-matrix reformulation (`P v = (Q v)⁻¹`). -/
def dagPrecisionObj {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) : EReal :=
  ∑ i : Fin n,
      (k i : EReal) * (Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal)) +
    ∑ e : G.arcSet, psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v)

/-- Definitional unfolding of `dagPrecisionObj`. -/
theorem dagPrecisionObj_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ) :
    dagPrecisionObj G k S P =
      ∑ i : Fin n,
          (k i : EReal) *
            (Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal)) +
        ∑ e : G.arcSet, psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v) :=
  (rfl)

private lemma posDef_inv_inv {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosDef) :
    (A⁻¹)⁻¹ = A := by
  let _ : Invertible A := hA.isUnit.invertible
  exact Matrix.inv_inv_of_invertible A

private lemma dagPrecisionObj_eq_coe_of_posDef {p n : ℕ} {G : Digraph (Fin (n + 1))}
    {k : Fin n → ℝ} {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ}
    (hP : ∀ v : Fin (n + 1), (P v).PosDef)
    (hE : ∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef) :
    dagPrecisionObj G k S P =
      ((∑ i : Fin n, k i * (-Real.log (P i.succ).det + (S i * P i.succ).trace) : ℝ) : EReal) := by
  rw [dagPrecisionObj_def]
  have hterm : ∀ i : Fin n,
      (k i : EReal) * (Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal)) =
        ((k i * (-Real.log (P i.succ).det + (S i * P i.succ).trace) : ℝ) : EReal) := fun i ↦ by
    rw [Matrix.negLogDetEReal_of_posDef (hP i.succ), ← EReal.coe_add, ← EReal.coe_mul]
  have hind :
      ∑ e : G.arcSet, psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ psdIndicatorEReal_of_posSemidef (hE e)
  simp_rw [hterm, hind, add_zero]
  exact (EReal.coe_finsetSum Finset.univ
    (fun i ↦ k i * (-Real.log (P i.succ).det + (S i * P i.succ).trace))).symm

/-- Forward precision-matrix transformation: any primal-feasible covariance family `Q` maps via
`P v = (Q v)⁻¹` to a positive-definite precision family satisfying `P 0 = Γ⁻¹`, arc-difference
positive semidefiniteness, and identical objective value. -/
theorem dagPrecision_of_dagPrimalFeasible {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQ : dagPrimalFeasible G Γ Q) :
    let P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q v)⁻¹
    P 0 = Γ⁻¹ ∧ (∀ v, (P v).PosDef) ∧
      (∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef) ∧
      dagPrecisionObj G k S P = (dagPrimalObj k S Q : EReal) := by
  intro P
  have hQpd : ∀ v, (Q v).PosDef := fun v ↦ (posDef_of_dagPrimalFeasible hG hΓ hQ v).2
  have hP0 : P 0 = Γ⁻¹ := by simp [P, hQ.1]
  have hPpd : ∀ v, (P v).PosDef := fun v ↦ (hQpd v).inv
  have hPE : ∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef := by
    intro e
    rw [sum_digraphIncidence_smul_eq hG.isLoopless e P]
    exact Matrix.le_iff.mp ((hQpd e.1.1).inv_le_inv (hQ.2.2 e.1.1 e.1.2 e.2))
  refine ⟨hP0, hPpd, hPE, ?_⟩
  rw [dagPrecisionObj_eq_coe_of_posDef hPpd hPE, dagPrimalObj_def]

private lemma sum_ereal_ne_bot_and_lt_top_iff {α : Type*} (s : Finset α) (f : α → EReal)
    (hne : ∀ x ∈ s, f x ≠ ⊥) :
    (∑ x ∈ s, f x ≠ ⊥) ∧ ((∑ x ∈ s, f x < ⊤) ↔ ∀ x ∈ s, f x < ⊤) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t hat ih =>
    have ha : f a ≠ ⊥ := hne a (Finset.mem_insert_self a t)
    have ht : ∀ x ∈ t, f x ≠ ⊥ := fun x hx ↦ hne x (Finset.mem_insert_of_mem hx)
    obtain ⟨hsum_ne, hsum_lt⟩ := ih ht
    rw [Finset.sum_insert hat]
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨ha, hsum_ne⟩, ?_⟩
    rw [lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top₂ ha hsum_ne,
      ← lt_top_iff_ne_top, ← lt_top_iff_ne_top, hsum_lt, Finset.forall_mem_insert]

/-- Backward primal recovery: any precision family `P` with `P 0 = Γ⁻¹` and finite precision
objective (`dagPrecisionObj G k S P < ⊤`) is positive definite at every vertex and recovers via
`Q v = (P v)⁻¹` a primal-feasible covariance family with identical objective value. -/
theorem dagPrimalFeasible_of_dagPrecisionObj_lt_top {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hP0 : P 0 = Γ⁻¹)
    (hfin : dagPrecisionObj G k S P < ⊤) :
    let Q : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (P v)⁻¹
    (∀ v, (P v).PosDef) ∧ dagPrimalFeasible G Γ Q ∧
      dagPrecisionObj G k S P = (dagPrimalObj k S Q : EReal) := by
  intro Q
  let f : Fin n → EReal :=
    fun i ↦ (k i : EReal) * (Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal))
  let g : G.arcSet → EReal :=
    fun e ↦ psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v)
  have hf_ne_bot : ∀ i ∈ (Finset.univ : Finset (Fin n)), f i ≠ ⊥ := fun i _ ↦ by
    have hk_pos : (0 : EReal) < (k i : EReal) := EReal.coe_pos.mpr (hk i)
    have hadd : Matrix.negLogDetEReal (P i.succ) + ((S i * P i.succ).trace : EReal) ≠ ⊥ :=
      EReal.add_ne_bot_iff.mpr ⟨Matrix.negLogDetEReal_ne_bot _, EReal.coe_ne_bot _⟩
    rw [EReal.mul_ne_bot]
    exact ⟨.inl (EReal.coe_ne_bot _), .inr hadd, .inl (EReal.coe_ne_top _), .inl hk_pos.le⟩
  obtain ⟨hfsum_ne, hfsum_lt⟩ := sum_ereal_ne_bot_and_lt_top_iff Finset.univ f hf_ne_bot
  obtain ⟨hgsum_ne, hgsum_lt⟩ :=
    sum_ereal_ne_bot_and_lt_top_iff Finset.univ g fun _ _ ↦ psdIndicatorEReal_ne_bot _
  rw [dagPrecisionObj_def, lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top₂ hfsum_ne hgsum_ne,
    ← lt_top_iff_ne_top, ← lt_top_iff_ne_top] at hfin
  obtain ⟨hf_lt_top, hg_lt_top⟩ := hfin
  have hP_succ : ∀ i : Fin n, (P i.succ).PosDef := by
    intro i
    have hi_lt : f i < ⊤ := hfsum_lt.mp hf_lt_top i (Finset.mem_univ i)
    by_contra hnpd
    have htop : f i = ⊤ := by
      simp only [f, Matrix.negLogDetEReal_of_not_posDef hnpd, EReal.top_add_coe]
      exact EReal.coe_mul_top_of_pos (hk i)
    exact hi_lt.ne htop
  have hPE : ∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • P v).PosSemidef :=
    fun e ↦ (psdIndicatorEReal_lt_top_iff _).mp (hgsum_lt.mp hg_lt_top e (Finset.mem_univ e))
  have hPpd : ∀ v : Fin (n + 1), (P v).PosDef := fun v ↦ by
    cases v using Fin.cases with
    | zero => exact hP0 ▸ hΓ.inv
    | succ i => exact hP_succ i
  have hQ0 : Q 0 = Γ := by simp only [Q, hP0]; exact posDef_inv_inv hΓ
  have hQadj : ∀ u v, G.Adj u v → Q u ≤ Q v := fun u v huv ↦ by
    have hdiff : (P u - P v).PosSemidef := by
      simpa only [sum_digraphIncidence_smul_eq hG.isLoopless ⟨(u, v), huv⟩ P] using
        hPE ⟨(u, v), huv⟩
    exact (hPpd v).inv_le_inv (Matrix.le_iff.mpr hdiff)
  refine ⟨hPpd, ⟨hQ0, fun v ↦ (hPpd v).inv.posSemidef, hQadj⟩, ?_⟩
  rw [dagPrecisionObj_eq_coe_of_posDef hPpd hPE, dagPrimalObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Q, posDef_inv_inv (hPpd i.succ)]

/-- Equivalence between global optimality for the DAG primal problem and
global optimality for the precision-matrix reformulation. -/
theorem dagPrimal_iff_dagPrecision {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQHat : dagPrimalFeasible G Γ QHat) :
    IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat ↔
      IsMinOn (dagPrecisionObj G k S) {P | P 0 = Γ⁻¹} (fun v ↦ (QHat v)⁻¹) := by
  obtain ⟨_, _, _, hobjHat⟩ :=
    dagPrecision_of_dagPrimalFeasible hG hΓ hQHat (k := k) (S := S)
  constructor
  · intro hmin P hP0
    change P 0 = Γ⁻¹ at hP0
    dsimp only [Set.mem_ofPred_eq]
    by_cases hfin : dagPrecisionObj G k S P < ⊤
    · obtain ⟨_, hQfeas, hobj⟩ :=
        dagPrimalFeasible_of_dagPrecisionObj_lt_top hG hΓ hk hP0 hfin
      rw [hobjHat, hobj, EReal.coe_le_coe_iff]
      exact hmin hQfeas
    · rw [top_le_iff.mp (not_lt.mp hfin)]; exact le_top
  · intro hmin Q hQfeas
    obtain ⟨hP0, _, _, hobj⟩ := dagPrecision_of_dagPrimalFeasible hG hΓ hQfeas (k := k) (S := S)
    have hle := hmin (show (fun v ↦ (Q v)⁻¹) ∈ {P | P 0 = Γ⁻¹} from hP0)
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [hobjHat, hobj, EReal.coe_le_coe_iff] at hle
    exact hle

private lemma trace_mul_half_add_half {p : ℕ} (S A B : Matrix (Fin p) (Fin p) ℝ) :
    (S * ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)).trace =
      (1 / 2 : ℝ) * (S * A).trace + (1 / 2 : ℝ) * (S * B).trace := by
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- Uniqueness of the primal minimizer `Q` for the DAG covariance estimation problem, via strict
convexity of `-Real.log det` in the precision variable `P = Q⁻¹`. -/
theorem eq_of_isMinOn_dagPrimalObj {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {Q₁ Q₂ : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ}
    (hQ₁ : dagPrimalFeasible G Γ Q₁) (hQ₂ : dagPrimalFeasible G Γ Q₂)
    (hmin₁ : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} Q₁)
    (hmin₂ : IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} Q₂) :
    Q₁ = Q₂ := by
  by_contra hne
  have hQ₁pd : ∀ v, (Q₁ v).PosDef := fun v ↦ (posDef_of_dagPrimalFeasible hG hΓ hQ₁ v).2
  have hQ₂pd : ∀ v, (Q₂ v).PosDef := fun v ↦ (posDef_of_dagPrimalFeasible hG hΓ hQ₂ v).2
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hne
  rcases Fin.eq_zero_or_eq_succ v₀ with rfl | ⟨i₀, rfl⟩
  · exact hv₀ (hQ₁.1.trans hQ₂.1.symm)
  let P₁ : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q₁ v)⁻¹
  let P₂ : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (Q₂ v)⁻¹
  have hP_ne : P₁ i₀.succ ≠ P₂ i₀.succ := fun heq ↦ hv₀ <| by
    calc Q₁ i₀.succ = (P₁ i₀.succ)⁻¹ := (posDef_inv_inv (hQ₁pd i₀.succ)).symm
      _ = (P₂ i₀.succ)⁻¹ := by rw [heq]
      _ = Q₂ i₀.succ := posDef_inv_inv (hQ₂pd i₀.succ)
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  let PMid : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ :=
    fun v ↦ (1 / 2 : ℝ) • P₁ v + (1 / 2 : ℝ) • P₂ v
  have hPMid0 : PMid 0 = Γ⁻¹ := by
    simp only [PMid, P₁, P₂, hQ₁.1, hQ₂.1, ← add_smul, hs, one_smul]
  have hPMid_pd : ∀ v, (PMid v).PosDef :=
    fun v ↦ (((hQ₁pd v).inv).smul hh).add (((hQ₂pd v).inv).smul hh)
  have hPMid_edge :
      ∀ e : G.arcSet, (∑ v : Fin (n + 1), digraphIncidence G v e • PMid v).PosSemidef := by
    intro e
    have hsplit : ∑ v : Fin (n + 1), digraphIncidence G v e • PMid v =
        (1 / 2 : ℝ) • (∑ v : Fin (n + 1), digraphIncidence G v e • P₁ v) +
          (1 / 2 : ℝ) • (∑ v : Fin (n + 1), digraphIncidence G v e • P₂ v) := by
      simp_rw [PMid, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm _ (1 / 2 : ℝ)]
    rw [hsplit]
    exact ((dagPrecision_of_dagPrimalFeasible hG hΓ hQ₁ (k := k) (S := S)).2.2.1 e |>.smul
      hh.le).add ((dagPrecision_of_dagPrimalFeasible hG hΓ hQ₂ (k := k) (S := S)).2.2.1 e |>.smul
        hh.le)
  have hPMid_lt_top : dagPrecisionObj G k S PMid < ⊤ := by
    rw [dagPrecisionObj_eq_coe_of_posDef hPMid_pd hPMid_edge]; exact EReal.coe_lt_top _
  obtain ⟨_, hQMid_feas, _⟩ :=
    dagPrimalFeasible_of_dagPrecisionObj_lt_top hG hΓ hk hPMid0 hPMid_lt_top
  let QMid : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ := fun v ↦ (PMid v)⁻¹
  have hterm_le : ∀ i : Fin n,
      k i * (-Real.log (QMid i.succ)⁻¹.det + (S i * (QMid i.succ)⁻¹).trace) ≤
        (1 / 2 : ℝ) * (k i * (-Real.log (Q₁ i.succ)⁻¹.det + (S i * (Q₁ i.succ)⁻¹).trace)) +
          (1 / 2 : ℝ) * (k i * (-Real.log (Q₂ i.succ)⁻¹.det + (S i * (Q₂ i.succ)⁻¹).trace)) := by
    intro i
    rw [posDef_inv_inv (hPMid_pd i.succ)]
    have hlog := Matrix.neg_log_det_convex_combination_le
      (hQ₁pd i.succ).inv (hQ₂pd i.succ).inv hh.le hh.le hs
    have htr := trace_mul_half_add_half (S i) (P₁ i.succ) (P₂ i.succ)
    have hki : 0 < k i := hk i
    nlinarith
  have hterm_lt :
      k i₀ * (-Real.log (QMid i₀.succ)⁻¹.det + (S i₀ * (QMid i₀.succ)⁻¹).trace) <
        (1 / 2 : ℝ) * (k i₀ * (-Real.log (Q₁ i₀.succ)⁻¹.det + (S i₀ * (Q₁ i₀.succ)⁻¹).trace)) +
          (1 / 2 : ℝ) *
            (k i₀ * (-Real.log (Q₂ i₀.succ)⁻¹.det + (S i₀ * (Q₂ i₀.succ)⁻¹).trace)) := by
    rw [posDef_inv_inv (hPMid_pd i₀.succ)]
    have hlog := Matrix.neg_log_det_convex_combination_lt
      (hQ₁pd i₀.succ).inv (hQ₂pd i₀.succ).inv hP_ne hh hh hs
    have htr := trace_mul_half_add_half (S i₀) (P₁ i₀.succ) (P₂ i₀.succ)
    have hki : 0 < k i₀ := hk i₀
    nlinarith
  have hobj_lt : dagPrimalObj k S QMid <
      (1 / 2 : ℝ) * dagPrimalObj k S Q₁ + (1 / 2 : ℝ) * dagPrimalObj k S Q₂ := by
    simp only [dagPrimalObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
  have hle₁ : dagPrimalObj k S Q₁ ≤ dagPrimalObj k S QMid := hmin₁ hQMid_feas
  have hle₂ : dagPrimalObj k S Q₂ ≤ dagPrimalObj k S QMid := hmin₂ hQMid_feas
  linarith

/-- Symmetric Frobenius-space precision-matrix reformulation of `(5)` over
`P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p)`. -/
def dagPrecisionSymmObj {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p)) : EReal :=
  ∑ i : Fin n,
      (k i : EReal) *
        (Matrix.negLogDetEReal (P i.succ).toMatrix +
          (((S i * (P i.succ).toMatrix).trace : ℝ) : EReal)) +
    ∑ e : G.arcSet,
      psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v).toMatrix

/-- Definitional unfolding of `dagPrecisionSymmObj`. -/
theorem dagPrecisionSymmObj_def {p n : ℕ} (G : Digraph (Fin (n + 1))) (k : Fin n → ℝ)
    (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p)) :
    dagPrecisionSymmObj G k S P =
      ∑ i : Fin n,
          (k i : EReal) *
            (Matrix.negLogDetEReal (P i.succ).toMatrix +
              (((S i * (P i.succ).toMatrix).trace : ℝ) : EReal)) +
        ∑ e : G.arcSet,
          psdIndicatorEReal (∑ v : Fin (n + 1), digraphIncidence G v e • P v).toMatrix :=
  (rfl)

/-- `dagPrecisionSymmObj G k S P` coincides with
`dagPrecisionObj G k S (fun v ↦ (P v).toMatrix)`. -/
theorem dagPrecisionSymmObj_eq_dagPrecisionObj {p n : ℕ} (G : Digraph (Fin (n + 1)))
    (k : Fin n → ℝ) (S : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (P : Fin (n + 1) → Matrix.SymmFrobenius (Fin p)) :
    dagPrecisionSymmObj G k S P = dagPrecisionObj G k S (fun v ↦ (P v).toMatrix) := by
  rw [dagPrecisionSymmObj_def, dagPrecisionObj_def]
  simp only [map_sum, map_smul]

/-- Any precision family `P` with finite `dagPrecisionObj` and `P 0 = Γ⁻¹` is automatically
symmetric at every vertex. -/
theorem isSymm_of_dagPrecisionObj_lt_top {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {P : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hP0 : P 0 = Γ⁻¹)
    (hfin : dagPrecisionObj G k S P < ⊤) (v : Fin (n + 1)) :
    (P v).IsSymm := by
  obtain ⟨hPpd, _, _⟩ := dagPrimalFeasible_of_dagPrecisionObj_lt_top hG hΓ hk hP0 hfin
  exact Matrix.isHermitian_iff_isSymm.mp (hPpd v).isHermitian

/-- Equivalence between global optimality for the DAG primal problem `(4)` and global optimality
for the symmetric Frobenius precision problem `(5)` over
`Fin (n + 1) → Matrix.SymmFrobenius (Fin p)`. -/
theorem dagPrimal_iff_dagPrecisionSymm {p n : ℕ} {G : Digraph (Fin (n + 1))}
    (hG : IsRootedDag G) {Γ : Matrix (Fin p) (Fin p) ℝ} (hΓ : Γ.PosDef)
    {k : Fin n → ℝ} (hk : ∀ i, 0 < k i) {S : Fin n → Matrix (Fin p) (Fin p) ℝ}
    {QHat : Fin (n + 1) → Matrix (Fin p) (Fin p) ℝ} (hQHat : dagPrimalFeasible G Γ QHat) :
    IsMinOn (dagPrimalObj k S) {Q | dagPrimalFeasible G Γ Q} QHat ↔
      IsMinOn (dagPrecisionSymmObj G k S) {P | (P 0).toMatrix = Γ⁻¹}
        (fun v ↦ Matrix.SymmFrobenius.ofIsSymm (QHat v)⁻¹
          (Matrix.isHermitian_iff_isSymm.mp
            (posDef_of_dagPrimalFeasible hG hΓ hQHat v).2.inv.isHermitian)) := by
  let PHat : Fin (n + 1) → Matrix.SymmFrobenius (Fin p) := fun v ↦
    Matrix.SymmFrobenius.ofIsSymm (QHat v)⁻¹
      (Matrix.isHermitian_iff_isSymm.mp
        (posDef_of_dagPrimalFeasible hG hΓ hQHat v).2.inv.isHermitian)
  have hPHat_to : (fun v ↦ (PHat v).toMatrix) = fun v ↦ (QHat v)⁻¹ := by
    ext v i j; simp [PHat]
  rw [dagPrimal_iff_dagPrecision hG hΓ hk hQHat]
  constructor
  · intro hmin P hP0
    change (P 0).toMatrix = Γ⁻¹ at hP0
    have hle := hmin (show (fun v ↦ (P v).toMatrix) ∈ {P' | P' 0 = Γ⁻¹} from hP0)
    dsimp only [Set.mem_ofPred_eq] at hle ⊢
    rw [dagPrecisionSymmObj_eq_dagPrecisionObj, dagPrecisionSymmObj_eq_dagPrecisionObj, hPHat_to]
    exact hle
  · intro hmin P hP0
    change P 0 = Γ⁻¹ at hP0
    dsimp only [Set.mem_ofPred_eq]
    by_cases hfin : dagPrecisionObj G k S P < ⊤
    · have hPsymm : ∀ v, (P v).IsSymm := isSymm_of_dagPrecisionObj_lt_top hG hΓ hk hP0 hfin
      let PSymm : Fin (n + 1) → Matrix.SymmFrobenius (Fin p) :=
        fun v ↦ Matrix.SymmFrobenius.ofIsSymm (P v) (hPsymm v)
      have hPSymm0 : (PSymm 0).toMatrix = Γ⁻¹ := by simpa [PSymm] using hP0
      have hle := hmin hPSymm0
      dsimp only [Set.mem_ofPred_eq] at hle
      rw [dagPrecisionSymmObj_eq_dagPrecisionObj, dagPrecisionSymmObj_eq_dagPrecisionObj,
        hPHat_to] at hle
      simpa [PSymm] using hle
    · rw [top_le_iff.mp (not_lt.mp hfin)]; exact le_top

end DagOptimization

end

end Papers.arxiv_2306_04084
