module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Bérczi-Kovács, András Frank, "A
   network flow approach to a common generalization of Clar and Fries numbers",
   arXiv:2307.03285, https://arxiv.org/abs/2307.03285, DOI:
   https://doi.org/10.1016/j.disc.2024.114145. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.Potential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.TFAE
public import TauCeti.Combinatorics.Network.Reorient

import PaperLib.Combinatorics.Network.MinCostFlow
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Foundational Digraph Notation and Source-Sink Pair Characterizations

This module formalizes under standard Lean axioms the foundational digraph, circulation,
potential, circuit, cut, dicut-equivalence, and source-sink (so-si) pair characterizations of E.
Bérczi-Kovács and A. Frank, *A network flow approach to a common generalization of Clar and
Fries numbers* (`arXiv:2307.03285`), modeled on `TauCeti`'s arrow family `Q : V → V → Type*`.

## Main declarations

* `Papers.arxiv_2307_03285.setWeight`, `Papers.arxiv_2307_03285.Arc`,
  `Papers.arxiv_2307_03285.IsLoopless`, `Papers.arxiv_2307_03285.IsWeaklyConnected`,
  `Papers.arxiv_2307_03285.inDegreeSet`, `Papers.arxiv_2307_03285.outDegreeSet`,
  `Papers.arxiv_2307_03285.inWeight`, `Papers.arxiv_2307_03285.outWeight`,
  `Papers.arxiv_2307_03285.IsFeasibleCirculation`, `Papers.arxiv_2307_03285.IsSmallDropping`,
  `Papers.arxiv_2307_03285.IsFeasiblePotential`, `Papers.arxiv_2307_03285.IsCircuitWalk`,
  `Papers.arxiv_2307_03285.IsDiCircuitWalk`, `Papers.arxiv_2307_03285.graphCut`,
  `Papers.arxiv_2307_03285.isDiCircuitEquivReorientation_iff_inDegreeNode_eq`,
  `Papers.arxiv_2307_03285.isMinimalGraphCut_iff_induce_connected`,
  `Papers.arxiv_2307_03285.exists_partition_minimalGraphCut`, `Papers.arxiv_2307_03285.IsDicut`,
  `Papers.arxiv_2307_03285.IsDisjointDicutUnion`, `Papers.arxiv_2307_03285.IsSinkStable`,
  `Papers.arxiv_2307_03285.IsDicutEquivReorientation`, `Papers.arxiv_2307_03285.IsSourceStable`,
  `Papers.arxiv_2307_03285.IsSoSiPair`, `Papers.arxiv_2307_03285.IsResonant`,
  `Papers.arxiv_2307_03285.tfae_isSinkStable`,
  `Papers.arxiv_2307_03285.tfae_partition_dicutEquiv`,
  `Papers.arxiv_2307_03285.isDisjointDicutUnion_iff_exists_potential`,
  `Papers.arxiv_2307_03285.exists_feasible_potential_iff_forall_isCircuitWalk`,
  `Papers.arxiv_2307_03285.isSoSiPair_iff_exists_smallDropping`,
  `Papers.arxiv_2307_03285.tfae_isSoSiPair_of_isStableSet`,
  `Papers.arxiv_2307_03285.isSoSiPair_iff_isStableSet_and_circuit_bound`.

## Source correspondence
* `\label{subsec:notation}` (Section 1.1): subset sums, weak connectivity, degrees/weights,
  circulations, potentials, circuits/di-circuits, cuts/bonds, dicuts, dicut-equivalence,
  sink/source-stable sets, source-sink pairs, and resonant sets.
* `\label{sosichar}` (Section 3): Erdős–Frank–Kun disjoint-dicut lemma, extended
  Gallai tension lemma, and `\label{so-si.char}`.

## Formalization Notes
* `\label{so-si.char}` (Section 3): The preceding prose introduces $Y_{\mathrm{o}}$ and
  $Y_{\mathrm{i}}$ as disjoint stable sets, whereas the displayed theorem statement asks only for
  disjoint subsets of $V$. While **(A) $\Leftrightarrow$ (B)** holds unconditionally, **(C)
  $\Rightarrow$ (A)** requires stability of $Y_{\mathrm{o}}$ and $Y_{\mathrm{i}}$
  (`soSiCounterexample_not_isSoSiPair_of_circuit_bound`). Moreover, **(C)** requires the partition
  bound `incorrectArcs ∪ neutralArcs` (`soSiAlternatingFourCycle_isSoSiPair_and_not_correct_bound`).
-/
@[expose] public section
namespace Papers.arxiv_2307_03285
open Finset
/-! ### Subset weight sums, explicit arcs, looplessness, and weak connectivity -/
section BasicGraph
/-- Total weight $\widetilde{c}(X) = \sum_{s \in X} c(s)$ of a finite subset $X \subseteq S$. -/
def setWeight {S K : Type*} [AddCommMonoid K] (c : S → K) (X : Finset S) : K := ∑ s ∈ X, c s
theorem setWeight_def {S K : Type*} [AddCommMonoid K] (c : S → K) (X : Finset S) :
    setWeight c X = ∑ s ∈ X, c s := rfl
@[simp, grind =] theorem setWeight_empty {S K : Type*} [AddCommMonoid K] (c : S → K) :
    setWeight c ∅ = 0 := sum_empty
@[simp, grind =] theorem setWeight_singleton {S K : Type*} [AddCommMonoid K] (c : S → K) (s : S) :
    setWeight c {s} = c s := sum_singleton c s
@[simp] theorem setWeight_union_disjoint {S K : Type*} [AddCommMonoid K] [DecidableEq S]
    (c : S → K) {X Y : Finset S} (h : Disjoint X Y) :
    setWeight c (X ∪ Y) = setWeight c X + setWeight c Y := sum_union h
theorem setWeight_add {S K : Type*} [AddCommMonoid K] (c₁ c₂ : S → K) (X : Finset S) :
    setWeight (c₁ + c₂) X = setWeight c₁ X + setWeight c₂ X := sum_add_distrib
@[simp, grind =] theorem setWeight_zero {S K : Type*} [AddCommMonoid K] (X : Finset S) :
    setWeight (0 : S → K) X = 0 := sum_const_zero
/-- Bundled arc type $A = \Sigma_{u, v : V} Q(u, v)$ of an explicit arrow family `Q`. -/
abbrev Arc {V : Type*} (Q : V → V → Type*) : Type _ := Σ u v : V, Q u v
/-- An arrow family `Q` is *loopless* if no vertex admits a self-loop arrow. -/
def IsLoopless {V : Type*} (Q : V → V → Type*) : Prop := ∀ v : V, IsEmpty (Q v v)
theorem isLoopless_def {V : Type*} (Q : V → V → Type*) :
    IsLoopless Q = ∀ v : V, IsEmpty (Q v v) := rfl
@[simp, grind =] theorem isLoopless_iff {V : Type*} {Q : V → V → Type*} :
    IsLoopless Q ↔ ∀ v : V, IsEmpty (Q v v) := Iff.rfl
/-- Every arc in a loopless digraph has distinct tail and head vertices. -/
theorem ne_of_arc {V : Type*} {Q : V → V → Type*} (h : IsLoopless Q) {u v : V} (e : Q u v) :
    u ≠ v := fun huv ↦ (h u).false (huv ▸ e)
/-- Underlying undirected simple graph of an explicit arrow family `Q`. -/
def underlyingSimpleGraph {V : Type*} (Q : V → V → Type*) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (Nonempty (Q u v) ∨ Nonempty (Q v u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
@[simp, grind =] theorem underlyingSimpleGraph_adj {V : Type*} (Q : V → V → Type*) (u v : V) :
    (underlyingSimpleGraph Q).Adj u v ↔ u ≠ v ∧ (Nonempty (Q u v) ∨ Nonempty (Q v u)) := Iff.rfl
/-- A digraph `Q` is *weakly connected* if its underlying undirected simple graph is connected. -/
def IsWeaklyConnected {V : Type*} (Q : V → V → Type*) : Prop := (underlyingSimpleGraph Q).Connected
theorem isWeaklyConnected_def {V : Type*} (Q : V → V → Type*) :
    IsWeaklyConnected Q = (underlyingSimpleGraph Q).Connected := rfl
@[simp, grind =] theorem isWeaklyConnected_iff {V : Type*} {Q : V → V → Type*} :
    IsWeaklyConnected Q ↔ (underlyingSimpleGraph Q).Connected := Iff.rfl
/-- In a weakly connected digraph on $\ge 2$ vertices, every vertex has an incident arc. -/
theorem exists_incident_arc_of_isWeaklyConnected {V : Type*} [Fintype V] {Q : V → V → Type*}
    (hconn : IsWeaklyConnected Q) (hcard : 2 ≤ Fintype.card V) (v : V) :
    (∃ u : V, Nonempty (Q v u)) ∨ (∃ u : V, Nonempty (Q u v)) := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hvw⟩ := exists_ne v; obtain ⟨p⟩ := hconn.preconnected v w
  cases p with
  | nil => exact absurd rfl hvw.symm
  | @cons _ u _ hadj _ => exact hadj.2.elim (fun h ↦ .inl ⟨u, h⟩) (fun h ↦ .inr ⟨u, h⟩)
end BasicGraph
/-! ### Degrees, arc-sum weights, circulations, and feasible potentials -/
section DegreesAndCirculations
variable {V : Type*} {Q : V → V → Type*} {K : Type*}
section NodeWeights
variable [Fintype V] [∀ u v, Fintype (Q u v)]
/-- Total weight $\varrho_z(v)$ on arcs entering node $v$. -/
def inWeightNode [AddCommMonoid K] (z : TauCeti.Assignment Q K) (v : V) : K :=
  ∑ u : V, ∑ e : Q u v, z e
theorem inWeightNode_def [AddCommMonoid K] (z : TauCeti.Assignment Q K) (v : V) :
    inWeightNode z v = ∑ u : V, ∑ e : Q u v, z e := rfl
/-- Total weight $\delta_z(v)$ on arcs leaving node $v$. -/
def outWeightNode [AddCommMonoid K] (z : TauCeti.Assignment Q K) (v : V) : K :=
  ∑ u : V, ∑ e : Q v u, z e
theorem outWeightNode_def [AddCommMonoid K] (z : TauCeti.Assignment Q K) (v : V) :
    outWeightNode z v = ∑ u : V, ∑ e : Q v u, z e := rfl
/-- Node in-degree $\varrho_D(v)$ counting all arcs entering $v$. -/
def inDegreeNode (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (v : V) : ℕ :=
  inWeightNode (1 : TauCeti.Assignment Q ℕ) v
/-- Node out-degree $\delta_D(v)$ counting all arcs leaving $v$. -/
def outDegreeNode (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (v : V) : ℕ :=
  outWeightNode (1 : TauCeti.Assignment Q ℕ) v
/-- Excess at $v$ equals $\varrho_z(v) - \delta_z(v)$. -/
theorem excessAt_eq_inWeightNode_sub_outWeightNode [AddCommGroup K]
    (z : TauCeti.Assignment Q K) (v : V) :
    TauCeti.excessAt z v = inWeightNode z v - outWeightNode z v := TauCeti.excessAt_def z v
/-- An assignment $z$ is a circulation iff $\varrho_z(v) = \delta_z(v)$ at every node $v$. -/
theorem isCirculation_iff_inWeightNode_eq_outWeightNode [AddCommGroup K]
    (z : TauCeti.Assignment Q K) :
    TauCeti.IsCirculation z ↔ ∀ v : V, inWeightNode z v = outWeightNode z v := by
  simp only [TauCeti.isCirculation_iff, excessAt_eq_inWeightNode_sub_outWeightNode, sub_eq_zero]
/-- Over an ordered additive commutative group, $\varrho_z(v) = \delta_z(v)$ everywhere iff
$\varrho_z(v) \le \delta_z(v)$ everywhere. -/
theorem forall_inWeightNode_eq_outWeightNode_iff_le [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] (z : TauCeti.Assignment Q K) :
    (∀ v : V, inWeightNode z v = outWeightNode z v) ↔
      (∀ v : V, inWeightNode z v ≤ outWeightNode z v) := by
  refine ⟨fun h v ↦ (h v).le, fun hle v ↦ ?_⟩
  have hsum : ∑ w : V, (outWeightNode z w - inWeightNode z w) = 0 := by
    have hneg : ∑ w : V, -TauCeti.excessAt z w = 0 := by
      rw [sum_neg_distrib, TauCeti.sum_excessAt z, neg_zero]
    simpa only [excessAt_eq_inWeightNode_sub_outWeightNode, neg_sub] using hneg
  exact (sub_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun w _ ↦ sub_nonneg.mpr (hle w)).mp hsum v (mem_univ v))).symm
/-- A circulation $z$ is *$(f, g)$-feasible* if $f(e) \le z(e) \le g(e)$ on every arc $e$. -/
def IsFeasibleCirculation [AddCommGroup K] [Preorder K] (f g z : TauCeti.Assignment Q K) : Prop :=
  TauCeti.IsCirculation z ∧ z ∈ Set.Icc f g
theorem isFeasibleCirculation_def [AddCommGroup K] [Preorder K] (f g z : TauCeti.Assignment Q K) :
    IsFeasibleCirculation f g z = (TauCeti.IsCirculation z ∧ z ∈ Set.Icc f g) := rfl
@[simp, grind =] theorem isFeasibleCirculation_iff [AddCommGroup K] [Preorder K]
    {f g z : TauCeti.Assignment Q K} :
    IsFeasibleCirculation f g z ↔ TauCeti.IsCirculation z ∧ z ∈ Set.Icc f g := Iff.rfl
/-- Orthogonality $z \Delta_\pi = 0$ between circulations and coboundary tensions. -/
theorem circulation_potentialDiff_orthogonality [Ring K] {z : TauCeti.Assignment Q K}
    (hz : TauCeti.IsCirculation z) (π : V → K) :
    TauCeti.assignmentCost (TauCeti.potentialDiff π) z = 0 :=
  hz.assignmentCost_potentialDiff_eq_zero π
end NodeWeights

section SetWeights
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
/-- Weighted arc sum $\varrho_z(U)$ entering $U$ from $V \setminus U$. -/
def inWeight [AddCommMonoid K] (z : TauCeti.Assignment Q K) (U : Finset V) : K :=
  TauCeti.arrowSum z Uᶜ U
theorem inWeight_def [AddCommMonoid K] (z : TauCeti.Assignment Q K) (U : Finset V) :
    inWeight z U = TauCeti.arrowSum z Uᶜ U := rfl
/-- Weighted arc sum $\delta_z(U)$ leaving $U$ to $V \setminus U$. -/
def outWeight [AddCommMonoid K] (z : TauCeti.Assignment Q K) (U : Finset V) : K :=
  TauCeti.arrowSum z U Uᶜ
theorem outWeight_def [AddCommMonoid K] (z : TauCeti.Assignment Q K) (U : Finset V) :
    outWeight z U = TauCeti.arrowSum z U Uᶜ := rfl
/-- Number of arcs $\varrho_D(U)$ entering $U$ from $V \setminus U$. -/
def inDegreeSet (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (U : Finset V) : ℕ :=
  inWeight (1 : TauCeti.Assignment Q ℕ) U
theorem inDegreeSet_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (U : Finset V) :
    inDegreeSet Q U = inWeight (1 : TauCeti.Assignment Q ℕ) U := rfl
/-- Number of arcs $\delta_D(U)$ leaving $U$ to $V \setminus U$. -/
def outDegreeSet (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (U : Finset V) : ℕ :=
  outWeight (1 : TauCeti.Assignment Q ℕ) U
theorem outDegreeSet_def (Q : V → V → Type*) [∀ u v, Fintype (Q u v)] (U : Finset V) :
    outDegreeSet Q U = outWeight (1 : TauCeti.Assignment Q ℕ) U := rfl
/-- In a loopless digraph, $\varrho_z(\{v\}) = \varrho_z(v)$ holds for every node $v$. -/
theorem inWeight_singleton_eq_inWeightNode [AddCommMonoid K] (hloop : IsLoopless Q)
    (z : TauCeti.Assignment Q K) (v : V) : inWeight z {v} = inWeightNode z v := by
  have hv : ∑ e : Q v v, z e = 0 := by have := hloop v; exact Fintype.sum_empty _
  rw [inWeight_def, TauCeti.arrowSum_def, inWeightNode_def]; simp only [sum_singleton]
  rw [← sum_add_sum_compl {v} (fun u ↦ ∑ e : Q u v, z e), sum_singleton, hv, zero_add]
/-- In a loopless digraph, $\delta_z(\{v\}) = \delta_z(v)$ holds for every node $v$. -/
theorem outWeight_singleton_eq_outWeightNode [AddCommMonoid K] (hloop : IsLoopless Q)
    (z : TauCeti.Assignment Q K) (v : V) : outWeight z {v} = outWeightNode z v := by
  have hv : ∑ e : Q v v, z e = 0 := by have := hloop v; exact Fintype.sum_empty _
  rw [outWeight_def, TauCeti.arrowSum_def, outWeightNode_def]; simp only [sum_singleton]
  rw [← sum_add_sum_compl {v} (fun u ↦ ∑ e : Q v u, z e), sum_singleton, hv, zero_add]
/-- Singleton agreement $\varrho_D(\{v\}) = \varrho_D(v)$ under looplessness. -/
theorem inDegreeSet_singleton_eq_inDegreeNode (hloop : IsLoopless Q) (v : V) :
    inDegreeSet Q {v} = inDegreeNode Q v := inWeight_singleton_eq_inWeightNode hloop 1 v
/-- Singleton agreement $\delta_D(\{v\}) = \delta_D(v)$ under looplessness. -/
theorem outDegreeSet_singleton_eq_outDegreeNode (hloop : IsLoopless Q) (v : V) :
    outDegreeSet Q {v} = outDegreeNode Q v := outWeight_singleton_eq_outWeightNode hloop 1 v
/-- Subset flow conservation: circulations satisfy $\varrho_z(U) = \delta_z(U)$ for every $U$. -/
theorem IsCirculation.inWeight_eq_outWeight [AddCommGroup K] {z : TauCeti.Assignment Q K}
    (hz : TauCeti.IsCirculation z) (U : Finset V) : inWeight z U = outWeight z U := by
  have h := TauCeti.sum_excessAt_eq_arrowSum_sub z U
  rwa [sum_eq_zero fun v _ ↦ (TauCeti.isCirculation_iff z).mp hz v, eq_comm, sub_eq_zero] at h
end SetWeights

/-- Every integer-valued tension arises from an integer-valued node potential. -/
theorem isTension_int_iff_exists_int_potential {δ : TauCeti.Assignment Q ℤ} :
    TauCeti.IsTension δ ↔ ∃ π : V → ℤ, ∀ ⦃u v : V⦄ (e : Q u v), δ e = π v - π u :=
  TauCeti.isTension_iff.trans <| exists_congr fun _ ↦
    ⟨fun h _ _ e ↦ congrFun (congrFun (congrFun h _) _) e,
     fun h ↦ funext fun _ ↦ funext fun _ ↦ funext fun e ↦ h e⟩
/-- Potential $\pi$ is *small-dropping* if $\Delta_\pi(e) \in \{0, 1\}$ on every arc. -/
def IsSmallDropping (Q : V → V → Type*) (π : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, Q u v → π v - π u = 0 ∨ π v - π u = 1
theorem isSmallDropping_def (Q : V → V → Type*) (π : V → ℤ) :
    IsSmallDropping Q π = ∀ ⦃u v : V⦄, Q u v → π v - π u = 0 ∨ π v - π u = 1 := rfl
@[simp, grind =] theorem isSmallDropping_iff {π : V → ℤ} :
    IsSmallDropping Q π ↔ ∀ ⦃u v : V⦄, Q u v → π v - π u = 0 ∨ π v - π u = 1 := Iff.rfl
/-- Over $\mathbb{Z}$, small-dropping is equivalent to $0 \le \pi(v) - \pi(u) \le 1$ on all arcs. -/
theorem isSmallDropping_iff_bounds {π : V → ℤ} :
    IsSmallDropping Q π ↔ ∀ ⦃u v : V⦄, Q u v → 0 ≤ π v - π u ∧ π v - π u ≤ 1 :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ by omega
/-- An integer-valued potential $\pi$ is *small-dropping on* $A_0 \subseteq A$. -/
def IsSmallDroppingOn (Q : V → V → Type*) (A₀ : Set (Arc Q)) (π : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ A₀ → π v - π u = 0 ∨ π v - π u = 1
theorem isSmallDroppingOn_def (Q : V → V → Type*) (A₀ : Set (Arc Q)) (π : V → ℤ) :
    IsSmallDroppingOn Q A₀ π =
      ∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ A₀ → π v - π u = 0 ∨ π v - π u = 1 := rfl
@[simp, grind =] theorem isSmallDroppingOn_univ_iff {π : V → ℤ} :
    IsSmallDroppingOn Q Set.univ π ↔ IsSmallDropping Q π := by simp [IsSmallDroppingOn]
/-- A potential $\pi : V \to K$ is *$(c_\ell, c_u)$-feasible* (allowing $\pm\infty$ bounds). -/
def IsFeasiblePotential [Sub K] [Preorder K] (c_l : TauCeti.Assignment Q (WithBot K))
    (c_u : TauCeti.Assignment Q (WithTop K)) (π : V → K) : Prop :=
  ∀ ⦃u v : V⦄ (e : Q u v), c_l e ≤ (↑(π v - π u) : WithBot K) ∧ (↑(π v - π u) : WithTop K) ≤ c_u e
theorem isFeasiblePotential_def [Sub K] [Preorder K] (c_l : TauCeti.Assignment Q (WithBot K))
    (c_u : TauCeti.Assignment Q (WithTop K)) (π : V → K) :
    IsFeasiblePotential c_l c_u π = ∀ ⦃u v : V⦄ (e : Q u v),
      c_l e ≤ (↑(π v - π u) : WithBot K) ∧ (↑(π v - π u) : WithTop K) ≤ c_u e := rfl
/-- A potential $\pi : V \to K$ is *$c_u$-feasible* when $\pi(v) - \pi(u) \le c_u(e)$ everywhere. -/
def IsUpperFeasiblePotential [Sub K] [Preorder K] (c_u : TauCeti.Assignment Q (WithTop K))
    (π : V → K) : Prop := ∀ ⦃u v : V⦄ (e : Q u v), (↑(π v - π u) : WithTop K) ≤ c_u e
@[simp, grind =] theorem isFeasiblePotential_bot_iff [Sub K] [Preorder K]
    {c_u : TauCeti.Assignment Q (WithTop K)} {π : V → K} :
    IsFeasiblePotential (fun _ _ _ ↦ ⊥) c_u π ↔ IsUpperFeasiblePotential c_u π := by
  simp [IsFeasiblePotential, IsUpperFeasiblePotential]
end DegreesAndCirculations
/-! ### Circuits, di-circuits, and di-circuit-equivalent reorientations -/
section CircuitsAndDiCircuits
variable {V : Type*}
/-- Underlying directed arc in `Arc Q` of a residual step in `TauCeti.ResidualHom Q`. -/
def underlyingArc {Q : V → V → Type*} {u v : V} : TauCeti.ResidualHom Q u v → Arc Q
  | .inl e => ⟨u, v, e⟩
  | .inr e => ⟨v, u, e⟩
@[simp, grind =] theorem underlyingArc_inl {Q : V → V → Type*} {u v : V} (e : Q u v) :
    underlyingArc (.inl e : TauCeti.ResidualHom Q u v) = ⟨u, v, e⟩ := rfl
@[simp, grind =] theorem underlyingArc_inr {Q : V → V → Type*} {u v : V} (e : Q v u) :
    underlyingArc (.inr e : TauCeti.ResidualHom Q u v) = ⟨v, u, e⟩ := rfl
@[simp, grind =] theorem underlyingArc_symm {Q : V → V → Type*} {u v : V}
    (a : TauCeti.ResidualHom Q u v) :
    underlyingArc (TauCeti.ResidualHom.symm a) = underlyingArc a := by rcases a with e | e <;> rfl
/-- A closed residual walk $\gamma$ is a *circuit* if it is a simple vertex cycle using pairwise
distinct underlying arcs of `Q`. -/
def IsCircuitWalk (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) : Prop :=
  γ.IsCycle ∧ (γ.arrows.map fun a ↦ underlyingArc a.2.2).Nodup
theorem isCircuitWalk_def (Q : V → V → Type*) {v : V}
    (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v) :
    IsCircuitWalk Q γ = (γ.IsCycle ∧ (γ.arrows.map fun a ↦ underlyingArc a.2.2).Nodup) := rfl
@[simp, grind =] theorem isCircuitWalk_iff {Q : V → V → Type*} {v : V}
    {γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v} :
    IsCircuitWalk Q γ ↔ γ.IsCycle ∧ (γ.arrows.map fun a ↦ underlyingArc a.2.2).Nodup := Iff.rfl
/-- A closed directed walk $\gamma$ in `Q` is a *di-circuit* if it is a simple directed cycle. -/
def IsDiCircuitWalk (Q : V → V → Type*) {v : V} (γ : TauCeti.ArrowWalk Q v v) : Prop := γ.IsCycle
theorem isDiCircuitWalk_def (Q : V → V → Type*) {v : V} (γ : TauCeti.ArrowWalk Q v v) :
    IsDiCircuitWalk Q γ = γ.IsCycle := rfl
@[simp, grind =] theorem isDiCircuitWalk_iff {Q : V → V → Type*} {v : V}
    {γ : TauCeti.ArrowWalk Q v v} : IsDiCircuitWalk Q γ ↔ γ.IsCycle := Iff.rfl
/-- Forward embedding of a walk in `Q` into `ResidualHom Q`. -/
def forwardResidualWalk {Q : V → V → Type*} {u v : V} :
    TauCeti.ArrowWalk Q u v → TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v :=
  @Prefunctor.mapPath V ⟨Q⟩ V ⟨TauCeti.ResidualHom Q⟩
    (@Prefunctor.mk V ⟨Q⟩ V ⟨TauCeti.ResidualHom Q⟩ id fun {_ _} e ↦ Sum.inl e) u v
@[simp, grind =] theorem forwardResidualWalk_nil {Q : V → V → Type*} (u : V) :
    forwardResidualWalk (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk Q u u) =
      TauCeti.ArrowWalk.nil u := rfl
@[simp, grind =] theorem forwardResidualWalk_cons {Q : V → V → Type*} {u w v : V}
    (p : TauCeti.ArrowWalk Q u w) (e : Q w v) :
    forwardResidualWalk (p.cons e) = (forwardResidualWalk p).cons (.inl e) := rfl
private lemma arrows_map_underlyingArc_forwardResidualWalk {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) :
    ((forwardResidualWalk p).arrows.map fun a ↦ underlyingArc a.2.2) = p.arrows := by
  induction p with
  | nil =>
    change (((forwardResidualWalk (TauCeti.ArrowWalk.nil u)).arrows.map fun a ↦ underlyingArc a.2.2)
      = (TauCeti.ArrowWalk.nil u).arrows); simp
  | cons p e ih =>
    change (((forwardResidualWalk (TauCeti.ArrowWalk.cons p e)).arrows.map
      fun a ↦ underlyingArc a.2.2) = (TauCeti.ArrowWalk.cons p e).arrows)
    rw [forwardResidualWalk_cons, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      List.map_append, ih, List.map_singleton, underlyingArc_inl]
private lemma length_forwardResidualWalk {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) : (forwardResidualWalk p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change TauCeti.ArrowWalk.length (forwardResidualWalk (TauCeti.ArrowWalk.cons p e)) =
      TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.cons p e)
    rw [forwardResidualWalk_cons]; exact congrArg (· + 1) ih
/-- Every di-circuit of `Q` embeds via forward steps as a circuit of `Q`. -/
theorem IsDiCircuitWalk.isCircuitWalk_forward {Q : V → V → Type*} {v : V}
    {γ : TauCeti.ArrowWalk Q v v} (hγ : IsDiCircuitWalk Q γ) :
    IsCircuitWalk Q (forwardResidualWalk γ) := by
  obtain ⟨hγ1, hγ2⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ
  have hlen := length_forwardResidualWalk γ
  have hvert := TauCeti.ArrowWalk.vertices_mapPath_of_obj_eq_id
    (@Prefunctor.mk V ⟨Q⟩ V ⟨TauCeti.ResidualHom Q⟩ id fun {_ _} e ↦ Sum.inl e) rfl γ
  exact ⟨(TauCeti.ArrowWalk.isCycle_def _).mpr ⟨hlen ▸ hγ1, hvert ▸ hγ2⟩,
    by rw [arrows_map_underlyingArc_forwardResidualWalk]; exact hγ.nodup_arrows⟩
/-- A reorientation $\sigma$ of `Q` is *di-circuit equivalent* to `Q` if its reversed arcs are
partitioned into pairwise arc-disjoint di-circuits of `Q`. -/
def IsDiCircuitEquivReorientation (Q : V → V → Type*) (σ : ∀ ⦃u v : V⦄, Q u v → Bool) : Prop :=
  ∃ cycles : List (Σ v : V, {γ : TauCeti.ArrowWalk Q v v // IsDiCircuitWalk Q γ}),
    cycles.Pairwise (fun c₁ c₂ ↦ c₁.2.1.arrows.Disjoint c₂.2.1.arrows) ∧
    ∀ ⦃u v : V⦄ (e : Q u v), σ e = true ↔ ∃ c ∈ cycles, (⟨u, v, e⟩ : Arc Q) ∈ c.2.1.arrows
theorem isDiCircuitEquivReorientation_def (Q : V → V → Type*) (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    IsDiCircuitEquivReorientation Q σ =
      ∃ cycles : List (Σ v : V, {γ : TauCeti.ArrowWalk Q v v // IsDiCircuitWalk Q γ}),
        cycles.Pairwise (fun c₁ c₂ ↦ c₁.2.1.arrows.Disjoint c₂.2.1.arrows) ∧
        ∀ ⦃u v : V⦄ (e : Q u v),
          σ e = true ↔ ∃ c ∈ cycles, (⟨u, v, e⟩ : Arc Q) ∈ c.2.1.arrows := rfl
private lemma list_sum_assignment_apply {Q : V → V → Type*} {K : Type*} [AddCommMonoid K]
    (l : List (TauCeti.Assignment Q K)) {u v : V} (e : Q u v) :
    l.sum e = (l.map fun g ↦ g e).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl
private lemma sum_walkAssignment_disjoint_eq_one {Q : V → V → Type*}
    (cycles : List (Σ v : V, {γ : TauCeti.ArrowWalk Q v v // IsDiCircuitWalk Q γ}))
    (hdisj : cycles.Pairwise (fun c₁ c₂ ↦ c₁.2.1.arrows.Disjoint c₂.2.1.arrows))
    {u v : V} (e : Q u v) (hex : ∃ c ∈ cycles, (⟨u, v, e⟩ : Arc Q) ∈ c.2.1.arrows) :
    (cycles.map fun c ↦ TauCeti.walkAssignment c.2.1 (1 : ℤ)).sum e = 1 := by
  induction cycles with
  | nil => simp at hex
  | cons c cs ih =>
    rw [List.pairwise_cons] at hdisj; rw [List.map_cons, List.sum_cons]
    change TauCeti.walkAssignment c.2.1 (1 : ℤ) e +
      (cs.map fun c' ↦ TauCeti.walkAssignment c'.2.1 (1 : ℤ)).sum e = 1
    by_cases he : (⟨u, v, e⟩ : Arc Q) ∈ c.2.1.arrows
    · have hzero : (cs.map fun c' ↦ TauCeti.walkAssignment c'.2.1 (1 : ℤ)).sum e = 0 := by
        rw [list_sum_assignment_apply, List.map_map]; exact List.sum_eq_zero fun x hx ↦ by
          obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
          exact TauCeti.walkAssignment_eq_zero_of_notMem c'.2.1 1 fun he' ↦ hdisj.1 c' hc' he he'
      rw [TauCeti.walkAssignment_eq_of_mem c.2.2.nodup_arrows 1 he, hzero, add_zero]
    · rcases hex with ⟨c', hc', he'⟩
      rw [TauCeti.walkAssignment_eq_zero_of_notMem c.2.1 1 he, zero_add,
        ih hdisj.2 ⟨c', (List.mem_cons.mp hc').resolve_left fun h ↦ he (h ▸ he'), he'⟩]
private lemma sum_walkAssignment_disjoint_eq_zero {Q : V → V → Type*}
    (cycles : List (Σ v : V, {γ : TauCeti.ArrowWalk Q v v // IsDiCircuitWalk Q γ}))
    {u v : V} (e : Q u v) (hnot : ¬ ∃ c ∈ cycles, (⟨u, v, e⟩ : Arc Q) ∈ c.2.1.arrows) :
    (cycles.map fun c ↦ TauCeti.walkAssignment c.2.1 (1 : ℤ)).sum e = 0 := by
  rw [list_sum_assignment_apply, List.map_map]; exact List.sum_eq_zero fun x hx ↦ by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact TauCeti.walkAssignment_eq_zero_of_notMem c.2.1 1 fun he ↦ hnot ⟨c, hc, he⟩
private lemma sum_subtype_one_int {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (∑ _ : {x : α // P x}, (1 : ℤ)) = ∑ x : α, if P x then (1 : ℤ) else 0 := by
  rw [← sum_filter]; simp [Fintype.card_subtype]
private lemma inDegreeNode_reorientedHom_eq_iff_isCirculation [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    (∀ v : V, inDegreeNode (TauCeti.ReorientedHom Q σ) v = inDegreeNode Q v) ↔
      TauCeti.IsCirculation (fun _ _ e ↦ if σ e then (1 : ℤ) else 0 : TauCeti.Assignment Q ℤ) := by
  rw [TauCeti.isCirculation_iff]; refine forall_congr' fun v ↦ ?_
  have hin_re : (inDegreeNode (TauCeti.ReorientedHom Q σ) v : ℤ) =
      (∑ u : V, ∑ e : Q u v, if ¬ σ e then (1 : ℤ) else 0) +
      (∑ u : V, ∑ e : Q v u, if σ e then (1 : ℤ) else 0) := by
    simp only [inDegreeNode, inWeightNode_def, Fintype.sum_sum_type, Pi.one_apply, Nat.cast_sum,
      Nat.cast_add, Nat.cast_one, sum_add_distrib]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ sum_subtype_one_int _
  have hin_orig : (inDegreeNode Q v : ℤ) =
      (∑ u : V, ∑ e : Q u v, if ¬ σ e then (1 : ℤ) else 0) +
      (∑ u : V, ∑ e : Q u v, if σ e then (1 : ℤ) else 0) := by
    simp only [inDegreeNode, inWeightNode_def, Pi.one_apply, Nat.cast_sum, Nat.cast_one,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun e _ ↦ by by_cases h : σ e <;> simp [h]
  rw [← Nat.cast_inj (R := ℤ), hin_re, hin_orig, TauCeti.excessAt_def]; omega
private lemma list_pairwise_disjoint_of_sum_le_one {Q : V → V → Type*}
    (cs : List (TauCeti.WeightedClosedWalk Q ℤ))
    (hcyc : ∀ c ∈ cs, c.walk.IsCycle) (hw : ∀ c ∈ cs, c.weight = 1)
    (hle : ∀ ⦃x y : V⦄ (e : Q x y),
      (cs.map TauCeti.WeightedClosedWalk.assignment).sum e ≤ 1) :
    cs.Pairwise (fun c₁ c₂ ↦ c₁.walk.arrows.Disjoint c₂.walk.arrows) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnonneg : ∀ d ∈ cs, ∀ ⦃x y : V⦄ (e : Q x y), 0 ≤ d.assignment e := fun d hd _ _ e ↦ by
      have hd1 : (0 : ℤ) ≤ d.weight := by rw [hw d (List.mem_cons_of_mem c hd)]; omega
      rw [TauCeti.WeightedClosedWalk.assignment_def]
      exact TauCeti.walkAssignment_nonneg d.walk hd1 _ _ e
    have hcs_le : ∀ ⦃x y : V⦄ (e : Q x y),
        (cs.map TauCeti.WeightedClosedWalk.assignment).sum e ≤ 1 := fun x y e ↦ by
      have hc1 : (0 : ℤ) ≤ c.weight := by rw [hw c List.mem_cons_self]; omega
      have hc0 : 0 ≤ c.assignment e := by
        rw [TauCeti.WeightedClosedWalk.assignment_def]
        exact TauCeti.walkAssignment_nonneg c.walk hc1 _ _ e
      have htot := hle e; rw [List.map_cons, List.sum_cons] at htot
      change c.assignment e + (cs.map TauCeti.WeightedClosedWalk.assignment).sum e ≤ 1 at htot
      omega
    rw [List.pairwise_cons]
    refine ⟨fun c' hc' ⟨x, y, a⟩ ha ha' ↦ ?_,
      ih (fun d hd ↦ hcyc d (List.mem_cons_of_mem c hd))
         (fun d hd ↦ hw d (List.mem_cons_of_mem c hd)) hcs_le⟩
    have hca : c.assignment a = 1 := by
      rw [TauCeti.WeightedClosedWalk.assignment_def,
        TauCeti.walkAssignment_eq_of_mem (hcyc c List.mem_cons_self).nodup_arrows _ ha,
        hw c List.mem_cons_self]
    have hc'a : c'.assignment a = 1 := by
      rw [TauCeti.WeightedClosedWalk.assignment_def,
        TauCeti.walkAssignment_eq_of_mem (hcyc c' (List.mem_cons_of_mem c hc')).nodup_arrows _ ha',
        hw c' (List.mem_cons_of_mem c hc')]
    have hge : c'.assignment a ≤ (cs.map TauCeti.WeightedClosedWalk.assignment).sum a := by
      rw [list_sum_assignment_apply, List.map_map]
      exact List.single_le_sum
        (by intro z hz; obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hz; exact hnonneg d hd a)
        (c'.assignment a) (List.mem_map_of_mem hc')
    have htot := hle a; rw [List.map_cons, List.sum_cons] at htot
    change c.assignment a + (cs.map TauCeti.WeightedClosedWalk.assignment).sum a ≤ 1 at htot; omega
/-- A reorientation `TauCeti.ReorientedHom Q σ` is di-circuit equivalent to `Q` iff every vertex has
the same in-degree in `TauCeti.ReorientedHom Q σ` as in `Q`. -/
theorem isDiCircuitEquivReorientation_iff_inDegreeNode_eq [Fintype V] {Q : V → V → Type*}
    [∀ u v, Fintype (Q u v)] (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    IsDiCircuitEquivReorientation Q σ ↔
      ∀ v : V, inDegreeNode (TauCeti.ReorientedHom Q σ) v = inDegreeNode Q v := by
  rw [inDegreeNode_reorientedHom_eq_iff_isCirculation]
  let f : TauCeti.Assignment Q ℤ := fun _ _ e ↦ if σ e then 1 else 0
  change IsDiCircuitEquivReorientation Q σ ↔ TauCeti.IsCirculation f
  refine ⟨?_, fun hcirc ↦ ?_⟩
  · rintro ⟨cycles, hdisj, hiff⟩
    let wcycles : List (TauCeti.WeightedClosedWalk Q ℤ) := cycles.map fun c ↦ ⟨c.1, c.2.1, 1⟩
    have hf_eq : f = (wcycles.map TauCeti.WeightedClosedWalk.assignment).sum := by
      funext u v e; simp only [wcycles, List.map_map, Function.comp_def,
        TauCeti.WeightedClosedWalk.assignment_def]
      by_cases h : σ e = true
      · rw [sum_walkAssignment_disjoint_eq_one cycles hdisj e ((hiff e).mp h)]; simp [f, h]
      · rw [sum_walkAssignment_disjoint_eq_zero cycles e (mt (hiff e).mpr h)]; simp [f, h]
    rw [hf_eq]; exact TauCeti.WeightedClosedWalk.isCirculation_sum_map_assignment wcycles
  · have hf0 : 0 ≤ f := fun _ _ e ↦ by change 0 ≤ if σ e then (1 : ℤ) else 0; split_ifs <;> omega
    have hf1 : ∀ ⦃x y : V⦄ (e : Q x y), f e ≤ 1 := fun _ _ e ↦ by
      change (if σ e then (1 : ℤ) else 0) ≤ 1; split_ifs <;> omega
    obtain ⟨D⟩ := TauCeti.nonempty_pathCycleDecomposition hf0
    have hsum_cyc : D.cycleAssignment = f := by
      have h := D.pathAssignment_add_cycleAssignment
      rwa [TauCeti.PathCycleDecomposition.pathAssignment_def, D.paths_eq_nil hcirc, List.map_nil,
        List.sum_nil, zero_add] at h
    have hw_one : ∀ c ∈ D.cycles, c.weight = 1 := fun c hc ↦ by
      obtain ⟨⟨x, y, e⟩, he⟩ := List.exists_mem_of_ne_nil _ (D.isCycle_walk c hc).arrows_ne_nil
      have hle : c.assignment e ≤ 1 := (D.assignment_le_of_mem_cycles hc x y e).trans (hf1 e)
      rw [TauCeti.WeightedClosedWalk.assignment_def,
        TauCeti.walkAssignment_eq_of_mem (D.isCycle_walk c hc).nodup_arrows _ he] at hle
      have := D.weight_pos_of_mem_cycles c hc; omega
    have hpair := list_pairwise_disjoint_of_sum_le_one D.cycles D.isCycle_walk hw_one fun _ _ e ↦ by
      rw [← TauCeti.PathCycleDecomposition.cycleAssignment_def, hsum_cyc]; exact hf1 e
    refine ⟨D.cycles.pmap (fun c hc ↦ ⟨c.base, ⟨c.walk, hc⟩⟩) D.isCycle_walk,
      by rw [List.pairwise_pmap]; exact hpair.imp fun h _ _ ↦ h, fun u v e ↦ ⟨fun hσ ↦ ?_, ?_⟩⟩
    · have hfe : D.cycleAssignment e = 1 := by rw [hsum_cyc]; simp [f, hσ]
      rw [TauCeti.PathCycleDecomposition.cycleAssignment_def] at hfe
      have hex : ∃ c ∈ D.cycles, c.assignment e ≠ 0 := by
        by_contra! hall
        have hz : (D.cycles.map fun c ↦ c.assignment e).sum = 0 :=
          List.sum_eq_zero fun x hx ↦ by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hall c hc
        have heval : (D.cycles.map TauCeti.WeightedClosedWalk.assignment).sum e =
            (D.cycles.map fun c ↦ c.assignment e).sum := by
          rw [list_sum_assignment_apply, List.map_map]; rfl
        omega
      obtain ⟨c, hc, hne⟩ := hex
      have he_mem : (⟨u, v, e⟩ : Arc Q) ∈ c.walk.arrows := by
        by_contra hnot; exact hne (by rw [TauCeti.WeightedClosedWalk.assignment_def,
          TauCeti.walkAssignment_eq_zero_of_notMem _ _ hnot])
      exact ⟨⟨c.base, ⟨c.walk, D.isCycle_walk c hc⟩⟩, List.mem_pmap.mpr ⟨c, hc, rfl⟩, he_mem⟩
    · rintro ⟨_, hmem, he_mem⟩; obtain ⟨c, hc, rfl⟩ := List.mem_pmap.mp hmem
      have hpos := D.pos_of_mem_arrows_of_mem_cycles hc he_mem
      simp only [f] at hpos; by_cases h : σ e = true; · exact h
      simp [h] at hpos
end CircuitsAndDiCircuits

/-! ### Undirected cuts, minimal cuts (bonds), dicuts, and dicut-equivalent reorientations -/

section CutsAndDicuts
/-- Edge cut of an undirected simple graph $G$ induced by $Z \subseteq V$. -/
def graphCut {V : Type*} (G : SimpleGraph V) (Z : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ Z, ∃ v ∈ Zᶜ, e = s(u, v)}
theorem mem_graphCut_iff {V : Type*} {G : SimpleGraph V} {Z : Set V} {u v : V} :
    s(u, v) ∈ graphCut G Z ↔ G.Adj u v ∧ ((u ∈ Z ∧ v ∉ Z) ∨ (u ∉ Z ∧ v ∈ Z)) := by
  simp only [graphCut, Set.mem_sep_iff, SimpleGraph.mem_edgeSet, Set.mem_compl_iff, Sym2.eq,
    Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  exact ⟨fun ⟨hadj, _, hu, _, hv, h⟩ ↦ ⟨hadj, h.elim (fun ⟨rfl, rfl⟩ ↦ .inl ⟨hu, hv⟩)
    fun ⟨rfl, rfl⟩ ↦ .inr ⟨hv, hu⟩⟩, fun ⟨hadj, h⟩ ↦ h.elim
      (fun ⟨hu, hv⟩ ↦ ⟨hadj, u, hu, v, hv, .inl ⟨rfl, rfl⟩⟩)
      (fun ⟨hu, hv⟩ ↦ ⟨hadj, v, hv, u, hu, .inr ⟨rfl, rfl⟩⟩)⟩
@[simp, grind =] theorem graphCut_compl {V : Type*} (G : SimpleGraph V) (Z : Set V) :
    graphCut G Zᶜ = graphCut G Z := by
  ext e; induction e using Sym2.ind with | _ u v => simp [mem_graphCut_iff, or_comm, and_comm]
@[simp, grind =] theorem graphCut_empty {V : Type*} (G : SimpleGraph V) : graphCut G ∅ = ∅ := by
  ext e; simp [graphCut]
@[simp, grind =] theorem graphCut_univ {V : Type*} (G : SimpleGraph V) :
    graphCut G Set.univ = ∅ := by rw [← Set.compl_empty, graphCut_compl, graphCut_empty]
/-- Symmetric difference identity for undirected cuts. -/
theorem graphCut_symmDiff {V : Type*} (G : SimpleGraph V) (Z W : Set V) :
    graphCut G (symmDiff Z W) = symmDiff (graphCut G Z) (graphCut G W) := by
  ext e; induction e using Sym2.ind with
  | _ _ _ => simp only [Set.mem_symmDiff, mem_graphCut_iff]; tauto
/-- Predicate that $C \subseteq E(G)$ is a cut of $G$. -/
def IsGraphCut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  ∃ Z : Set V, C = graphCut G Z
/-- An inclusionwise minimal nonempty cut (*bond*) of an undirected graph $G$. -/
def IsMinimalGraphCut {V : Type*} (G : SimpleGraph V) (C : Set (Sym2 V)) : Prop :=
  Minimal (fun D ↦ D.Nonempty ∧ IsGraphCut G D) C
private lemma graphCut_nonempty_of_connected {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {Z : Set V} (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) : (graphCut G Z).Nonempty := by
  obtain ⟨u, hu⟩ := hZ; obtain ⟨v, hv⟩ := hZc; obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => exact absurd hu hv
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ Z; exacts [ih hb hv, ⟨s(a, b), mem_graphCut_iff.mpr ⟨hadj, .inl ⟨hu, hb⟩⟩⟩]
private lemma induce_const_of_cut_disjoint {V : Type*} {G : SimpleGraph V} {S W : Set V}
    (hS : (G.induce S).Connected)
    (hdisj : ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.Adj u v → (u ∈ W ↔ v ∈ W)) : S ⊆ W ∨ S ⊆ Wᶜ := by
  obtain ⟨⟨x₀, hx₀⟩⟩ := hS.nonempty
  have walk_mem : ∀ {a b : S}, (G.induce S).Walk a b → (a.1 ∈ W ↔ b.1 ∈ W) := fun q ↦ by
    induction q with
    | nil => exact Iff.rfl
    | @cons c d _ hadj _ ih => exact (hdisj c.2 d.2 hadj).trans ih
  by_cases hxW : x₀ ∈ W
  · exact .inl fun y hy ↦ (walk_mem (hS.preconnected ⟨x₀, hx₀⟩ ⟨y, hy⟩).some).mp hxW
  · exact .inr fun y hy hyW ↦ hxW ((walk_mem (hS.preconnected ⟨y, hy⟩ ⟨x₀, hx₀⟩).some).mp hyW)
/-- In a connected simple graph $G$, `graphCut G Z` for nonempty proper $Z$ is minimal iff $Z$ and
$Z^c$ induce connected subgraphs. -/
theorem isMinimalGraphCut_iff_induce_connected {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {Z : Set V} (hZ : Z.Nonempty) (hZc : Zᶜ.Nonempty) :
    IsMinimalGraphCut G (graphCut G Z) ↔ (G.induce Z).Connected ∧ (G.induce Zᶜ).Connected := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hcZ, hcZc⟩ ↦ ?_⟩
  · have not_disc : ∀ {S : Set V}, S.Nonempty → Sᶜ.Nonempty →
        IsMinimalGraphCut G (graphCut G S) → (G.induce S).Connected := by
      intro S hS hSc hminS; by_contra hnot; have _ : Nonempty S := hS.to_subtype
      let c : (G.induce S).ConnectedComponent := Classical.arbitrary _
      let K₁ : Set V := Subtype.val '' c.supp
      have hK₁_sub : K₁ ⊆ S := by rintro _ ⟨x, -, rfl⟩; exact x.2
      have hK₁_ne : K₁.Nonempty := let ⟨x, hx⟩ := c.nonempty_supp; ⟨x.1, x, hx, rfl⟩
      let K₂ : Set V := S \ K₁
      have hK₂_ne : K₂.Nonempty := by
        by_contra hK₂; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hK₂
        have hS_eq : K₁ = S := Set.Subset.antisymm hK₁_sub hK₂; refine hnot ⟨fun x y ↦ ?_⟩
        have hxK : x.1 ∈ K₁ := hS_eq.symm ▸ x.2; have hyK : y.1 ∈ K₁ := hS_eq.symm ▸ y.2
        rcases hxK with ⟨x', hx', hxx'⟩; rcases hyK with ⟨y', hy', hyy'⟩
        obtain rfl : x' = x := Subtype.ext hxx'; obtain rfl : y' = y := Subtype.ext hyy'
        exact c.reachable_of_mem_supp hx' hy'
      have no_cross : ∀ ⦃u v : V⦄, u ∈ K₁ → v ∈ K₂ → ¬ G.Adj u v := by
        rintro u v ⟨x, hx, rfl⟩ ⟨hvS, hvK₁⟩ hadj
        exact hvK₁ ⟨⟨v, hvS⟩, c.mem_supp_of_adj_mem_supp hx hadj, rfl⟩
      have hsub : graphCut G K₁ ⊆ graphCut G S := by
        intro e he; induction e using Sym2.ind with | _ u v =>
          rw [mem_graphCut_iff] at he ⊢; refine ⟨he.1, ?_⟩
          rcases he.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          exacts [.inl ⟨hK₁_sub hu, fun hvS ↦ no_cross hu ⟨hvS, hv⟩ he.1⟩,
            .inr ⟨fun huS ↦ no_cross hv ⟨huS, hu⟩ he.1.symm, hK₁_sub hv⟩]
      have hcut1_ne := graphCut_nonempty_of_connected hconn hK₁_ne
        (hSc.mono (Set.compl_subset_compl.mpr hK₁_sub))
      have hcut2_ne := graphCut_nonempty_of_connected hconn hK₂_ne
        (hSc.mono (Set.compl_subset_compl.mpr Set.sdiff_subset))
      have heq := Set.Subset.antisymm hsub (hminS.2 ⟨hcut1_ne, K₁, rfl⟩ hsub)
      obtain ⟨e, he⟩ := hcut2_ne; induction e using Sym2.ind with | _ u v =>
        rw [mem_graphCut_iff] at he
        have heS : s(u, v) ∈ graphCut G S := mem_graphCut_iff.mpr ⟨he.1, he.2.elim
          (fun ⟨hu, hv⟩ ↦ .inl ⟨hu.1,
            fun hvS ↦ no_cross (by by_contra h; exact hv ⟨hvS, h⟩) hu he.1.symm⟩)
          (fun ⟨hu, hv⟩ ↦ .inr ⟨fun huS ↦
            no_cross (by by_contra h; exact hu ⟨huS, h⟩) hv he.1, hv.1⟩)⟩
        rw [← heq, mem_graphCut_iff] at heS
        rcases he.2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ <;> rcases heS.2 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
        exacts [hu2.2 hu1, no_cross hv1 hu2 he.1.symm, no_cross hu1 hv2 he.1, hv2.2 hv1]
    exact ⟨not_disc hZ hZc hmin, not_disc hZc (by simpa using hZ) (by rwa [graphCut_compl])⟩
  · refine ⟨⟨graphCut_nonempty_of_connected hconn hZ hZc, Z, rfl⟩, ?_⟩
    rintro C ⟨hC_ne, W, rfl⟩ hsub
    have hZ_const : Z ⊆ W ∨ Z ⊆ Wᶜ := induce_const_of_cut_disjoint hcZ fun u v hu hv hadj ↦ by
      by_contra hiff
      have hmemZ := mem_graphCut_iff.mp (hsub (mem_graphCut_iff.mpr ⟨hadj, by tauto⟩))
      rcases hmemZ.2 with ⟨_, hv'⟩ | ⟨hu', _⟩ <;> contradiction
    have hZc_const : Zᶜ ⊆ W ∨ Zᶜ ⊆ Wᶜ := induce_const_of_cut_disjoint hcZc fun u v hu hv hadj ↦ by
      by_contra hiff
      have hmemZ := mem_graphCut_iff.mp (hsub (mem_graphCut_iff.mpr ⟨hadj, by tauto⟩))
      rcases hmemZ.2 with ⟨hu', _⟩ | ⟨_, hv'⟩; exacts [hu hu', hv hv']
    rcases hZ_const with hZW | hZWc <;> rcases hZc_const with hZcW | hZcWc
    · have hW : W = Set.univ := Set.eq_univ_of_univ_subset
        (by rw [← Set.union_compl_self Z]; exact Set.union_subset hZW hZcW)
      rw [hW, graphCut_univ] at hC_ne; exact absurd hC_ne Set.not_nonempty_empty
    · rw [Set.Subset.antisymm (fun x hx ↦ by by_contra hxZ; exact hZcWc hxZ hx) hZW]
    · rw [Set.Subset.antisymm (fun x hx ↦ Set.mem_compl fun hxZ ↦ hZWc hxZ hx) hZcW,
        graphCut_compl]
    · have hW : W = ∅ := Set.subset_empty_iff.mp fun x hx ↦ by
        by_cases hxZ : x ∈ Z; exacts [hZWc hxZ hx, hZcWc hxZ hx]
      rw [hW, graphCut_empty] at hC_ne; exact absurd hC_ne Set.not_nonempty_empty

/-- Every cut of a finite graph can be partitioned into inclusionwise minimal nonempty cuts
(bonds). -/
theorem exists_partition_minimalGraphCut {V : Type*} [Finite V] (G : SimpleGraph V)
    {C : Set (Sym2 V)} (hC : IsGraphCut G C) :
    ∃ Bs : Finset (Set (Sym2 V)), (∀ B ∈ Bs, IsMinimalGraphCut G B) ∧
      (Bs : Set (Set (Sym2 V))).PairwiseDisjoint id ∧ (⋃ B ∈ Bs, B) = C := by
  induction hn : C.ncard using Nat.strong_induction_on generalizing C with | _ n ih =>
    subst hn; by_cases hne : C.Nonempty
    · by_cases hmin : IsMinimalGraphCut G C
      · exact ⟨{C}, by simp [hmin], by simp, by simp⟩
      · have hnot : ¬ Minimal (fun D ↦ D.Nonempty ∧ IsGraphCut G D) C := hmin
        rw [Minimal] at hnot; push Not at hnot
        obtain ⟨C₁, ⟨hC₁_ne, W, rfl⟩, hsub, hnot_sub⟩ := hnot ⟨hne, hC⟩; obtain ⟨Z, rfl⟩ := hC
        let C₂ : Set (Sym2 V) := graphCut G (symmDiff Z W)
        have hC₂_eq : C₂ = graphCut G Z \ graphCut G W := by
          change graphCut G (symmDiff Z W) = _; rw [graphCut_symmDiff]; ext e
          simp only [Set.mem_symmDiff, Set.mem_sdiff]; have := @hsub e; tauto
        have hlt₁ : (graphCut G W).ncard < (graphCut G Z).ncard :=
          Set.ncard_lt_ncard ⟨hsub, hnot_sub⟩ (Set.toFinite _)
        have hlt₂ : C₂.ncard < (graphCut G Z).ncard := by
          refine Set.ncard_lt_ncard ⟨hC₂_eq ▸ Set.sdiff_subset, fun hsub2 ↦ ?_⟩ (Set.toFinite _)
          obtain ⟨x, hx⟩ := hC₁_ne; exact ((hC₂_eq ▸ hsub2) (hsub hx)).2 hx
        obtain ⟨Bs₁, hmin₁, hdisj₁, hunion₁⟩ := ih _ hlt₁ ⟨W, rfl⟩ rfl
        obtain ⟨Bs₂, hmin₂, hdisj₂, hunion₂⟩ := ih _ hlt₂ ⟨symmDiff Z W, rfl⟩ rfl
        change (⋃ B ∈ Bs₂, B) = C₂ at hunion₂; classical
        have hdisj_12 : Disjoint (graphCut G W) C₂ := hC₂_eq ▸ disjoint_sdiff_self_right
        refine ⟨Bs₁ ∪ Bs₂, fun B hB ↦ (mem_union.mp hB).elim (hmin₁ B) (hmin₂ B), ?_, ?_⟩
        · intro A hA B hB hAB; simp only [coe_union, Set.mem_union, mem_coe] at hA hB
          rcases hA with hA₁ | hA₂ <;> rcases hB with hB₁ | hB₂
          exacts [hdisj₁ hA₁ hB₁ hAB,
            Disjoint.mono (hunion₁ ▸ Set.subset_biUnion_of_mem hA₁)
              (hunion₂ ▸ Set.subset_biUnion_of_mem hB₂) hdisj_12,
            Disjoint.mono (hunion₂ ▸ Set.subset_biUnion_of_mem hA₂)
              (hunion₁ ▸ Set.subset_biUnion_of_mem hB₁) hdisj_12.symm, hdisj₂ hA₂ hB₂ hAB]
        · calc (⋃ B ∈ Bs₁ ∪ Bs₂, B)
              = (⋃ B ∈ Bs₁, B) ∪ (⋃ B ∈ Bs₂, B) := by ext; simp [or_and_right, exists_or]
            _ = graphCut G W ∪ C₂ := by rw [hunion₁, hunion₂]
            _ = graphCut G Z := by rw [hC₂_eq, Set.union_sdiff_cancel hsub]
    · rw [Set.not_nonempty_iff_eq_empty] at hne; subst hne; exact ⟨∅, by simp, by simp, by simp⟩

section DirectedCutsBasic
variable {V : Type*} (Q : V → V → Type*) [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
/-- Finite set of arcs leaving $Z$ (tail in $Z$, head in $V \setminus Z$). -/
def arcsLeaving (Z : Finset V) : Finset (Arc Q) := univ.filter fun a ↦ a.1 ∈ Z ∧ a.2.1 ∉ Z
/-- Finite set of arcs entering $Z$ (tail in $V \setminus Z$, head in $Z$). -/
def arcsEntering (Z : Finset V) : Finset (Arc Q) := univ.filter fun a ↦ a.1 ∉ Z ∧ a.2.1 ∈ Z
/-- Cut of a digraph defined by $Z \subseteq V$. -/
def digraphCut [∀ u v, DecidableEq (Q u v)] (Z : Finset V) : Finset (Arc Q) :=
  arcsLeaving Q Z ∪ arcsEntering Q Z
@[simp, grind =] theorem mem_arcsLeaving_iff {Z : Finset V} {a : Arc Q} :
    a ∈ arcsLeaving Q Z ↔ a.1 ∈ Z ∧ a.2.1 ∉ Z := by simp [arcsLeaving]
@[simp, grind =] theorem mem_arcsEntering_iff {Z : Finset V} {a : Arc Q} :
    a ∈ arcsEntering Q Z ↔ a.1 ∉ Z ∧ a.2.1 ∈ Z := by simp [arcsEntering]
@[simp, grind =] theorem card_arcsLeaving_eq_outDegreeSet (Z : Finset V) :
    #(arcsLeaving Q Z) = outDegreeSet Q Z := by
  rw [outDegreeSet_def, outWeight_def, TauCeti.arrowSum_one]; simp [arcsLeaving]
@[simp, grind =] theorem card_arcsEntering_eq_inDegreeSet (Z : Finset V) :
    #(arcsEntering Q Z) = inDegreeSet Q Z := by
  rw [inDegreeSet_def, inWeight_def, TauCeti.arrowSum_one]; simp [arcsEntering]
/-- A subset $C \subseteq A$ is a *directed cut* (*dicut*) of `Q` if $C$ leaves some $Z$ with
$\varrho_D(Z) = 0$. -/
def IsDicut (C : Finset (Arc Q)) : Prop :=
  ∃ Z : Finset V, inDegreeSet Q Z = 0 ∧ C = arcsLeaving Q Z
theorem isDicut_def (C : Finset (Arc Q)) :
    IsDicut Q C = ∃ Z : Finset V, inDegreeSet Q Z = 0 ∧ C = arcsLeaving Q Z := rfl
@[simp, grind =] theorem isDicut_iff {C : Finset (Arc Q)} :
    IsDicut Q C ↔ ∃ Z : Finset V, inDegreeSet Q Z = 0 ∧ C = arcsLeaving Q Z := Iff.rfl
theorem inDegreeSet_eq_zero_iff_forall_not_entering {Z : Finset V} :
    inDegreeSet Q Z = 0 ↔ ∀ ⦃u v : V⦄, Q u v → u ∉ Z → v ∈ Z → False := by
  rw [← card_arcsEntering_eq_inDegreeSet, card_eq_zero, eq_empty_iff_forall_notMem]
  exact ⟨fun h u v e hu hv ↦ h ⟨u, v, e⟩ ((mem_arcsEntering_iff Q).mpr ⟨hu, hv⟩),
    fun h ⟨_, _, e⟩ ha ↦ let ⟨hu, hv⟩ := (mem_arcsEntering_iff Q).mp ha; h e hu hv⟩
end DirectedCutsBasic

section DirectedCutsUnion
variable {V : Type*} (Q : V → V → Type*) [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- A subset $F \subseteq A$ is a *disjoint union of dicuts* of `Q`. -/
def IsDisjointDicutUnion (F : Finset (Arc Q)) : Prop :=
  ∃ Cs : Finset (Finset (Arc Q)), (∀ C ∈ Cs, IsDicut Q C) ∧
    (Cs : Set (Finset (Arc Q))).PairwiseDisjoint id ∧ Cs.biUnion id = F
theorem isDisjointDicutUnion_def (F : Finset (Arc Q)) :
    IsDisjointDicutUnion Q F = ∃ Cs : Finset (Finset (Arc Q)),
      (∀ C ∈ Cs, IsDicut Q C) ∧ (Cs : Set (Finset (Arc Q))).PairwiseDisjoint id ∧
      Cs.biUnion id = F := rfl
/-- A reorientation $\sigma$ is *dicut-equivalent* to `Q` if its reversed arcs form a disjoint union
of dicuts. -/
def IsDicutEquivReorientation (σ : ∀ ⦃u v : V⦄, Q u v → Bool) : Prop :=
  IsDisjointDicutUnion Q (univ.filter fun a : Arc Q ↦ σ a.2.2)
theorem isDicutEquivReorientation_def (σ : ∀ ⦃u v : V⦄, Q u v → Bool) :
    IsDicutEquivReorientation Q σ =
      IsDisjointDicutUnion Q (univ.filter fun a : Arc Q ↦ σ a.2.2) := rfl

private lemma isDisjointDicutUnion_iff_potential_aux {F : Finset (Arc Q)} :
    IsDisjointDicutUnion Q F ↔ ∃ π : V → ℤ, ∀ ⦃u v : V⦄ (e : Q u v),
      π v - π u = if (⟨u, v, e⟩ : Arc Q) ∈ F then 1 else 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Cs, hdicuts, hdisj, rfl⟩
    choose Z hZ_in hZ_eq using fun C (hC : C ∈ Cs) ↦ hdicuts C hC
    let π_of (C : {C // C ∈ Cs}) (w : V) : ℤ := if w ∈ Z C.1 C.2 then 0 else 1
    refine ⟨fun w ↦ ∑ C ∈ Cs.attach, π_of C w, fun u v e ↦ ?_⟩; rw [← sum_sub_distrib]
    have hterm : ∀ C ∈ Cs.attach, π_of C v - π_of C u =
        if (⟨u, v, e⟩ : Arc Q) ∈ C.1 then 1 else 0 := by
      rintro ⟨C, hC⟩ -
      have hno := (inDegreeSet_eq_zero_iff_forall_not_entering Q).mp (hZ_in C hC)
      have hmemC : (⟨u, v, e⟩ : Arc Q) ∈ C ↔ u ∈ Z C hC ∧ v ∉ Z C hC :=
        (Eq.to_iff (congrArg (⟨u, v, e⟩ ∈ ·) (hZ_eq C hC))).trans (mem_arcsLeaving_iff Q)
      simp only [π_of, hmemC]; by_cases hu : u ∈ Z C hC <;> by_cases hv : v ∈ Z C hC
      exacts [by simp [hu, hv], by simp [hu, hv], False.elim (hno e hu hv), by simp [hu, hv]]
    rw [sum_congr rfl hterm, sum_attach Cs fun C ↦ if (⟨u, v, e⟩ : Arc Q) ∈ C then (1 : ℤ) else 0]
    by_cases hmem : (⟨u, v, e⟩ : Arc Q) ∈ Cs.biUnion id
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
      obtain ⟨C₀, hC₀, he₀⟩ := mem_biUnion.mp hmem; rw [sum_eq_single C₀]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd he₀ h
      · intro C hC hne; exact ite_eq_right_iff.mpr fun he ↦
          absurd he (Finset.disjoint_left.mp (hdisj hC₀ hC hne.symm) he₀)
      · intro h; exact absurd hC₀ h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
      exact sum_eq_zero fun C hC ↦
        ite_eq_right_iff.mpr fun he ↦ absurd (mem_biUnion.mpr ⟨C, hC, he⟩) hmem
  · rintro ⟨π, hπ⟩
    by_cases hV : (univ : Finset V).Nonempty
    · let m : ℤ := univ.inf' hV π; let M : ℤ := univ.sup' hV π
      let Z_of (k : ℤ) : Finset V := univ.filter fun w ↦ π w ≤ k
      let C_of (k : ℤ) : Finset (Arc Q) := arcsLeaving Q (Z_of k)
      have hdicut : ∀ k : ℤ, IsDicut Q (C_of k) := fun k ↦ by
        refine ⟨Z_of k, (inDegreeSet_eq_zero_iff_forall_not_entering Q).mpr ?_, rfl⟩
        intro u v e hu hv; simp only [Z_of, mem_filter, mem_univ, true_and, not_le] at hu hv
        have hdiff := hπ e; split_ifs at hdiff <;> omega
      have hmem_Ck : ∀ (k : ℤ) (a : Arc Q), a ∈ C_of k ↔ a ∈ F ∧ k = π a.1 := by
        rintro k ⟨u, v, e⟩
        simp only [C_of, mem_arcsLeaving_iff, Z_of, mem_filter, mem_univ, true_and, not_le]
        have hdiff := hπ e; by_cases ha : (⟨u, v, e⟩ : Arc Q) ∈ F
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hdiff
          exact ⟨fun _ ↦ ⟨ha, by omega⟩, fun ⟨_, _⟩ ↦ by omega⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha] at hdiff
          exact ⟨fun _ ↦ by omega, fun ⟨h, _⟩ ↦ absurd h ha⟩
      let Cs : Finset (Finset (Arc Q)) := (range (M - m).toNat).image fun d : ℕ ↦ C_of (m + d)
      refine ⟨Cs, fun C hC ↦ by obtain ⟨d, -, rfl⟩ := mem_image.mp hC; exact hdicut (m + d),
        fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
      · obtain ⟨d₁, -, rfl⟩ := mem_image.mp (mem_coe.mp hC₁)
        obtain ⟨d₂, -, rfl⟩ := mem_image.mp (mem_coe.mp hC₂)
        change Disjoint (C_of (m + d₁)) (C_of (m + d₂)); rw [Finset.disjoint_left]
        intro a ha₁ ha₂; exact hne (congrArg C_of
          (((hmem_Ck (m + d₁) a).mp ha₁).2.trans ((hmem_Ck (m + d₂) a).mp ha₂).2.symm))
      · ext ⟨u, v, e⟩; simp only [mem_biUnion, Cs, mem_image, id]; refine ⟨?_, fun ha ↦ ?_⟩
        · rintro ⟨_, ⟨d, -, rfl⟩, ha⟩; exact ((hmem_Ck (m + d) ⟨u, v, e⟩).mp ha).1
        · have hm : m ≤ π u := inf'_le π (mem_univ u); have hM : π v ≤ M := le_sup' π (mem_univ v)
          have hdiff := hπ e; rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h] at hdiff
          let d : ℕ := (π u - m).toNat; have hd_eq : m + (d : ℤ) = π u := by omega
          exact ⟨C_of (m + d), ⟨d, mem_range.mpr (by omega), rfl⟩,
            (hmem_Ck (m + d) ⟨u, v, e⟩).mpr ⟨ha, hd_eq⟩⟩
    · have hF : F = ∅ := by
        rw [not_nonempty_iff_eq_empty] at hV; ext ⟨u, _, _⟩
        exact absurd (mem_univ u) (by rw [hV]; simp)
      subst hF; exact ⟨∅, by simp, by simp, by simp⟩
end DirectedCutsUnion
end CutsAndDicuts

/-! ### Stable sets, source/sink sets, sink-stable sets, so-si pairs, and resonant sets -/

section SoSiFoundations
variable {V : Type*} (Q : V → V → Type*)
/-- A subset $Y \subseteq V$ is a *stable set* of `Q` if no arc has both endpoints in $Y$. -/
def IsStableSet (Y : Finset V) : Prop := ∀ ⦃u v : V⦄, u ∈ Y → v ∈ Y → IsEmpty (Q u v)
theorem isStableSet_def (Y : Finset V) :
    IsStableSet Q Y = ∀ ⦃u v : V⦄, u ∈ Y → v ∈ Y → IsEmpty (Q u v) := rfl
@[simp] theorem isStableSet_empty : IsStableSet Q ∅ := fun _ _ hu ↦ absurd hu (notMem_empty _)
/-- Node-level and set-level source and sink predicates on `Q`. -/
def IsSourceNode (v : V) : Prop := ∀ u : V, IsEmpty (Q u v)
theorem isSourceNode_def (v : V) : IsSourceNode Q v = ∀ u : V, IsEmpty (Q u v) := rfl
/-- A node $v \in V$ is a *sink node* of `Q` if no arc leaves $v$. -/
def IsSinkNode (v : V) : Prop := ∀ w : V, IsEmpty (Q v w)
theorem isSinkNode_def (v : V) : IsSinkNode Q v = ∀ w : V, IsEmpty (Q v w) := rfl
/-- A subset $Y \subseteq V$ is a *source set* if every element of $Y$ is a source node. -/
def IsSourceSet (Y : Finset V) : Prop := ∀ v ∈ Y, IsSourceNode Q v
theorem isSourceSet_def (Y : Finset V) : IsSourceSet Q Y = ∀ v ∈ Y, IsSourceNode Q v := rfl
@[simp] theorem isSourceSet_empty : IsSourceSet Q ∅ := fun _ hv ↦ absurd hv (notMem_empty _)
/-- A subset $Y \subseteq V$ is a *sink set* if every element of $Y$ is a sink node. -/
def IsSinkSet (Y : Finset V) : Prop := ∀ v ∈ Y, IsSinkNode Q v
theorem isSinkSet_def (Y : Finset V) : IsSinkSet Q Y = ∀ v ∈ Y, IsSinkNode Q v := rfl
@[simp] theorem isSinkSet_empty : IsSinkSet Q ∅ := fun _ hv ↦ absurd hv (notMem_empty _)
/-- Every source set of a digraph is a stable set. -/
theorem IsSourceSet.isStableSet {Q : V → V → Type*} {Y : Finset V} (h : IsSourceSet Q Y) :
    IsStableSet Q Y := fun u v _ hv ↦ h v hv u
/-- Every sink set of a digraph is a stable set. -/
theorem IsSinkSet.isStableSet {Q : V → V → Type*} {Y : Finset V} (h : IsSinkSet Q Y) :
    IsStableSet Q Y := fun u v hu _ ↦ h u hu v
private lemma isSourceNode_reorientedHom_iff {Q : V → V → Type*}
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} {v : V} :
    IsSourceNode (TauCeti.ReorientedHom Q σ) v ↔
      (∀ u (e : Q u v), σ e = true) ∧ (∀ w (e : Q v w), σ e = false) := by
  refine ⟨fun h ↦ ⟨fun u e ↦ ?_, fun w e ↦ ?_⟩, fun ⟨hin, hout⟩ u ↦ ⟨fun a ↦ ?_⟩⟩
  · by_contra hσ; exact (h u).false (.inl ⟨e, hσ⟩)
  · by_contra hσ; simp only [Bool.not_eq_false] at hσ; exact (h w).false (.inr ⟨e, hσ⟩)
  · rcases a with ⟨e, hne⟩ | ⟨e, he⟩; exacts [hne (hin u e), Bool.false_ne_true (hout u e ▸ he)]
private lemma isSinkNode_reorientedHom_iff {Q : V → V → Type*}
    {σ : ∀ ⦃u v : V⦄, Q u v → Bool} {v : V} :
    IsSinkNode (TauCeti.ReorientedHom Q σ) v ↔
      (∀ w (e : Q v w), σ e = true) ∧ (∀ u (e : Q u v), σ e = false) := by
  refine ⟨fun h ↦ ⟨fun w e ↦ ?_, fun u e ↦ ?_⟩, fun ⟨hout, hin⟩ w ↦ ⟨fun a ↦ ?_⟩⟩
  · by_contra hσ; exact (h w).false (.inl ⟨e, hσ⟩)
  · by_contra hσ; simp only [Bool.not_eq_false] at hσ; exact (h u).false (.inr ⟨e, hσ⟩)
  · rcases a with ⟨e, hne⟩ | ⟨e, he⟩; exacts [hne (hout w e), Bool.false_ne_true (hin w e ▸ he)]
private lemma mem_or_outgoing_of_mem_vertices {Q : V → V → Type*} {x r w : V}
    (s : TauCeti.ArrowWalk Q x r) (hs : w ∈ s.vertices) :
    w = r ∨ ∃ z : V, ∃ e : Q w z, (⟨w, z, e⟩ : Arc Q) ∈ s.arrows := by
  induction s with
  | nil => exact .inl (by simpa using hs)
  | @cons c d s' es ih =>
    change TauCeti.ArrowWalk Q x c at s'; change Q c d at es
    change w ∈ (TauCeti.ArrowWalk.cons s' es).vertices at hs
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hs
    rcases hs with hs' | rfl
    · rcases ih hs' with rfl | ⟨z, ez, hez⟩
      · exact .inr ⟨d, es, by rw [TauCeti.ArrowWalk.arrows_cons]; simp⟩
      · exact .inr ⟨z, ez, by rw [TauCeti.ArrowWalk.arrows_cons]; simp [hez]⟩
    · exact .inl rfl
private lemma exists_outgoing_of_mem_vertices_isCycle {Q : V → V → Type*} {v w : V}
    {γ : TauCeti.ArrowWalk Q v v} (hγ : γ.IsCycle) (hw : w ∈ γ.vertices) :
    ∃ z : V, ∃ e : Q w z, (⟨w, z, e⟩ : Arc Q) ∈ γ.arrows := by
  obtain ⟨hlen, _⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ
  cases γ with
  | nil => simp at hlen
  | @cons u _ p e_last =>
    change TauCeti.ArrowWalk Q v u at p; change Q u v at e_last
    change w ∈ (TauCeti.ArrowWalk.cons p e_last).vertices at hw
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hw
    have hp_mem : w ∈ p.vertices :=
      hw.elim id fun h ↦ h ▸ @Quiver.Path.start_mem_vertices V ⟨Q⟩ v u p
    rcases mem_or_outgoing_of_mem_vertices p hp_mem with rfl | ⟨z, ez, hez⟩
    · exact ⟨v, e_last, by change _ ∈ (TauCeti.ArrowWalk.cons p e_last).arrows; simp⟩
    · exact ⟨z, ez, by change _ ∈ (TauCeti.ArrowWalk.cons p e_last).arrows; simp [hez]⟩
section FiniteGraph
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- A subset $Y \subseteq V$ is *sink-stable* if some dicut-equivalent reorientation makes $Y$ a
sink set. -/
def IsSinkStable (Y : Finset V) : Prop :=
  ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
    IsDicutEquivReorientation Q σ ∧ IsSinkSet (TauCeti.ReorientedHom Q σ) Y
theorem isSinkStable_def (Y : Finset V) :
    IsSinkStable Q Y = ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
      IsDicutEquivReorientation Q σ ∧ IsSinkSet (TauCeti.ReorientedHom Q σ) Y := rfl
/-- A subset $Y \subseteq V$ is *source-stable* if some dicut-equivalent reorientation makes $Y$ a
source set. -/
def IsSourceStable (Y : Finset V) : Prop :=
  ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
    IsDicutEquivReorientation Q σ ∧ IsSourceSet (TauCeti.ReorientedHom Q σ) Y
theorem isSourceStable_def (Y : Finset V) :
    IsSourceStable Q Y = ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
      IsDicutEquivReorientation Q σ ∧ IsSourceSet (TauCeti.ReorientedHom Q σ) Y := rfl
/-- An ordered pair $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$ of disjoint node subsets is a *source-sink*
(*so-si*) *pair* if some dicut-equivalent reorientation makes $Y_{\mathrm{o}}$ a source set and
$Y_{\mathrm{i}}$ a sink set. -/
def IsSoSiPair (Y_o Y_i : Finset V) : Prop :=
  Disjoint Y_o Y_i ∧ ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool, IsDicutEquivReorientation Q σ ∧
    IsSourceSet (TauCeti.ReorientedHom Q σ) Y_o ∧ IsSinkSet (TauCeti.ReorientedHom Q σ) Y_i
theorem isSoSiPair_def (Y_o Y_i : Finset V) :
    IsSoSiPair Q Y_o Y_i = (Disjoint Y_o Y_i ∧ ∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool,
      IsDicutEquivReorientation Q σ ∧ IsSourceSet (TauCeti.ReorientedHom Q σ) Y_o ∧
      IsSinkSet (TauCeti.ReorientedHom Q σ) Y_i) := rfl
/-- A node subset $Y \subseteq V$ is *resonant* if $Y = Y_{\mathrm{o}} \cup Y_{\mathrm{i}}$ for a
source-sink pair $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$. -/
def IsResonant (Y : Finset V) : Prop :=
  ∃ Y_o Y_i : Finset V, Y_o ∪ Y_i = Y ∧ IsSoSiPair Q Y_o Y_i
theorem isResonant_def (Y : Finset V) :
    IsResonant Q Y = ∃ Y_o Y_i : Finset V, Y_o ∪ Y_i = Y ∧ IsSoSiPair Q Y_o Y_i := rfl
end FiniteGraph
section StableFromSoSi
variable {Q : V → V → Type*} [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- Every sink-stable set is a stable set of `Q`. -/
theorem IsSinkStable.isStableSet {Y : Finset V} (h : IsSinkStable Q Y) : IsStableSet Q Y := by
  obtain ⟨σ, -, hsink⟩ := h; intro u v hu hv; refine ⟨fun e ↦ ?_⟩
  exact Bool.false_ne_true (((isSinkNode_reorientedHom_iff.mp (hsink v hv)).2 u e).symm.trans
    ((isSinkNode_reorientedHom_iff.mp (hsink u hu)).1 v e))
/-- Every source-stable set is a stable set of `Q`. -/
theorem IsSourceStable.isStableSet {Y : Finset V} (h : IsSourceStable Q Y) : IsStableSet Q Y := by
  obtain ⟨σ, -, hsrc⟩ := h; intro u v hu hv; refine ⟨fun e ↦ ?_⟩
  exact Bool.false_ne_true (((isSourceNode_reorientedHom_iff.mp (hsrc u hu)).2 v e).symm.trans
    ((isSourceNode_reorientedHom_iff.mp (hsrc v hv)).1 u e))
/-- In any source-sink pair $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$, both $Y_{\mathrm{o}}$ and
$Y_{\mathrm{i}}$ are stable sets of `Q`. -/
theorem IsSoSiPair.isStableSet_both {Y_o Y_i : Finset V} (h : IsSoSiPair Q Y_o Y_i) :
    IsStableSet Q Y_o ∧ IsStableSet Q Y_i :=
  let ⟨_, σ, hσ, hsrc, hsink⟩ := h
  ⟨IsSourceStable.isStableSet ⟨σ, hσ, hsrc⟩, IsSinkStable.isStableSet ⟨σ, hσ, hsink⟩⟩
end StableFromSoSi
section SinkStableProperties
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- A vertex lying on a di-circuit of `Q` never belongs to a sink-stable set of `Q`. -/
theorem notMem_of_isSinkStable_of_mem_diCircuit {Y : Finset V} (hY : IsSinkStable Q Y)
    {v : V} {γ : TauCeti.ArrowWalk Q v v} (hγ : IsDiCircuitWalk Q γ) {w : V}
    (hw : w ∈ γ.vertices) : w ∉ Y := by
  intro hwY; obtain ⟨σ, hσ, hsink⟩ := hY
  obtain ⟨π, hπ⟩ := (isDisjointDicutUnion_iff_potential_aux Q).mp hσ
  have hnonneg : ∀ a ∈ γ.arrows, 0 ≤ TauCeti.potentialDiff π a.2.2 := by
    rintro ⟨x, y, e⟩ -; rw [TauCeti.potentialDiff_apply, hπ e]; split_ifs <;> omega
  have hall_zero := (TauCeti.walkCost_eq_zero_iff_forall_mem_arrows_of_nonneg hnonneg).mp
    (TauCeti.walkCost_potentialDiff_self π γ)
  obtain ⟨z, e, he⟩ := exists_outgoing_of_mem_vertices_isCycle hγ hw
  have he0 : π z - π w = 0 := hall_zero ⟨w, z, e⟩ he
  have h1 := hπ e; simp [(isSinkNode_reorientedHom_iff.mp (hsink w hwY)).1 z e] at h1; omega
end SinkStableProperties

/-! ### Acyclic triangle asymmetry witness for source-sink pairs -/

/-- Acyclic orientation of the triangle on `Fin 3` with arcs $0 \to 1$, $1 \to 2$, and $0 \to 2$. -/
def acyclicTriangleHom (u v : Fin 3) : Type := PLift (u.val < v.val)
instance instFintypeAcyclicTriangleHom (u v : Fin 3) : Fintype (acyclicTriangleHom u v) :=
  inferInstanceAs (Fintype (PLift (u.val < v.val)))
instance instDecidableEqAcyclicTriangleHom (u v : Fin 3) : DecidableEq (acyclicTriangleHom u v) :=
  inferInstanceAs (DecidableEq (PLift (u.val < v.val)))
/-- On `acyclicTriangleHom`, $(\{0\}, \{2\})$ is a so-si pair whereas $(\{2\}, \{0\})$ is not. -/
theorem acyclicTriangle_soSi_asymmetric :
    IsLoopless acyclicTriangleHom ∧ IsWeaklyConnected acyclicTriangleHom ∧
    IsSoSiPair acyclicTriangleHom {0} {2} ∧ ¬ IsSoSiPair acyclicTriangleHom {2} {0} := by
  refine ⟨fun v ↦ ⟨fun e ↦ Nat.lt_irrefl v.val e.down⟩, ⟨fun u v ↦ ?_⟩, ?_, ?_⟩
  · fin_cases u <;> fin_cases v
    exacts [.refl 0, SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩,
      SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩,
      SimpleGraph.Adj.reachable ⟨by decide, .inr ⟨⟨by decide⟩⟩⟩, .refl 1,
      SimpleGraph.Adj.reachable ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩,
      SimpleGraph.Adj.reachable ⟨by decide, .inr ⟨⟨by decide⟩⟩⟩,
      SimpleGraph.Adj.reachable ⟨by decide, .inr ⟨⟨by decide⟩⟩⟩, .refl 2]
  · refine ⟨by decide, fun _ _ _ ↦ false, ⟨∅, by simp, by simp, by simp⟩, ?_, ?_⟩
    · intro v hv u; obtain rfl : v = 0 := mem_singleton.mp hv
      exact ⟨fun a ↦ a.elim (fun ⟨e, _⟩ ↦ absurd e.down (Nat.not_lt_zero u.val))
        fun ⟨_, h⟩ ↦ Bool.false_ne_true h⟩
    · intro v hv w; obtain rfl : v = 2 := mem_singleton.mp hv
      exact ⟨fun a ↦ a.elim (fun ⟨e, _⟩ ↦ by have := w.isLt; have := e.down; omega)
        fun ⟨_, h⟩ ↦ Bool.false_ne_true h⟩
  · rintro ⟨-, σ, hσ, hsrc, hsink⟩
    obtain ⟨π, hπ⟩ := (isDisjointDicutUnion_iff_potential_aux acyclicTriangleHom).mp hσ
    have e01 : acyclicTriangleHom 0 1 := ⟨by decide⟩
    have e12 : acyclicTriangleHom 1 2 := ⟨by decide⟩
    have hp01 : π 1 - π 0 = 1 := by
      simpa [(isSinkNode_reorientedHom_iff.mp (hsink 0 (mem_singleton_self 0))).1 1 e01] using
        hπ e01
    have hp12 : π 2 - π 1 = 1 := by
      simpa [(isSourceNode_reorientedHom_iff.mp (hsrc 2 (mem_singleton_self 2))).1 1 e12] using
        hπ e12
    have hp02 := hπ (⟨by decide⟩ : acyclicTriangleHom 0 2); split_ifs at hp02 <;> omega
end SoSiFoundations

/-! ### Section 3: Characterizing source-sink pairs -/

section Characterizations
section DicutPotentials
variable {V : Type*} (Q : V → V → Type*) [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- Erdős–Frank–Kun disjoint-dicut lemma: $F \subseteq A$ is a union of disjoint one-way cuts iff
$\chi_F = \Delta_\pi$ for an integer-valued node potential $\pi : V \to \mathbb{Z}$. -/
theorem isDisjointDicutUnion_iff_exists_potential {F : Finset (Arc Q)} :
    IsDisjointDicutUnion Q F ↔
      ∃ π : V → ℤ, ∀ ⦃u v : V⦄ (e : Q u v), π v - π u = if (⟨u, v, e⟩ : Arc Q) ∈ F then 1 else 0 :=
  isDisjointDicutUnion_iff_potential_aux Q
/-- Integer-potential characterization of dicut-equivalent reorientations. -/
theorem isDicutEquivReorientation_iff_exists_int_potential {σ : ∀ ⦃u v : V⦄, Q u v → Bool} :
    IsDicutEquivReorientation Q σ ↔ ∃ π : V → ℤ, IsSmallDropping Q π ∧
      ∀ ⦃u v : V⦄ (e : Q u v), σ e = decide (π v - π u = 1) := by
  rw [IsDicutEquivReorientation, isDisjointDicutUnion_iff_exists_potential]
  refine ⟨fun ⟨π, hπ⟩ ↦ ⟨π, fun u v e ↦ ?_, fun u v e ↦ ?_⟩,
    fun ⟨π, hdrop, hσ⟩ ↦ ⟨π, fun u v e ↦ ?_⟩⟩
  · have h := hπ e; split_ifs at h <;> omega
  · have h := hπ e; simp only [mem_filter, mem_univ, true_and] at h
    by_cases hσ : σ e = true <;> simp [hσ] at h ⊢ <;> omega
  · simp only [mem_filter, mem_univ, true_and, hσ e, decide_eq_true_eq]
    rcases hdrop e with h0 | h1 <;> omega
/-- Nonnegative integer potential characterization of dicut-equivalent reorientations. -/
theorem isDicutEquivReorientation_iff_exists_nat_potential {σ : ∀ ⦃u v : V⦄, Q u v → Bool} :
    IsDicutEquivReorientation Q σ ↔ ∃ π : V → ℕ, IsSmallDropping Q (fun v ↦ (π v : ℤ)) ∧
      ∀ ⦃u v : V⦄ (e : Q u v), σ e = decide ((π v : ℤ) - (π u : ℤ) = 1) := by
  rw [isDicutEquivReorientation_iff_exists_int_potential]
  refine ⟨fun ⟨π, hdrop, hσ⟩ ↦ ?_, fun ⟨π, hdrop, hσ⟩ ↦ ⟨fun v ↦ (π v : ℤ), hdrop, hσ⟩⟩
  by_cases hV : (univ : Finset V).Nonempty
  · let m : ℤ := univ.inf' hV π; let π₀ : V → ℕ := fun v ↦ (π v - m).toNat
    have hdiff : ∀ u v : V, (π₀ v : ℤ) - (π₀ u : ℤ) = π v - π u := fun u v ↦ by
      have := inf'_le π (mem_univ u); have := inf'_le π (mem_univ v); simp only [π₀]; omega
    exact ⟨π₀, fun u v e ↦ by rw [hdiff]; exact hdrop e, fun u v e ↦ by rw [hdiff]; exact hσ e⟩
  · refine ⟨fun _ ↦ 0, fun u _ _ ↦ ?_, fun u _ _ ↦ ?_⟩ <;>
      exact absurd (mem_univ u) (by rw [not_nonempty_iff_eq_empty.mp hV]; simp)
end DicutPotentials

section ExtendedGallai
variable {V : Type*} {Q : V → V → Type*} {L : Type*}
/-- Sum of an assignment $g$ along the forward steps (`.inl e`) of a residual walk $p$. -/
def forwardWalkSum [AddCommMonoid L] (g : TauCeti.Assignment Q L) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) : L :=
  TauCeti.walkCost (fun _ _ a ↦ Sum.elim (fun e ↦ g e) (fun _ ↦ 0) a) p
/-- Sum of an assignment $f$ along the backward steps (`.inr e`) of a residual walk $p$. -/
def backwardWalkSum [AddCommMonoid L] (f : TauCeti.Assignment Q L) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) : L :=
  TauCeti.walkCost (fun _ _ a ↦ Sum.elim (fun _ ↦ 0) (fun e ↦ f e) a) p

private lemma walkCost_gallaiAux_eq [AddCommGroup L] (f g : TauCeti.Assignment Q L) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) :
    TauCeti.walkCost (fun _ _ a ↦ Sum.elim (fun e ↦ g e) (fun e ↦ -f e) a) p =
      forwardWalkSum g p - backwardWalkSum f p := by
  have heq : (fun _ _ a ↦ Sum.elim (fun e ↦ g e) (fun e ↦ -f e) a :
      TauCeti.Assignment (TauCeti.ResidualHom Q) L) =
      (fun _ _ a ↦ Sum.elim (fun e ↦ g e) (fun _ ↦ 0) a) -
      (fun _ _ a ↦ Sum.elim (fun _ ↦ 0) (fun e ↦ f e) a) := by
    funext _ _ a; rcases a with e | e <;> simp
  rw [heq, TauCeti.walkCost_sub]; rfl
private lemma isPath_of_isCycle_cons {R : V → V → Type*} {v₀ w : V}
    {q : TauCeti.ArrowWalk R v₀ w} {a : R w v₀} (h : (q.cons a).IsCycle) : q.IsPath := by
  obtain ⟨_, hnd⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp h
  have hne : q.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨R⟩ v₀ w q
  have hhead : q.vertices = v₀ :: q.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨R⟩ v₀ w q)
  rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne,
    List.nodup_append] at hnd
  rw [TauCeti.ArrowWalk.isPath_def, hhead, List.nodup_cons]
  exact ⟨fun hv ↦ hnd.2.2 v₀ hv v₀ (List.mem_singleton_self v₀) rfl, hnd.1⟩
private lemma not_antiparallel_mem_arrows_of_isPath {R : V → V → Type*} {v₀ w x y : V}
    {q : TauCeti.ArrowWalk R v₀ w} (hq : q.IsPath) (hxy : x ≠ y) {a₁ : R x y} {a₂ : R y x}
    (h₁ : (⟨x, y, a₁⟩ : Arc R) ∈ q.arrows) (h₂ : (⟨y, x, a₂⟩ : Arc R) ∈ q.arrows) : False := by
  obtain ⟨p₁, p₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows h₁
  rw [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
    TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
    List.singleton_append, List.mem_append, List.mem_cons] at h₂
  rcases h₂ with hp₁ | heq | hp₂
  · have hcomp : p₁.comp (((TauCeti.ArrowWalk.nil x).cons a₁).comp p₂) = (p₁.cons a₁).comp p₂ := by
      simpa [Quiver.Path.comp_assoc] using
        (@Quiver.Path.comp_assoc V ⟨R⟩ v₀ x y w p₁ ((TauCeti.ArrowWalk.nil x).cons a₁) p₂).symm
    exact ((hcomp ▸ hq).of_comp_left).target_notMem_vertices_of_cons
      (TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p₁ hp₁)
  · exact hxy (Sigma.mk.inj_iff.mp heq).1.symm
  · have hp₂_path := hq.of_comp_right
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_nil_cons_comp,
      List.nodup_cons] at hp₂_path
    exact hp₂_path.1 (TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p₂ ▸
      List.mem_cons_of_mem y (List.mem_map_of_mem (f := fun s ↦ s.2.1) hp₂))
private lemma eq_symm_of_underlyingArc_eq_of_ne {s₁ s₂ : Arc (TauCeti.ResidualHom Q)}
    (hne : s₁ ≠ s₂) (heq : underlyingArc s₁.2.2 = underlyingArc s₂.2.2) :
    s₁ = ⟨s₂.2.1, s₂.1, TauCeti.ResidualHom.symm s₂.2.2⟩ := by
  rcases s₁ with ⟨x₁, y₁, e₁ | e₁⟩ <;> rcases s₂ with ⟨x₂, y₂, e₂ | e₂⟩ <;>
    simp only [underlyingArc_inl, underlyingArc_inr] at heq <;>
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.mp heq <;>
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h1) <;> obtain rfl := eq_of_heq h2
  exacts [absurd rfl hne, rfl, rfl, absurd rfl hne]
/-- Extended Gallai tension lemma over any linearly ordered additive commutative group $L$. -/
theorem exists_feasible_potential_iff_forall_isCircuitWalk [Finite V] [∀ u v, Finite (Q u v)]
    [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L] (hloop : IsLoopless Q)
    {f g : TauCeti.Assignment Q L} (hfg : ∀ ⦃u v : V⦄ (e : Q u v), f e ≤ g e) :
    (∃ π : V → L, ∀ ⦃u v : V⦄ (e : Q u v), f e ≤ π v - π u ∧ π v - π u ≤ g e) ↔
      ∀ (v : V) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v), IsCircuitWalk Q γ →
        backwardWalkSum f γ ≤ forwardWalkSum g γ := by
  have _ : ∀ u v, Finite (TauCeti.ResidualHom Q u v) := fun u v ↦ by
    have _ := Fintype.ofFinite (Q u v); have _ := Fintype.ofFinite (Q v u)
    exact Finite.of_fintype (Q u v ⊕ Q v u)
  let c : TauCeti.Assignment (TauCeti.ResidualHom Q) L :=
    fun _ _ a ↦ Sum.elim (fun e ↦ g e) (fun e ↦ -f e) a
  have hpot_iff : (∃ π : V → L, ∀ ⦃u v : V⦄ (e : Q u v), f e ≤ π v - π u ∧ π v - π u ≤ g e) ↔
      ∃ π : V → L, ∀ ⦃u v : V⦄ (a : TauCeti.ResidualHom Q u v), π v - π u ≤ c a := by
    refine exists_congr fun π ↦ ⟨fun h u v a ↦ ?_, fun h u v e ↦ ?_⟩
    · rcases a with e | e
      · exact (h e).2
      · change π v - π u ≤ -f e; rw [← neg_sub (π u) (π v)]; exact neg_le_neg (h e).1
    · have hr : π u - π v ≤ -f e := h (.inr e)
      exact ⟨by simpa only [neg_sub, neg_neg] using neg_le_neg hr, h (.inl e)⟩
  rw [hpot_iff, TauCeti.exists_potential_iff_forall_closed_walkCost_nonneg]
  refine ⟨fun hclosed v γ hγ ↦ sub_nonneg.mp (walkCost_gallaiAux_eq f g γ ▸ hclosed v γ),
    fun hcirc ↦ TauCeti.walkCost_nonneg_of_forall_isCycle_nonneg fun v₀ γ hγ ↦ ?_⟩
  by_cases hnd : (γ.arrows.map fun s ↦ underlyingArc s.2.2).Nodup
  · rw [walkCost_gallaiAux_eq]; exact sub_nonneg.mpr (hcirc v₀ γ ⟨hγ, hnd⟩)
  · cases γ with
    | nil => obtain ⟨hlen, _⟩ := (TauCeti.ArrowWalk.isCycle_def _).mp hγ; simp at hlen
    | @cons w _ q a_last =>
      change TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v₀ w at q
      change TauCeti.ResidualHom Q w v₀ at a_last
      have hq_path : q.IsPath := isPath_of_isCycle_cons hγ
      have hq_map_nd : (q.arrows.map fun s ↦ underlyingArc s.2.2).Nodup := by
        rw [List.nodup_map_iff_inj_on hq_path.nodup_arrows]
        intro s₁ hs₁ s₂ hs₂ heq; by_contra hne
        have hse := eq_symm_of_underlyingArc_eq_of_ne hne heq; subst hse
        have hxy : s₂.2.1 ≠ s₂.1 := by
          rcases s₂ with ⟨x, y, e | e⟩; exacts [(ne_of_arc hloop e).symm, ne_of_arc hloop e]
        exact not_antiparallel_mem_arrows_of_isPath hq_path hxy hs₁ hs₂
      change ¬ ((TauCeti.ArrowWalk.cons q a_last).arrows.map fun s ↦ underlyingArc s.2.2).Nodup
        at hnd
      rw [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
        List.nodup_append] at hnd
      have hex : ∃ s ∈ q.arrows, underlyingArc s.2.2 = underlyingArc a_last := by
        by_contra! hall
        exact hnd ⟨hq_map_nd, List.nodup_singleton _, fun u hu _ hv heq ↦ by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
          exact hall s hs (heq.trans (List.mem_singleton.mp hv))⟩
      obtain ⟨s, hs, heq_u⟩ := hex; have hcyc_nd := hγ.nodup_arrows
      change (TauCeti.ArrowWalk.cons q a_last).arrows.Nodup at hcyc_nd
      rw [TauCeti.ArrowWalk.arrows_cons, List.nodup_append] at hcyc_nd
      have hs_ne : s ≠ ⟨w, v₀, a_last⟩ := fun h ↦
        hcyc_nd.2.2 s hs ⟨w, v₀, a_last⟩ (List.mem_singleton_self _) h
      have hse := eq_symm_of_underlyingArc_eq_of_ne hs_ne heq_u; subst hse
      change 0 ≤ TauCeti.walkCost c (TauCeti.ArrowWalk.cons q a_last)
      rw [hq_path.eq_cons_of_mem_arrows hs, TauCeti.walkCost_cons, TauCeti.walkCost_cons,
        TauCeti.walkCost_nil, zero_add]
      rcases a_last with e | e
      · change 0 ≤ -f e + g e; rw [add_comm, ← sub_eq_add_neg]; exact sub_nonneg.mpr (hfg e)
      · change 0 ≤ g e + -f e; rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (hfg e)
end ExtendedGallai

/-! ### Partition characterization and source-sink pair characterization -/

section ArcClassification
variable {V : Type*} (Q : V → V → Type*)
/-- Number of forward steps of $p$ whose underlying arc belongs to $S \subseteq A$. -/
def forwardArcCount [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (S : Finset (Arc Q)) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) : ℤ :=
  forwardWalkSum (fun x y e ↦ if (⟨x, y, e⟩ : Arc Q) ∈ S then 1 else 0) p
/-- Number of backward steps of $p$ whose underlying arc belongs to $S \subseteq A$. -/
def backwardArcCount [DecidableEq V] [∀ u v, DecidableEq (Q u v)] (S : Finset (Arc Q)) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) : ℤ :=
  backwardWalkSum (fun x y e ↦ if (⟨x, y, e⟩ : Arc Q) ∈ S then 1 else 0) p
theorem forwardArcCount_union_disjoint [DecidableEq V] [∀ u v, DecidableEq (Q u v)]
    {S₁ S₂ : Finset (Arc Q)} (h : Disjoint S₁ S₂) {u v : V}
    (p : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) u v) :
    forwardArcCount Q (S₁ ∪ S₂) p = forwardArcCount Q S₁ p + forwardArcCount Q S₂ p := by
  have heq : (fun x y (a : TauCeti.ResidualHom Q x y) ↦
      Sum.elim (fun e ↦ if (⟨x, y, e⟩ : Arc Q) ∈ S₁ ∪ S₂ then (1 : ℤ) else 0) (fun _ ↦ 0) a) =
      (fun x y a ↦
        Sum.elim (fun e ↦ if (⟨x, y, e⟩ : Arc Q) ∈ S₁ then (1 : ℤ) else 0) (fun _ ↦ 0) a) +
      (fun x y a ↦
        Sum.elim (fun e ↦ if (⟨x, y, e⟩ : Arc Q) ∈ S₂ then (1 : ℤ) else 0) (fun _ ↦ 0) a) := by
    funext x y a; rcases a with e | e
    · simp only [Sum.elim_inl, Pi.add_apply, mem_union]
      by_cases h1 : (⟨x, y, e⟩ : Arc Q) ∈ S₁ <;> by_cases h2 : (⟨x, y, e⟩ : Arc Q) ∈ S₂
      exacts [absurd h2 (Finset.disjoint_left.mp h h1), by simp [h1, h2], by simp [h1, h2],
        by simp [h1, h2]]
    · simp
  change TauCeti.walkCost _ p = _; rw [heq, TauCeti.walkCost_add]; rfl
/-- An arc $e = uv$ is *incorrect* if $v \in Y_{\mathrm{o}}$ or $u \in Y_{\mathrm{i}}$. -/
def IsIncorrectArc {Q : V → V → Type*} (Y_o Y_i : Finset V) (a : Arc Q) : Prop :=
  a.2.1 ∈ Y_o ∨ a.1 ∈ Y_i
/-- An arc $e = uv$ is *correct* if $u \in Y_{\mathrm{o}}$ or $v \in Y_{\mathrm{i}}$. -/
def IsCorrectArc {Q : V → V → Type*} (Y_o Y_i : Finset V) (a : Arc Q) : Prop :=
  a.1 ∈ Y_o ∨ a.2.1 ∈ Y_i
/-- An arc is *neutral* if it is neither incorrect nor correct. -/
def IsNeutralArc {Q : V → V → Type*} (Y_o Y_i : Finset V) (a : Arc Q) : Prop :=
  ¬ IsIncorrectArc Y_o Y_i a ∧ ¬ IsCorrectArc Y_o Y_i a
section FiniteV
variable [Fintype V] [DecidableEq V] [∀ u v, Fintype (Q u v)]
/-- Finite set of incorrect arcs for $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$. -/
def incorrectArcs (Y_o Y_i : Finset V) : Finset (Arc Q) :=
  univ.filter fun a ↦ a.2.1 ∈ Y_o ∨ a.1 ∈ Y_i
/-- Finite set of correct arcs for $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$. -/
def correctArcs (Y_o Y_i : Finset V) : Finset (Arc Q) :=
  univ.filter fun a ↦ a.1 ∈ Y_o ∨ a.2.1 ∈ Y_i
/-- Finite set of neutral arcs for $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$. -/
def neutralArcs (Y_o Y_i : Finset V) : Finset (Arc Q) :=
  univ.filter fun a ↦ ¬ (a.2.1 ∈ Y_o ∨ a.1 ∈ Y_i) ∧ ¬ (a.1 ∈ Y_o ∨ a.2.1 ∈ Y_i)
@[simp, grind =] theorem mem_incorrectArcs_iff {Y_o Y_i : Finset V} {a : Arc Q} :
    a ∈ incorrectArcs Q Y_o Y_i ↔ IsIncorrectArc Y_o Y_i a := by
  simp [incorrectArcs, IsIncorrectArc]
@[simp, grind =] theorem mem_correctArcs_iff {Y_o Y_i : Finset V} {a : Arc Q} :
    a ∈ correctArcs Q Y_o Y_i ↔ IsCorrectArc Y_o Y_i a := by simp [correctArcs, IsCorrectArc]
@[simp, grind =] theorem mem_neutralArcs_iff {Y_o Y_i : Finset V} {a : Arc Q} :
    a ∈ neutralArcs Q Y_o Y_i ↔ IsNeutralArc Y_o Y_i a := by
  simp [neutralArcs, IsNeutralArc, IsIncorrectArc, IsCorrectArc]
end FiniteV
end ArcClassification

section PartitionAndSoSiChar
variable {V : Type*} (Q : V → V → Type*) [Fintype V] [DecidableEq V]
  [∀ u v, Fintype (Q u v)] [∀ u v, DecidableEq (Q u v)]
/-- Three-way characterization of when an arc-set partition $\{F, R, N\}$ of a loopless digraph `Q`
admits a dicut-equivalent reorientation fixing $F$ and reversing $R$. -/
theorem tfae_partition_dicutEquiv (hloop : IsLoopless Q) {F R N : Finset (Arc Q)}
    (hFR : Disjoint F R) (hFN : Disjoint F N) (hRN : Disjoint R N) (hpart : F ∪ R ∪ N = univ) :
    [∃ σ : ∀ ⦃u v : V⦄, Q u v → Bool, IsDicutEquivReorientation Q σ ∧
       (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ R → σ e = true) ∧
       (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ F → σ e = false),
     ∃ π : V → ℤ, IsSmallDropping Q π ∧
       (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ R → π v - π u = 1) ∧
       (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ F → π v - π u = 0),
     ∀ (v : V) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v), IsCircuitWalk Q γ →
       backwardArcCount Q R γ ≤ forwardArcCount Q (R ∪ N) γ].TFAE := by
  have _ := hRN
  tfae_have 1 ↔ 2 := by
    refine ⟨fun ⟨σ, hσ, hR, hF⟩ ↦ ?_, fun ⟨π, hdrop, hR, hF⟩ ↦ ?_⟩
    · obtain ⟨π, hdrop, hσ_eq⟩ := (isDicutEquivReorientation_iff_exists_int_potential Q).mp hσ
      refine ⟨π, hdrop, fun u v e he ↦ ?_, fun u v e he ↦ ?_⟩
      · have h := hR e he; rw [hσ_eq e, decide_eq_true_eq] at h; exact h
      · have h := hF e he; rw [hσ_eq e, decide_eq_false_iff_not] at h
        exact (hdrop e).resolve_right h
    · refine ⟨fun u v _ ↦ decide (π v - π u = 1),
        (isDicutEquivReorientation_iff_exists_int_potential Q).mpr ⟨π, hdrop, fun _ _ _ ↦ rfl⟩,
        fun u v e he ↦ decide_eq_true (hR e he),
        fun u v e he ↦ decide_eq_false (by rw [hF e he]; omega)⟩
  tfae_have 2 ↔ 3 := by
    let f : TauCeti.Assignment Q ℤ := fun u v e ↦ if (⟨u, v, e⟩ : Arc Q) ∈ R then 1 else 0
    let g : TauCeti.Assignment Q ℤ := fun u v e ↦ if (⟨u, v, e⟩ : Arc Q) ∈ R ∪ N then 1 else 0
    have hfg : ∀ ⦃u v : V⦄ (e : Q u v), f e ≤ g e := fun u v e ↦ by
      simp only [f, g, mem_union]; split_ifs with h1 h2
      exacts [by omega, absurd (.inl h1) h2, by omega, by omega]
    have hmem_part : ∀ (a : Arc Q), a ∈ R ∪ N ↔ a ∉ F := fun a ↦ by
      have ha : a ∈ F ∪ R ∪ N := hpart ▸ mem_univ a; simp only [mem_union] at ha ⊢
      exact ⟨fun h haF ↦ h.elim (Finset.disjoint_left.mp hFR haF)
        (Finset.disjoint_left.mp hFN haF), fun _ ↦ by tauto⟩
    have hpot_iff : (∃ π : V → ℤ, IsSmallDropping Q π ∧
        (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ R → π v - π u = 1) ∧
        (∀ ⦃u v : V⦄ (e : Q u v), (⟨u, v, e⟩ : Arc Q) ∈ F → π v - π u = 0)) ↔
        ∃ π : V → ℤ, ∀ ⦃u v : V⦄ (e : Q u v), f e ≤ π v - π u ∧ π v - π u ≤ g e := by
      refine exists_congr fun π ↦ ⟨fun ⟨hdrop, hR, hF⟩ u v e ↦ ?_, fun h ↦ ⟨?_, ?_, ?_⟩⟩
      · simp only [f, g, hmem_part]; by_cases heR : (⟨u, v, e⟩ : Arc Q) ∈ R
        · simp [heR, Finset.disjoint_right.mp hFR heR, hR e heR]
        · by_cases heF : (⟨u, v, e⟩ : Arc Q) ∈ F
          · simp [heR, heF, hF e heF]
          · rcases hdrop e with h0 | h1 <;> [rw [h0]; rw [h1]] <;> simp [heR, heF]
      · intro u v e; have ⟨h1, h2⟩ := h e; simp only [f, g] at h1 h2; split_ifs at h1 h2 <;> omega
      · intro u v e heR; have ⟨h1, h2⟩ := h e; simp only [f, g, heR, ite_true] at h1 h2
        split_ifs at h2 <;> omega
      · intro u v e heF; have ⟨h1, h2⟩ := h e
        have heRN : (⟨u, v, e⟩ : Arc Q) ∉ R ∪ N := mt (hmem_part _).mp (not_not.mpr heF)
        have heR : (⟨u, v, e⟩ : Arc Q) ∉ R := fun hr ↦ heRN (mem_union_left N hr)
        simp only [f, g, heR, heRN, ite_false] at h1 h2; omega
    exact hpot_iff.trans (exists_feasible_potential_iff_forall_isCircuitWalk hloop hfg)
  tfae_finish
/-- Unconditional potential characterization of source-sink pairs for disjoint subsets. -/
theorem isSoSiPair_iff_exists_smallDropping {Y_o Y_i : Finset V} (hdisj : Disjoint Y_o Y_i) :
    IsSoSiPair Q Y_o Y_i ↔ ∃ π : V → ℤ, IsSmallDropping Q π ∧
      (∀ ⦃u v : V⦄ (e : Q u v), IsIncorrectArc Y_o Y_i ⟨u, v, e⟩ → π v - π u = 1) ∧
      (∀ ⦃u v : V⦄ (e : Q u v), IsCorrectArc Y_o Y_i ⟨u, v, e⟩ → π v - π u = 0) := by
  rw [isSoSiPair_def]
  simp only [hdisj, true_and, isDicutEquivReorientation_iff_exists_int_potential]
  refine ⟨fun ⟨σ, ⟨π, hdrop, hσ⟩, hsrc, hsink⟩ ↦ ⟨π, hdrop, fun u v e hinc ↦ ?_,
      fun u v e hcor ↦ ?_⟩, fun ⟨π, hdrop, hinc, hcor⟩ ↦ ?_⟩
  · have hσe : σ e = true := hinc.elim
      (fun hv ↦ (isSourceNode_reorientedHom_iff.mp (hsrc v hv)).1 u e)
      (fun hu ↦ (isSinkNode_reorientedHom_iff.mp (hsink u hu)).1 v e)
    rw [hσ e, decide_eq_true_eq] at hσe; exact hσe
  · have hσe : σ e = false := hcor.elim
      (fun hu ↦ (isSourceNode_reorientedHom_iff.mp (hsrc u hu)).2 v e)
      (fun hv ↦ (isSinkNode_reorientedHom_iff.mp (hsink v hv)).2 u e)
    rw [hσ e, decide_eq_false_iff_not] at hσe; exact (hdrop e).resolve_right hσe
  · refine ⟨fun u v _ ↦ decide (π v - π u = 1), ⟨π, hdrop, fun _ _ _ ↦ rfl⟩,
      fun v hv ↦ isSourceNode_reorientedHom_iff.mpr
        ⟨fun u e ↦ decide_eq_true (hinc e (.inl hv)),
         fun w e ↦ decide_eq_false (by rw [hcor e (.inl hv)]; omega)⟩,
      fun v hv ↦ isSinkNode_reorientedHom_iff.mpr
        ⟨fun w e ↦ decide_eq_true (hinc e (.inr hv)),
         fun u e ↦ decide_eq_false (by rw [hcor e (.inr hv)]; omega)⟩⟩
/-- Four-way equivalence: $Y$ is sink-stable, source-stable, $(Y, \emptyset)$ so-si, and
$(\emptyset, Y)$ so-si. -/
theorem tfae_isSinkStable (Y : Finset V) :
    [IsSinkStable Q Y, IsSourceStable Q Y, IsSoSiPair Q Y ∅, IsSoSiPair Q ∅ Y].TFAE := by
  tfae_have 1 ↔ 4 := ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨Finset.disjoint_empty_left Y, σ, hσ, by simp, h⟩,
    fun ⟨_, σ, hσ, _, h⟩ ↦ ⟨σ, hσ, h⟩⟩
  tfae_have 2 ↔ 3 := ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨Finset.disjoint_empty_right Y, σ, hσ, h, by simp⟩,
    fun ⟨_, σ, hσ, h, _⟩ ↦ ⟨σ, hσ, h⟩⟩
  tfae_have 3 → 4 := fun h3 ↦ by
    have hstab := h3.isStableSet_both.1
    obtain ⟨π, hdrop, hinc, hcor⟩ :=
      (isSoSiPair_iff_exists_smallDropping Q (Finset.disjoint_empty_right Y)).mp h3
    refine (isSoSiPair_iff_exists_smallDropping Q (Finset.disjoint_empty_left Y)).mpr
      ⟨fun x ↦ π x - if x ∈ Y then 1 else 0, fun u v e ↦ ?_, fun u v e h ↦ ?_, fun u v e h ↦ ?_⟩
    · by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y
      exacts [(hstab hu hv).elim e, by have := hcor e (.inl hu); simp [hu, hv]; omega,
        by have := hinc e (.inl hv); simp [hu, hv]; omega,
        by simpa only [hu, hv, ite_false, sub_zero] using hdrop e]
    · have hu : u ∈ Y := h.resolve_left (notMem_empty v)
      have hv : v ∉ Y := fun hv ↦ (hstab hu hv).false e
      have := hcor e (.inl hu); simp [hu, hv]; omega
    · have hv : v ∈ Y := h.resolve_left (notMem_empty u)
      have hu : u ∉ Y := fun hu ↦ (hstab hu hv).false e
      have := hinc e (.inl hv); simp [hu, hv]; omega
  tfae_have 4 → 3 := fun h4 ↦ by
    have hstab := h4.isStableSet_both.2
    obtain ⟨π, hdrop, hinc, hcor⟩ :=
      (isSoSiPair_iff_exists_smallDropping Q (Finset.disjoint_empty_left Y)).mp h4
    refine (isSoSiPair_iff_exists_smallDropping Q (Finset.disjoint_empty_right Y)).mpr
      ⟨fun x ↦ π x + if x ∈ Y then 1 else 0, fun u v e ↦ ?_, fun u v e h ↦ ?_, fun u v e h ↦ ?_⟩
    · by_cases hu : u ∈ Y <;> by_cases hv : v ∈ Y
      exacts [(hstab hu hv).elim e, by have := hinc e (.inr hu); simp [hu, hv]; omega,
        by have := hcor e (.inr hv); simp [hu, hv]; omega,
        by simpa only [hu, hv, ite_false, add_zero] using hdrop e]
    · have hv : v ∈ Y := h.resolve_right (notMem_empty u)
      have hu : u ∉ Y := fun hu ↦ (hstab hu hv).false e
      have := hcor e (.inr hv); simp [hu, hv]; omega
    · have hu : u ∈ Y := h.resolve_right (notMem_empty v)
      have hv : v ∉ Y := fun hv ↦ (hstab hu hv).false e
      have := hinc e (.inr hu); simp [hu, hv]; omega
  tfae_finish
/-- Every sink-stable set is resonant. -/
theorem isResonant_of_isSinkStable {Y : Finset V} (h : IsSinkStable Q Y) : IsResonant Q Y :=
  ⟨∅, Y, empty_union Y, ((tfae_isSinkStable Q Y).out 1 4).mp h⟩
/-- Every source-stable set is resonant. -/
theorem isResonant_of_isSourceStable {Y : Finset V} (h : IsSourceStable Q Y) : IsResonant Q Y :=
  ⟨Y, ∅, union_empty Y, ((tfae_isSinkStable Q Y).out 2 3).mp h⟩
/-- Three-way characterization of source-sink pairs for disjoint stable sets $Y_{\mathrm{o}}$ and
$Y_{\mathrm{i}}$ of a loopless digraph `Q`. -/
theorem tfae_isSoSiPair_of_isStableSet (hloop : IsLoopless Q) {Y_o Y_i : Finset V}
    (hdisj : Disjoint Y_o Y_i) (hstab_o : IsStableSet Q Y_o) (hstab_i : IsStableSet Q Y_i) :
    [IsSoSiPair Q Y_o Y_i,
     ∃ π : V → ℤ, IsSmallDropping Q π ∧
       (∀ ⦃u v : V⦄ (e : Q u v), IsIncorrectArc Y_o Y_i ⟨u, v, e⟩ → π v - π u = 1) ∧
       (∀ ⦃u v : V⦄ (e : Q u v), IsCorrectArc Y_o Y_i ⟨u, v, e⟩ → π v - π u = 0),
     ∀ (v : V) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v), IsCircuitWalk Q γ →
       backwardArcCount Q (incorrectArcs Q Y_o Y_i) γ ≤
         forwardArcCount Q (incorrectArcs Q Y_o Y_i ∪ neutralArcs Q Y_o Y_i) γ].TFAE := by
  let F := correctArcs Q Y_o Y_i; let R := incorrectArcs Q Y_o Y_i; let N := neutralArcs Q Y_o Y_i
  have hFR : Disjoint F R := by
    rw [Finset.disjoint_left]; rintro ⟨u, v, e⟩ hF hR
    rw [mem_correctArcs_iff] at hF; rw [mem_incorrectArcs_iff] at hR
    rcases hF with hu | hv <;> rcases hR with hv' | hu'
    exacts [(hstab_o hu hv').false e, Finset.disjoint_left.mp hdisj hu hu',
      Finset.disjoint_right.mp hdisj hv hv', (hstab_i hu' hv).false e]
  have hFN : Disjoint F N := Finset.disjoint_left.mpr fun _ hF hN ↦
    (mem_neutralArcs_iff Q |>.mp hN).2 (mem_correctArcs_iff Q |>.mp hF)
  have hRN : Disjoint R N := Finset.disjoint_left.mpr fun _ hR hN ↦
    (mem_neutralArcs_iff Q |>.mp hN).1 (mem_incorrectArcs_iff Q |>.mp hR)
  have hpart : F ∪ R ∪ N = univ := by
    ext a; simp only [F, R, N, mem_union, mem_correctArcs_iff, mem_incorrectArcs_iff,
      mem_neutralArcs_iff, IsNeutralArc, mem_univ, iff_true]; tauto
  have htfae := tfae_partition_dicutEquiv Q hloop hFR hFN hRN hpart
  tfae_have 1 ↔ 2 := isSoSiPair_iff_exists_smallDropping Q hdisj
  tfae_have 2 ↔ 3 := by
    have h23 := htfae.out 2 3; simp only [F, R, mem_incorrectArcs_iff, mem_correctArcs_iff] at h23
    exact h23
  tfae_finish
/-- Exact characterization of source-sink pairs for arbitrary disjoint vertex sets $Y_{\mathrm{o}}$
and $Y_{\mathrm{i}}$ of a loopless digraph `Q`. -/
theorem isSoSiPair_iff_isStableSet_and_circuit_bound (hloop : IsLoopless Q) {Y_o Y_i : Finset V}
    (hdisj : Disjoint Y_o Y_i) :
    IsSoSiPair Q Y_o Y_i ↔ IsStableSet Q Y_o ∧ IsStableSet Q Y_i ∧
      ∀ (v : V) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q) v v), IsCircuitWalk Q γ →
        backwardArcCount Q (incorrectArcs Q Y_o Y_i) γ ≤
          forwardArcCount Q (incorrectArcs Q Y_o Y_i ∪ neutralArcs Q Y_o Y_i) γ := by
  refine ⟨fun h ↦ ?_, fun ⟨ho, hi, hcirc⟩ ↦ ?_⟩
  · obtain ⟨ho, hi⟩ := h.isStableSet_both
    exact ⟨ho, hi, ((tfae_isSoSiPair_of_isStableSet Q hloop hdisj ho hi).out 1 3).mp h⟩
  · exact ((tfae_isSoSiPair_of_isStableSet Q hloop hdisj ho hi).out 3 1).mp hcirc
end PartitionAndSoSiChar

/-! ### Source-errata 4-cycle counterexamples for Section 3 -/

section Counterexamples
/-- Directed 2-connected bipartite planar 4-cycle with arcs $0 \to 1, 0 \to 2, 2 \to 3, 1 \to 3$. -/
def soSiCounterexampleHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 3))
instance instFintypeSoSiCounterexampleHom (u v : Fin 4) : Fintype (soSiCounterexampleHom u v) :=
  inferInstanceAs (Fintype (PLift _))
instance instDecidableEqSoSiCounterexampleHom (u v : Fin 4) :
    DecidableEq (soSiCounterexampleHom u v) := inferInstanceAs (DecidableEq (PLift _))
/-- On `soSiCounterexampleHom` with $Y_{\mathrm{o}} = \{0, 1\}$ and $Y_{\mathrm{i}} = \emptyset$,
both circuit bounds hold on every circuit, yet $(Y_{\mathrm{o}}, Y_{\mathrm{i}})$ is not a
source-sink pair since $Y_{\mathrm{o}}$ is not stable. -/
theorem soSiCounterexample_not_isSoSiPair_of_circuit_bound :
    IsLoopless soSiCounterexampleHom ∧ IsWeaklyConnected soSiCounterexampleHom ∧
    2 ≤ Fintype.card (Fin 4) ∧ Disjoint ({0, 1} : Finset (Fin 4)) ∅ ∧
    (∀ (v : Fin 4) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom soSiCounterexampleHom) v v),
       IsCircuitWalk soSiCounterexampleHom γ →
       backwardArcCount soSiCounterexampleHom (incorrectArcs soSiCounterexampleHom {0, 1} ∅) γ ≤
       forwardArcCount soSiCounterexampleHom
         (incorrectArcs soSiCounterexampleHom {0, 1} ∅ ∪
           neutralArcs soSiCounterexampleHom {0, 1} ∅) γ) ∧
    (∀ (v : Fin 4) (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom soSiCounterexampleHom) v v),
       IsCircuitWalk soSiCounterexampleHom γ →
       backwardArcCount soSiCounterexampleHom (incorrectArcs soSiCounterexampleHom {0, 1} ∅) γ ≤
       forwardArcCount soSiCounterexampleHom
         (correctArcs soSiCounterexampleHom {0, 1} ∅ ∪
           neutralArcs soSiCounterexampleHom {0, 1} ∅) γ) ∧
    ¬ IsSoSiPair soSiCounterexampleHom {0, 1} ∅ := by
  let Q₀ := soSiCounterexampleHom
  have hloop : IsLoopless Q₀ := fun v ↦ ⟨fun e ↦ by fin_cases v <;> exact absurd e.down (by decide)⟩
  have h01 : (underlyingSimpleGraph Q₀).Adj 0 1 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have h02 : (underlyingSimpleGraph Q₀).Adj 0 2 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have h23 : (underlyingSimpleGraph Q₀).Adj 2 3 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have hr0 : ∀ v : Fin 4, (underlyingSimpleGraph Q₀).Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [.refl 0, h01.reachable, h02.reachable, h02.reachable.trans h23.reachable]
  refine ⟨hloop, ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩, by decide,
    Finset.disjoint_empty_right _, ?_, ?_, ?_⟩
  · let f : TauCeti.Assignment Q₀ ℤ := fun u v e ↦
      if (⟨u, v, e⟩ : Arc Q₀) ∈ incorrectArcs Q₀ {0, 1} ∅ then 1 else 0
    let g : TauCeti.Assignment Q₀ ℤ := fun u v e ↦
      if (⟨u, v, e⟩ : Arc Q₀) ∈ incorrectArcs Q₀ {0, 1} ∅ ∪ neutralArcs Q₀ {0, 1} ∅ then 1 else 0
    have hfg : ∀ ⦃u v : Fin 4⦄ (e : Q₀ u v), f e ≤ g e := fun u v e ↦ by
      simp only [f, g, mem_union]; split_ifs with h1 h2
      exacts [by omega, absurd (.inl h1) h2, by omega, by omega]
    refine (exists_feasible_potential_iff_forall_isCircuitWalk hloop hfg).mp
      ⟨fun i : Fin 4 ↦ if i = 1 ∨ i = 3 then 1 else 0, fun u v e ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
    all_goals simp [f, g, Q₀, IsIncorrectArc, IsNeutralArc, IsCorrectArc]
  · let f : TauCeti.Assignment Q₀ ℤ := fun u v e ↦
      if (⟨u, v, e⟩ : Arc Q₀) ∈ incorrectArcs Q₀ {0, 1} ∅ then 1 else 0
    let g : TauCeti.Assignment Q₀ ℤ := fun u v e ↦
      if (⟨u, v, e⟩ : Arc Q₀) ∈ correctArcs Q₀ {0, 1} ∅ ∪ neutralArcs Q₀ {0, 1} ∅ then 1 else 0
    have hfg : ∀ ⦃u v : Fin 4⦄ (e : Q₀ u v), f e ≤ g e := fun u v e ↦ by
      fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
      all_goals simp [f, g, Q₀, IsIncorrectArc, IsNeutralArc, IsCorrectArc]
    refine (exists_feasible_potential_iff_forall_isCircuitWalk hloop hfg).mp
      ⟨fun i : Fin 4 ↦ if i = 0 then 0 else if i = 3 then 2 else 1, fun u v e ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
    all_goals simp [f, g, Q₀, IsIncorrectArc, IsNeutralArc, IsCorrectArc]
  · exact fun h ↦ (h.isStableSet_both.1 (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))
      (by decide : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))).false ⟨by decide⟩
/-- Alternating 2-connected bipartite planar 4-cycle with arcs $0 \to 1, 2 \to 1, 2 \to 3, 0 \to 3$.
-/
def soSiAlternatingFourCycleHom (u v : Fin 4) : Type :=
  PLift ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 0 ∧ v = 3))
instance instFintypeSoSiAlternatingFourCycleHom (u v : Fin 4) :
    Fintype (soSiAlternatingFourCycleHom u v) := inferInstanceAs (Fintype (PLift _))
instance instDecidableEqSoSiAlternatingFourCycleHom (u v : Fin 4) :
    DecidableEq (soSiAlternatingFourCycleHom u v) := inferInstanceAs (DecidableEq (PLift _))
/-- On `soSiAlternatingFourCycleHom`, $Y_{\mathrm{o}} = \{1, 3\}$ and $Y_{\mathrm{i}} = \{0, 2\}$
are disjoint stable sets forming a valid source-sink pair, yet the unamended `correctArcs ∪
neutralArcs` circuit inequality fails on the 4-cycle circuit. -/
theorem soSiAlternatingFourCycle_isSoSiPair_and_not_correct_bound :
    IsLoopless soSiAlternatingFourCycleHom ∧ IsWeaklyConnected soSiAlternatingFourCycleHom ∧
    2 ≤ Fintype.card (Fin 4) ∧ Disjoint ({1, 3} : Finset (Fin 4)) {0, 2} ∧
    IsStableSet soSiAlternatingFourCycleHom {1, 3} ∧
    IsStableSet soSiAlternatingFourCycleHom {0, 2} ∧
    IsSoSiPair soSiAlternatingFourCycleHom {1, 3} {0, 2} ∧
    ∃ (γ : TauCeti.ArrowWalk (TauCeti.ResidualHom soSiAlternatingFourCycleHom) 0 0),
      IsCircuitWalk soSiAlternatingFourCycleHom γ ∧
      ¬ (backwardArcCount soSiAlternatingFourCycleHom
           (incorrectArcs soSiAlternatingFourCycleHom {1, 3} {0, 2}) γ ≤
         forwardArcCount soSiAlternatingFourCycleHom
           (correctArcs soSiAlternatingFourCycleHom {1, 3} {0, 2} ∪
             neutralArcs soSiAlternatingFourCycleHom {1, 3} {0, 2}) γ) := by
  let Q₁ := soSiAlternatingFourCycleHom
  have hloop : IsLoopless Q₁ := fun v ↦ ⟨fun e ↦ by fin_cases v <;> exact absurd e.down (by decide)⟩
  have h01 : (underlyingSimpleGraph Q₁).Adj 0 1 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have h21 : (underlyingSimpleGraph Q₁).Adj 1 2 := ⟨by decide, .inr ⟨⟨by decide⟩⟩⟩
  have h03 : (underlyingSimpleGraph Q₁).Adj 0 3 := ⟨by decide, .inl ⟨⟨by decide⟩⟩⟩
  have hr0 : ∀ v : Fin 4, (underlyingSimpleGraph Q₁).Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [.refl 0, h01.reachable, h01.reachable.trans h21.reachable, h03.reachable]
  have hdisj : Disjoint ({1, 3} : Finset (Fin 4)) {0, 2} := by decide
  have hsosi : IsSoSiPair Q₁ {1, 3} {0, 2} := by
    rw [isSoSiPair_iff_exists_smallDropping Q₁ hdisj]
    refine ⟨fun i : Fin 4 ↦ if i = 1 ∨ i = 3 then 1 else 0,
      fun u v e ↦ ?_, fun u v e _ ↦ ?_, fun u v e hcor ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
      all_goals decide
    · fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
      all_goals decide
    · fin_cases u <;> fin_cases v <;> try (exact False.elim ((by decide : ¬ _) e.down))
      all_goals simp [IsCorrectArc] at hcor
  obtain ⟨hstab_o, hstab_i⟩ := hsosi.isStableSet_both
  refine ⟨hloop, ⟨fun u v ↦ (hr0 u).symm.trans (hr0 v)⟩, by decide, hdisj, hstab_o, hstab_i,
    hsosi, ?_⟩
  let e01 : Q₁ 0 1 := ⟨by decide⟩; let e21 : Q₁ 2 1 := ⟨by decide⟩
  let e23 : Q₁ 2 3 := ⟨by decide⟩; let e03 : Q₁ 0 3 := ⟨by decide⟩
  let γ : TauCeti.ArrowWalk (TauCeti.ResidualHom Q₁) 0 0 :=
    ((((TauCeti.ArrowWalk.nil 0).cons (.inl e01)).cons (.inr e21)).cons (.inl e23)).cons (.inr e03)
  refine ⟨γ, ⟨(TauCeti.ArrowWalk.isCycle_def _).mpr ⟨by decide, ?_⟩, ?_⟩, ?_⟩
  · simp only [γ, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append]; decide
  · simp only [γ, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.map_append,
      List.map_nil, List.map_singleton, underlyingArc_inl, underlyingArc_inr]; decide
  · simp only [γ, backwardArcCount, forwardArcCount, backwardWalkSum, forwardWalkSum,
      TauCeti.walkCost_cons, TauCeti.walkCost_nil]; decide
end Counterexamples
end Characterizations
end Papers.arxiv_2307_03285
