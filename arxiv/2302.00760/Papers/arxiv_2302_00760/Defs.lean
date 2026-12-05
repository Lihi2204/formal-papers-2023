module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Angel, Jacob Richey, Yinon Spinka,
   Amir Yehudayoff, "Random walks on regular trees can not be slowed down", arXiv:2302.00760,
   https://arxiv.org/abs/2302.00760, DOI: https://doi.org/10.1214/24-ejp1109. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_00760/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.TreeHeatKernel.Boundary
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Core Combinatorial and Distributional Definitions on Regular Trees

This module establishes the foundational combinatorial and distributional definitions for
formalizing Angel–Richey–Spinka–Yehudayoff (`arXiv:2302.00760`):

* Tree neighborhoods $N(v)$, $N'(v)$, $N(J)$, $N'(J)$, multiplicity level sets $K_i(J)$,
  $K'_i(J)$, isolated/connected subsets $\mathsf{iso}(J)$, $\mathsf{con}(J)$, and induced component
  counts $\kappa_1(J)$, $\kappa_2(J)$.
* Integer-indexed balls $B_n$, parity partition $V_0, V_1$, half-balls $B'_n$,
  children-preserving breadth-first orderings, quasi-balls, and half-quasi-balls.
* Extremal subset-mass functions $p^*(s)$, majorization, greedily arranged distributions, and
  half-greedily arranged distributions.

## Main declarations

* `Papers.arxiv_2302_00760.closedNhd`, `Papers.arxiv_2302_00760.openNhd`,
  `Papers.arxiv_2302_00760.kSet`, `Papers.arxiv_2302_00760.kPrimeSet`,
  `Papers.arxiv_2302_00760.isoPoints`, `Papers.arxiv_2302_00760.connPoints`,
  `Papers.arxiv_2302_00760.compCount1`, `Papers.arxiv_2302_00760.compCount2`.
* `Papers.arxiv_2302_00760.IsChildrenPreservingOrder`,
  `Papers.arxiv_2302_00760.exists_childrenPreservingOrder`,
  `Papers.arxiv_2302_00760.quasiBall`, `Papers.arxiv_2302_00760.IsHalfQuasiBall`.
* `Papers.arxiv_2302_00760.topMass`, `Papers.arxiv_2302_00760.Majorizes`,
  `Papers.arxiv_2302_00760.IsGreedilyArranged`,
  `Papers.arxiv_2302_00760.IsHalfGreedilyArranged`.

## Source correspondence

* `permuted-RW-20.tex` Sections 1–4.

## Formalization Notes

None.
-/

public section

open scoped ENNReal BigOperators
open Filter Finset SimpleGraph

namespace Papers.arxiv_2302_00760

/-! ### 1. Tree Neighborhoods, Multiplicity Sets, and Induced Component Counts -/

section TreeGeometry

variable {V : Type*} (T : SimpleGraph V)

/-- Closed neighborhood $N(v) = \{u \in V : \mathrm{dist}(u, v) \le 1\} = \{v\} \cup N'(v)$. -/
noncomputable def closedNhd [DecidableEq V] [T.LocallyFinite] (v : V) : Finset V :=
  insert v (T.neighborFinset v)

theorem closedNhd_def [DecidableEq V] [T.LocallyFinite] (v : V) :
    closedNhd T v = insert v (T.neighborFinset v) := by
  rw [closedNhd]

@[simp]
theorem mem_closedNhd_iff [DecidableEq V] [T.LocallyFinite] {u v : V} :
    u ∈ closedNhd T v ↔ u = v ∨ T.Adj v u := by
  simp [closedNhd]

theorem self_mem_closedNhd [DecidableEq V] [T.LocallyFinite] (v : V) : v ∈ closedNhd T v :=
  Finset.mem_insert_self v _

theorem mem_closedNhd_symm [DecidableEq V] [T.LocallyFinite] {u v : V} :
    u ∈ closedNhd T v ↔ v ∈ closedNhd T u := by
  simp [eq_comm, adj_comm]

theorem card_closedNhd [DecidableEq V] [T.LocallyFinite] (v : V) :
    (closedNhd T v).card = T.degree v + 1 := by
  rw [closedNhd, Finset.card_insert_of_notMem (by simp), T.card_neighborFinset_eq_degree]

theorem card_closedNhd_of_regular [DecidableEq V] [T.LocallyFinite] {d : ℕ}
    (hReg : T.IsRegularOfDegree d) (v : V) :
    (closedNhd T v).card = d + 1 := by
  rw [card_closedNhd, hReg v]

/-- Open neighborhood $N'(v) = \{u \in V : T.\mathrm{Adj}\, v\, u\}$. -/
noncomputable def openNhd [T.LocallyFinite] (v : V) : Finset V :=
  T.neighborFinset v

theorem openNhd_def [T.LocallyFinite] (v : V) : openNhd T v = T.neighborFinset v := by
  rw [openNhd]

@[simp]
theorem mem_openNhd_iff [T.LocallyFinite] {u v : V} : u ∈ openNhd T v ↔ T.Adj v u := by
  simp [openNhd]

theorem card_openNhd [T.LocallyFinite] (v : V) : (openNhd T v).card = T.degree v := by
  rw [openNhd, T.card_neighborFinset_eq_degree]

theorem card_openNhd_of_regular [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (v : V) :
    (openNhd T v).card = d := by
  rw [card_openNhd, hReg v]

/-- Closed neighborhood of a finite vertex set $N(J) = \bigcup_{v \in J} N(v)$. -/
noncomputable def closedNhdSet [DecidableEq V] [T.LocallyFinite] (J : Finset V) : Finset V :=
  J.biUnion (closedNhd T)

theorem closedNhdSet_def [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    closedNhdSet T J = J.biUnion (closedNhd T) := by
  rw [closedNhdSet]

@[simp]
theorem mem_closedNhdSet_iff [DecidableEq V] [T.LocallyFinite] {J : Finset V} {v : V} :
    v ∈ closedNhdSet T J ↔ ∃ u ∈ J, v ∈ closedNhd T u := by
  simp [closedNhdSet]

theorem subset_closedNhdSet [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    J ⊆ closedNhdSet T J := fun v hv ↦
  (mem_closedNhdSet_iff T).mpr ⟨v, hv, self_mem_closedNhd T v⟩

/-- Open neighborhood of a finite vertex set $N'(J) = \bigcup_{v \in J} N'(v)$. -/
noncomputable def openNhdSet [DecidableEq V] [T.LocallyFinite] (J : Finset V) : Finset V :=
  J.biUnion (openNhd T)

theorem openNhdSet_def [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    openNhdSet T J = J.biUnion (openNhd T) := by
  rw [openNhdSet]

@[simp]
theorem mem_openNhdSet_iff [DecidableEq V] [T.LocallyFinite] {J : Finset V} {v : V} :
    v ∈ openNhdSet T J ↔ ∃ u ∈ J, T.Adj u v := by
  simp [openNhdSet]

/-- Multiplicity level set $K_i(J) = \{v \in V : |N(v) \cap J| \ge i\}$ (for $i \ge 1$). -/
noncomputable def kSet [DecidableEq V] [T.LocallyFinite] (i : ℕ) (J : Finset V) : Finset V :=
  (closedNhdSet T J).filter (fun v ↦ i ≤ (closedNhd T v ∩ J).card)

theorem kSet_def [DecidableEq V] [T.LocallyFinite] (i : ℕ) (J : Finset V) :
    kSet T i J = (closedNhdSet T J).filter (fun v ↦ i ≤ (closedNhd T v ∩ J).card) := by
  rw [kSet]

theorem mem_kSet_iff [DecidableEq V] [T.LocallyFinite] {i : ℕ} (hi : 1 ≤ i) {J : Finset V}
    {v : V} :
    v ∈ kSet T i J ↔ i ≤ (closedNhd T v ∩ J).card := by
  rw [kSet, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hi h))
  rw [Finset.mem_inter] at hu
  exact (mem_closedNhdSet_iff T).mpr ⟨u, hu.2, (mem_closedNhd_symm T).mp hu.1⟩

@[simp]
theorem kSet_one [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    kSet T 1 J = closedNhdSet T J := by
  ext v
  rw [mem_kSet_iff T le_rfl]
  simp only [Finset.one_le_card, Finset.Nonempty, Finset.mem_inter, mem_closedNhdSet_iff]
  exact ⟨fun ⟨u, hu, huJ⟩ ↦ ⟨u, huJ, (mem_closedNhd_symm T).mp hu⟩,
    fun ⟨u, huJ, hv⟩ ↦ ⟨u, (mem_closedNhd_symm T).mpr hv, huJ⟩⟩

theorem kSet_antitone [DecidableEq V] [T.LocallyFinite] {i j : ℕ} (hij : i ≤ j)
    (J : Finset V) : kSet T j J ⊆ kSet T i J := by
  intro v hv
  simp only [kSet, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hij.trans hv.2⟩

/-- Open-neighborhood multiplicity level set $K'_i(J) = \{v \in V : |N'(v) \cap J| \ge i\}$
(for $i \ge 1$). -/
noncomputable def kPrimeSet [DecidableEq V] [T.LocallyFinite] (i : ℕ) (J : Finset V) : Finset V :=
  (openNhdSet T J).filter (fun v ↦ i ≤ (openNhd T v ∩ J).card)

theorem kPrimeSet_def [DecidableEq V] [T.LocallyFinite] (i : ℕ) (J : Finset V) :
    kPrimeSet T i J = (openNhdSet T J).filter (fun v ↦ i ≤ (openNhd T v ∩ J).card) := by
  rw [kPrimeSet]

theorem mem_kPrimeSet_iff [DecidableEq V] [T.LocallyFinite] {i : ℕ} (hi : 1 ≤ i)
    {J : Finset V} {v : V} :
    v ∈ kPrimeSet T i J ↔ i ≤ (openNhd T v ∩ J).card := by
  rw [kPrimeSet, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hi h))
  rw [Finset.mem_inter, mem_openNhd_iff] at hu
  exact (mem_openNhdSet_iff T).mpr ⟨u, hu.2, hu.1.symm⟩

@[simp]
theorem kPrimeSet_one [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    kPrimeSet T 1 J = openNhdSet T J := by
  ext v
  rw [mem_kPrimeSet_iff T le_rfl]
  simp only [Finset.one_le_card, Finset.Nonempty, Finset.mem_inter, mem_openNhd_iff,
    mem_openNhdSet_iff]
  exact ⟨fun ⟨u, hu, huJ⟩ ↦ ⟨u, huJ, hu.symm⟩, fun ⟨u, huJ, hv⟩ ↦ ⟨u, hv.symm, huJ⟩⟩

theorem kPrimeSet_antitone [DecidableEq V] [T.LocallyFinite] {i j : ℕ} (hij : i ≤ j)
    (J : Finset V) : kPrimeSet T j J ⊆ kPrimeSet T i J := by
  intro v hv
  simp only [kPrimeSet, Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hij.trans hv.2⟩

/-- Isolated points in $J$: $\mathsf{iso}(J) = \{v \in J : N(v) \cap J = \{v\}\}$. -/
noncomputable def isoPoints [DecidableEq V] [T.LocallyFinite] (J : Finset V) : Finset V :=
  J.filter (fun v ↦ closedNhd T v ∩ J = {v})

theorem isoPoints_def [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    isoPoints T J = J.filter (fun v ↦ closedNhd T v ∩ J = {v}) := by
  rw [isoPoints]

@[simp]
theorem mem_isoPoints_iff [DecidableEq V] [T.LocallyFinite] {J : Finset V} {v : V} :
    v ∈ isoPoints T J ↔ v ∈ J ∧ closedNhd T v ∩ J = {v} := by
  simp [isoPoints]

/-- Connected points in $J$: $\mathsf{con}(J) = J \setminus \mathsf{iso}(J)$. -/
noncomputable def connPoints [DecidableEq V] [T.LocallyFinite] (J : Finset V) : Finset V :=
  J \ isoPoints T J

theorem connPoints_def [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    connPoints T J = J \ isoPoints T J := by
  rw [connPoints]

@[simp]
theorem mem_connPoints_iff [DecidableEq V] [T.LocallyFinite] {J : Finset V} {v : V} :
    v ∈ connPoints T J ↔ v ∈ J ∧ closedNhd T v ∩ J ≠ {v} := by
  simp only [connPoints, Finset.mem_sdiff, mem_isoPoints_iff]
  tauto

theorem card_isoPoints_add_connPoints [DecidableEq V] [T.LocallyFinite] (J : Finset V) :
    (isoPoints T J).card + (connPoints T J).card = J.card := by
  have hsub : isoPoints T J ⊆ J := fun v hv ↦ (mem_isoPoints_iff T).mp hv |>.1
  rw [connPoints, add_comm]
  exact Finset.card_sdiff_add_card_eq_card hsub

/-- Auxiliary graph adding edges between pairs of vertices at graph distance at most $2$ in `T`. -/
def distLeTwoGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ T.dist u v ≤ 2
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by rw [T.dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem distLeTwoGraph_adj {u v : V} :
    (distLeTwoGraph T).Adj u v ↔ u ≠ v ∧ T.dist u v ≤ 2 := by
  rw [distLeTwoGraph]

/-- Number of connected components $\kappa_1(J)$ of the subgraph of `T` induced by `J`. -/
noncomputable def compCount1 (J : Finset V) : ℕ :=
  Nat.card (T.induce (J : Set V)).ConnectedComponent

theorem compCount1_def (J : Finset V) :
    compCount1 T J = Nat.card (T.induce (J : Set V)).ConnectedComponent := by
  rw [compCount1]

/-- Number of connected components $\kappa_2(J)$ of the subgraph of `distLeTwoGraph T`
induced by `J`. -/
noncomputable def compCount2 (J : Finset V) : ℕ :=
  Nat.card ((distLeTwoGraph T).induce (J : Set V)).ConnectedComponent

theorem compCount2_def (J : Finset V) :
    compCount2 T J =
      Nat.card ((distLeTwoGraph T).induce (J : Set V)).ConnectedComponent := by
  rw [compCount2]

end TreeGeometry

/-! ### 2. Balls, Half-Balls, Children-Preserving Orderings, and Quasi-Balls -/

section OrderingsAndQuasiBalls

variable {V : Type*} (T : SimpleGraph V)

/-- Integer-indexed closed root ball $B_n$, with $B_n = \emptyset$ for $n < 0$. -/
noncomputable def treeBallInt [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℤ) : Finset V :=
  if 0 ≤ n then hTree.ballFinset v₀ n.toNat else ∅

theorem treeBallInt_def [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℤ) :
    treeBallInt T hTree v₀ n = if 0 ≤ n then hTree.ballFinset v₀ n.toNat else ∅ := by
  rw [treeBallInt]

@[simp]
theorem treeBallInt_of_neg [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) {n : ℤ} (hn : n < 0) :
    treeBallInt T hTree v₀ n = ∅ := by
  rw [treeBallInt, ite_eq_right_iff]
  intro hle
  omega

@[simp]
theorem treeBallInt_ofNat [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℕ) :
    treeBallInt T hTree v₀ (n : ℤ) = hTree.ballFinset v₀ n := by
  simp [treeBallInt]

/-- Parity class $V_0 = \{v \in V : |v| \equiv 0 \pmod 2\}$ or $V_1 = V \setminus V_0$. -/
def parityClass (v₀ : V) (p : Fin 2) : Set V :=
  {v : V | T.dist v₀ v % 2 = p.1}

theorem parityClass_def (v₀ : V) (p : Fin 2) :
    parityClass T v₀ p = {v : V | T.dist v₀ v % 2 = p.1} := by
  rw [parityClass]

@[simp]
theorem mem_parityClass_iff {v₀ v : V} {p : Fin 2} :
    v ∈ parityClass T v₀ p ↔ T.dist v₀ v % 2 = p.1 := by
  simp [parityClass]

/-- Half-ball $B'_n = \{v \in B_n : |v| \equiv n \pmod 2\}$
($B'_n = \emptyset$ for $n < 0$). -/
noncomputable def halfBall [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℤ) : Finset V :=
  (treeBallInt T hTree v₀ n).filter (fun v ↦ (T.dist v₀ v : ℤ) % 2 = n % 2)

theorem halfBall_def [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℤ) :
    halfBall T hTree v₀ n =
      (treeBallInt T hTree v₀ n).filter (fun v ↦ (T.dist v₀ v : ℤ) % 2 = n % 2) := by
  rw [halfBall]

@[simp]
theorem halfBall_of_neg [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) {n : ℤ} (hn : n < 0) :
    halfBall T hTree v₀ n = ∅ := by
  simp [halfBall, hn]

theorem mem_halfBall_nat_iff [T.LocallyFinite] (hTree : T.IsTree) (v₀ : V) (n : ℕ) (v : V) :
    v ∈ halfBall T hTree v₀ (n : ℤ) ↔ T.dist v₀ v ≤ n ∧ T.dist v₀ v % 2 = n % 2 := by
  simp only [halfBall, treeBallInt_ofNat, Finset.mem_filter, hTree.mem_ballFinset_iff,
    vertexLength_def]
  omega

/-- Breadth-first children-preserving enumeration `vseq : ℕ ≃ V` of a rooted tree `(T, v₀)`:
depth is nondecreasing along `vseq`, and for same-depth vertices `u, w` with `u` preceding `w`,
every child of `u` precedes every child of `w`. -/
def IsChildrenPreservingOrder (hTree : T.IsTree) (v₀ : V) (vseq : ℕ ≃ V) : Prop :=
  (∀ {i j : ℕ}, i ≤ j → T.dist v₀ (vseq i) ≤ T.dist v₀ (vseq j)) ∧
    ∀ {u w cu cw : V}, T.dist v₀ u = T.dist v₀ w → vseq.symm u < vseq.symm w →
      hTree.IsChild v₀ u cu → hTree.IsChild v₀ w cw → vseq.symm cu < vseq.symm cw

theorem isChildrenPreservingOrder_def (hTree : T.IsTree) (v₀ : V) (vseq : ℕ ≃ V) :
    IsChildrenPreservingOrder T hTree v₀ vseq ↔
      (∀ {i j : ℕ}, i ≤ j → T.dist v₀ (vseq i) ≤ T.dist v₀ (vseq j)) ∧
      ∀ {u w cu cw : V}, T.dist v₀ u = T.dist v₀ w → vseq.symm u < vseq.symm w →
        hTree.IsChild v₀ u cu → hTree.IsChild v₀ w cw → vseq.symm cu < vseq.symm cw := by
  rw [IsChildrenPreservingOrder]

theorem isChildrenPreservingOrder_zero {hTree : T.IsTree} {v₀ : V} {vseq : ℕ ≃ V}
    (hv : IsChildrenPreservingOrder T hTree v₀ vseq) : vseq 0 = v₀ := by
  have hle := hv.1 (Nat.zero_le (vseq.symm v₀))
  rw [Equiv.apply_symm_apply, dist_self] at hle
  exact (hTree.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)).symm

section BFSConstruction

variable [T.LocallyFinite]

private noncomputable def bfsLevelList (hTree : T.IsTree) (v₀ : V) : ℕ → List V
  | 0 => [v₀]
  | n + 1 => (bfsLevelList hTree v₀ n).flatMap (fun u ↦ (hTree.childrenFinset v₀ u).toList)

private lemma bfsLevelList_nodup_and_mem (hTree : T.IsTree) (v₀ : V) (n : ℕ) :
    (bfsLevelList T hTree v₀ n).Nodup ∧
      ∀ v, v ∈ bfsLevelList T hTree v₀ n ↔ T.dist v₀ v = n := by
  classical
  induction n with
  | zero =>
    simp [bfsLevelList, hTree.connected.dist_eq_zero_iff, eq_comm]
  | succ n ih =>
    constructor
    · refine List.nodup_flatMap.mpr ⟨fun u _ ↦ Finset.nodup_toList _, ?_⟩
      refine ih.1.pairwise_of_forall_ne ?_
      intro u₁ _ u₂ _ hne v hv₁ hv₂
      rw [Finset.mem_toList, hTree.mem_childrenFinset_iff] at hv₁ hv₂
      exact hne (hv₁.unique_parent hv₂)
    · intro v
      simp only [bfsLevelList, List.mem_flatMap, Finset.mem_toList, hTree.mem_childrenFinset_iff]
      constructor
      · rintro ⟨u, hu, hchild⟩
        rw [(hTree.isChild_iff_adj_and_dist_eq.mp hchild).2, (ih.2 u).mp hu]
      · intro hv
        have hne : v ≠ v₀ := fun h ↦ by rw [h, dist_self] at hv; omega
        refine ⟨hTree.treeParent v₀ v, (ih.2 _).mpr ?_, hTree.isChild_treeParent hne⟩
        have hpar := hTree.vertexLength_treeParent_add_one hne
        rw [vertexLength_def, vertexLength_def] at hpar; omega

private lemma bfsLevelList_nonempty_of_regular {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) (n : ℕ) :
    bfsLevelList T hTree v₀ n ≠ [] := by
  intro hnil
  have hmem : ∀ v ∈ hTree.levelFinset v₀ n, v ∈ bfsLevelList T hTree v₀ n := fun v hv ↦
    ((bfsLevelList_nodup_and_mem T hTree v₀ n).2 v).mpr (hTree.mem_levelFinset_iff.mp hv)
  have hempty : hTree.levelFinset v₀ n = ∅ := by
    ext v; simp only [Finset.notMem_empty, iff_false]; intro hv
    have := hmem v hv; rw [hnil] at this; simp at this
  have hcard : (hTree.levelFinset v₀ n).card = 0 := by rw [hempty, Finset.card_empty]
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  rw [SimpleGraph.card_treeSphere T hTree hReg v₀ n] at hcard
  by_cases hn0 : n = 0
  · simp only [hn0, ite_true] at hcard; omega
  · simp only [hn0, ite_false] at hcard
    have hq0 : q ≠ 0 := by omega
    have hpos : 0 < (q + 1) * q ^ (n - 1) := by positivity
    omega

private noncomputable def bfsOffset (hTree : T.IsTree) (v₀ : V) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bfsOffset hTree v₀ n + (bfsLevelList T hTree v₀ n).length

private lemma bfsOffset_strictMono {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    StrictMono (bfsOffset T hTree v₀) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hpos : 0 < (bfsLevelList T hTree v₀ n).length :=
    List.length_pos_of_ne_nil (bfsLevelList_nonempty_of_regular T hd hTree hReg v₀ n)
  rw [bfsOffset]
  omega

private lemma exists_bfsLevel_index {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) (i : ℕ) :
    ∃ n : ℕ, bfsOffset T hTree v₀ n ≤ i ∧ i < bfsOffset T hTree v₀ (n + 1) := by
  classical
  have hlt : ∃ n, i < bfsOffset T hTree v₀ (n + 1) := by
    refine ⟨i, ?_⟩
    have hmono := (bfsOffset_strictMono T hd hTree hReg v₀).id_le
    have hlt' : bfsOffset T hTree v₀ i < bfsOffset T hTree v₀ (i + 1) :=
      bfsOffset_strictMono T hd hTree hReg v₀ (Nat.lt_succ_self i)
    exact lt_of_le_of_lt (hmono i) hlt'
  let n := Nat.find hlt
  refine ⟨n, ?_, Nat.find_spec hlt⟩
  cases hn : n with
  | zero => simp [bfsOffset]
  | succ m =>
    have hm : m < Nat.find hlt := by
      change m < n
      rw [hn]
      exact Nat.lt_succ_self m
    exact le_of_not_gt (Nat.find_min hlt hm)

private noncomputable def bfsEnumFun {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) (i : ℕ) : V :=
  let h := exists_bfsLevel_index T hd hTree hReg v₀ i
  let n := Classical.choose h
  let hn : bfsOffset T hTree v₀ n ≤ i ∧ i < bfsOffset T hTree v₀ (n + 1) := Classical.choose_spec h
  (bfsLevelList T hTree v₀ n)[i - bfsOffset T hTree v₀ n]'(by
    have hlen := hn.2; rw [bfsOffset] at hlen; omega)

private lemma bfsOffset_unique {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) {i n m : ℕ}
    (hn1 : bfsOffset T hTree v₀ n ≤ i) (hn2 : i < bfsOffset T hTree v₀ (n + 1))
    (hm1 : bfsOffset T hTree v₀ m ≤ i) (hm2 : i < bfsOffset T hTree v₀ (m + 1)) : n = m := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : bfsOffset T hTree v₀ (n + 1) ≤ bfsOffset T hTree v₀ m :=
      (bfsOffset_strictMono T hd hTree hReg v₀).monotone h
    omega
  · have hle : bfsOffset T hTree v₀ (m + 1) ≤ bfsOffset T hTree v₀ n :=
      (bfsOffset_strictMono T hd hTree hReg v₀).monotone h
    omega

private lemma bfsEnumFun_eq_getElem {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) {i n : ℕ}
    (hn1 : bfsOffset T hTree v₀ n ≤ i) (hn2 : i < bfsOffset T hTree v₀ (n + 1)) :
    bfsEnumFun T hd hTree hReg v₀ i =
      (bfsLevelList T hTree v₀ n)[i - bfsOffset T hTree v₀ n]'(by
        rw [bfsOffset] at hn2; omega) := by
  dsimp only [bfsEnumFun]
  set n' := Classical.choose (exists_bfsLevel_index T hd hTree hReg v₀ i)
  have hn' := Classical.choose_spec (exists_bfsLevel_index T hd hTree hReg v₀ i)
  obtain rfl : n' = n := bfsOffset_unique T hd hTree hReg v₀ hn'.1 hn'.2 hn1 hn2
  rfl

private lemma bfsEnumFun_bijective {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    Function.Bijective (bfsEnumFun T hd hTree hReg v₀) := by
  constructor
  · intro i j hij
    obtain ⟨ni, hni1, hni2⟩ := exists_bfsLevel_index T hd hTree hReg v₀ i
    obtain ⟨nj, hnj1, hnj2⟩ := exists_bfsLevel_index T hd hTree hReg v₀ j
    have hleni : i - bfsOffset T hTree v₀ ni < (bfsLevelList T hTree v₀ ni).length := by
      rw [bfsOffset] at hni2; omega
    have hlenj : j - bfsOffset T hTree v₀ nj < (bfsLevelList T hTree v₀ nj).length := by
      rw [bfsOffset] at hnj2; omega
    rw [bfsEnumFun_eq_getElem T hd hTree hReg v₀ hni1 hni2,
      bfsEnumFun_eq_getElem T hd hTree hReg v₀ hnj1 hnj2] at hij
    have hdi : T.dist v₀
        ((bfsLevelList T hTree v₀ ni)[i - bfsOffset T hTree v₀ ni]'hleni) = ni :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ ni).2 _).mp (List.getElem_mem hleni)
    have hdj : T.dist v₀
        ((bfsLevelList T hTree v₀ nj)[j - bfsOffset T hTree v₀ nj]'hlenj) = nj :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ nj).2 _).mp (List.getElem_mem hlenj)
    obtain rfl : ni = nj := hdi.symm.trans (hij ▸ hdj)
    have hsub := (List.Nodup.getElem_inj_iff (bfsLevelList_nodup_and_mem T hTree v₀ ni).1).mp hij
    omega
  · intro v
    let n := T.dist v₀ v
    have hv : v ∈ bfsLevelList T hTree v₀ n :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ n).2 v).mpr rfl
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hv
    refine ⟨bfsOffset T hTree v₀ n + k, ?_⟩
    have h1 : bfsOffset T hTree v₀ n ≤ bfsOffset T hTree v₀ n + k := Nat.le_add_right _ _
    have h2 : bfsOffset T hTree v₀ n + k < bfsOffset T hTree v₀ (n + 1) := by
      rw [bfsOffset]; omega
    rw [bfsEnumFun_eq_getElem T hd hTree hReg v₀ h1 h2]
    simpa [Nat.add_sub_cancel_left] using hget

private lemma idxOf_lt_idxOf_flatMap {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {L : List α} {f : α → List β} (hL : L.Nodup) (hf : ∀ a ∈ L, (f a).Nodup)
    (hdisj : L.Pairwise fun a₁ a₂ ↦ ∀ b, b ∈ f a₁ → b ∈ f a₂ → False)
    {u w : α} (hu : u ∈ L) (hw : w ∈ L) (huw : L.idxOf u < L.idxOf w)
    {cu cw : β} (hcu : cu ∈ f u) (hcw : cw ∈ f w) :
    (L.flatMap f).idxOf cu < (L.flatMap f).idxOf cw := by
  induction L with
  | nil => simp at hu
  | cons a L ih =>
    simp only [List.nodup_cons, List.pairwise_cons] at hL hdisj
    rw [List.mem_cons] at hu hw
    rw [List.flatMap_cons]
    rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
    · exact absurd huw (lt_irrefl _)
    · have hcw_nfa : cw ∉ f u := fun hc ↦ hdisj.1 w hw' cw hc hcw
      have hidx_cu : (f u ++ L.flatMap f).idxOf cu < (f u).length := by
        rw [List.idxOf_append_of_mem hcu]
        exact List.idxOf_lt_length_of_mem hcu
      have hidx_cw : (f u).length ≤ (f u ++ L.flatMap f).idxOf cw := by
        rw [List.idxOf_append_of_notMem hcw_nfa]
        exact Nat.le_add_right _ _
      omega
    · rw [List.idxOf_cons_self] at huw
      omega
    · have hne_u : a ≠ u := fun h ↦ hL.1 (h ▸ hu')
      have hne_w : a ≠ w := fun h ↦ hL.1 (h ▸ hw')
      rw [List.idxOf_cons_ne _ hne_u, List.idxOf_cons_ne _ hne_w] at huw
      have hcu_nfa : cu ∉ f a := fun hc ↦ hdisj.1 u hu' cu hc hcu
      have hcw_nfa : cw ∉ f a := fun hc ↦ hdisj.1 w hw' cw hc hcw
      rw [List.idxOf_append_of_notMem hcu_nfa, List.idxOf_append_of_notMem hcw_nfa]
      have hsub := ih hL.2 (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) hdisj.2 hu' hw'
        (by omega)
      omega

/-- Every locally finite $d$-regular tree ($d \ge 2$) admits a breadth-first
children-preserving enumeration. -/
theorem exists_childrenPreservingOrder {d : ℕ} (hd : 2 ≤ d) (hTree : T.IsTree)
    (hReg : T.IsRegularOfDegree d) (v₀ : V) :
    ∃ vseq : ℕ ≃ V, IsChildrenPreservingOrder T hTree v₀ vseq := by
  classical
  let vseq := Equiv.ofBijective _ (bfsEnumFun_bijective T hd hTree hReg v₀)
  refine ⟨vseq, fun {i j} hij ↦ ?_, fun {u w cu cw} hduw huw hcu hcw ↦ ?_⟩
  · obtain ⟨ni, hni1, hni2⟩ := exists_bfsLevel_index T hd hTree hReg v₀ i
    obtain ⟨nj, hnj1, hnj2⟩ := exists_bfsLevel_index T hd hTree hReg v₀ j
    have hleni : i - bfsOffset T hTree v₀ ni < (bfsLevelList T hTree v₀ ni).length := by
      rw [bfsOffset] at hni2; omega
    have hlenj : j - bfsOffset T hTree v₀ nj < (bfsLevelList T hTree v₀ nj).length := by
      rw [bfsOffset] at hnj2; omega
    have hvi : vseq i = (bfsLevelList T hTree v₀ ni)[i - bfsOffset T hTree v₀ ni]'hleni :=
      bfsEnumFun_eq_getElem T hd hTree hReg v₀ hni1 hni2
    have hvj : vseq j = (bfsLevelList T hTree v₀ nj)[j - bfsOffset T hTree v₀ nj]'hlenj :=
      bfsEnumFun_eq_getElem T hd hTree hReg v₀ hnj1 hnj2
    have hdi : T.dist v₀ (vseq i) = ni :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ ni).2 _).mp (hvi ▸ List.getElem_mem hleni)
    have hdj : T.dist v₀ (vseq j) = nj :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ nj).2 _).mp (hvj ▸ List.getElem_mem hlenj)
    rw [hdi, hdj]
    by_contra hlt
    push Not at hlt
    have hle : bfsOffset T hTree v₀ (nj + 1) ≤ bfsOffset T hTree v₀ ni :=
      (bfsOffset_strictMono T hd hTree hReg v₀).monotone hlt
    omega
  · set n := T.dist v₀ u
    have hu_mem : u ∈ bfsLevelList T hTree v₀ n :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ n).2 u).mpr rfl
    have hw_mem : w ∈ bfsLevelList T hTree v₀ n :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ n).2 w).mpr hduw.symm
    have hcu_dist : T.dist v₀ cu = n + 1 := (hTree.isChild_iff_adj_and_dist_eq.mp hcu).2
    have hcw_dist : T.dist v₀ cw = n + 1 :=
      ((hTree.isChild_iff_adj_and_dist_eq.mp hcw).2).trans (congrArg (· + 1) hduw.symm)
    have hsymm_eq : ∀ {m : ℕ} {x : V}, x ∈ bfsLevelList T hTree v₀ m →
        vseq.symm x = bfsOffset T hTree v₀ m + (bfsLevelList T hTree v₀ m).idxOf x := by
      intro m x hx
      apply vseq.injective
      rw [Equiv.apply_symm_apply]
      change x = bfsEnumFun T hd hTree hReg v₀ _
      have hk : (bfsLevelList T hTree v₀ m).idxOf x < (bfsLevelList T hTree v₀ m).length :=
        List.idxOf_lt_length_of_mem hx
      have h1 : bfsOffset T hTree v₀ m ≤
          bfsOffset T hTree v₀ m + (bfsLevelList T hTree v₀ m).idxOf x := Nat.le_add_right _ _
      have h2 : bfsOffset T hTree v₀ m + (bfsLevelList T hTree v₀ m).idxOf x <
          bfsOffset T hTree v₀ (m + 1) := by rw [bfsOffset]; omega
      rw [bfsEnumFun_eq_getElem T hd hTree hReg v₀ h1 h2]
      simp
    have hcu_mem : cu ∈ bfsLevelList T hTree v₀ (n + 1) :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ (n + 1)).2 cu).mpr hcu_dist
    have hcw_mem : cw ∈ bfsLevelList T hTree v₀ (n + 1) :=
      ((bfsLevelList_nodup_and_mem T hTree v₀ (n + 1)).2 cw).mpr hcw_dist
    rw [hsymm_eq hu_mem, hsymm_eq hw_mem] at huw
    rw [hsymm_eq hcu_mem, hsymm_eq hcw_mem]
    have hidx_uw : (bfsLevelList T hTree v₀ n).idxOf u <
        (bfsLevelList T hTree v₀ n).idxOf w := by omega
    have hdisj : (bfsLevelList T hTree v₀ n).Pairwise fun a₁ a₂ ↦
        ∀ b, b ∈ (hTree.childrenFinset v₀ a₁).toList →
          b ∈ (hTree.childrenFinset v₀ a₂).toList → False :=
      (bfsLevelList_nodup_and_mem T hTree v₀ n).1.pairwise_of_forall_ne
        fun _ _ _ _ hne _ hb₁ hb₂ ↦ by
          rw [Finset.mem_toList, hTree.mem_childrenFinset_iff] at hb₁ hb₂
          exact hne (hb₁.unique_parent hb₂)
    have hidx_cucw := idxOf_lt_idxOf_flatMap
      (f := fun u ↦ (hTree.childrenFinset v₀ u).toList)
      (bfsLevelList_nodup_and_mem T hTree v₀ n).1
      (fun a _ ↦ Finset.nodup_toList _) hdisj hu_mem hw_mem hidx_uw
      ((Finset.mem_toList.trans hTree.mem_childrenFinset_iff).mpr hcu)
      ((Finset.mem_toList.trans hTree.mem_childrenFinset_iff).mpr hcw)
    have hlist_succ : bfsLevelList T hTree v₀ (n + 1) =
        (bfsLevelList T hTree v₀ n).flatMap (fun u ↦ (hTree.childrenFinset v₀ u).toList) := by
      rw [bfsLevelList]
    rw [← hlist_succ] at hidx_cucw
    change bfsOffset T hTree v₀ (n + 1) + (bfsLevelList T hTree v₀ (n + 1)).idxOf cu <
      bfsOffset T hTree v₀ (n + 1) + (bfsLevelList T hTree v₀ (n + 1)).idxOf cw
    omega

end BFSConstruction

/-- The quasi-ball of size `s` with respect to an enumeration `vseq : ℕ ≃ V`:
initial segment `{vseq 0, ..., vseq (s - 1)}`. -/
def quasiBall (vseq : ℕ ≃ V) (s : ℕ) : Finset V :=
  (Finset.range s).map vseq.toEmbedding

theorem quasiBall_def (vseq : ℕ ≃ V) (s : ℕ) :
    quasiBall vseq s = (Finset.range s).map vseq.toEmbedding := by
  rw [quasiBall]

@[simp]
theorem card_quasiBall (vseq : ℕ ≃ V) (s : ℕ) : (quasiBall vseq s).card = s := by
  simp [quasiBall]

@[simp]
theorem mem_quasiBall_iff {vseq : ℕ ≃ V} {s : ℕ} {v : V} :
    v ∈ quasiBall vseq s ↔ vseq.symm v < s := by
  simp only [quasiBall, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, rfl⟩; simpa using hi
  · intro h; exact ⟨vseq.symm v, h, Equiv.apply_symm_apply _ _⟩

@[simp]
theorem quasiBall_zero (vseq : ℕ ≃ V) : quasiBall vseq 0 = ∅ := by
  simp [quasiBall]

theorem quasiBall_mono (vseq : ℕ ≃ V) {s t : ℕ} (hst : s ≤ t) :
    quasiBall vseq s ⊆ quasiBall vseq t := fun _ hv ↦
  mem_quasiBall_iff.mpr ((mem_quasiBall_iff.mp hv).trans_le hst)

/-- Predicate asserting that `B : Finset V` is a quasi-ball for `vseq`. -/
def IsQuasiBall (vseq : ℕ ≃ V) (B : Finset V) : Prop :=
  B = quasiBall vseq B.card

theorem isQuasiBall_iff {vseq : ℕ ≃ V} {B : Finset V} :
    IsQuasiBall vseq B ↔ ∃ s : ℕ, B = quasiBall vseq s := by
  refine ⟨fun h ↦ ⟨B.card, h⟩, ?_⟩
  rintro ⟨s, rfl⟩
  simp [IsQuasiBall]

@[simp]
theorem isQuasiBall_quasiBall (vseq : ℕ ≃ V) (s : ℕ) :
    IsQuasiBall vseq (quasiBall vseq s) := by
  simp [IsQuasiBall]

/-- Predicate asserting that `B : Finset V` is a half-quasi-ball of parity `p` with respect
to `vseq`: the intersection of a quasi-ball with the parity class `V_p`. -/
def IsHalfQuasiBall (v₀ : V) (vseq : ℕ ≃ V) (p : Fin 2) (B : Finset V) : Prop :=
  ∃ m : ℕ, B = (quasiBall vseq m).filter (fun v ↦ T.dist v₀ v % 2 = p.1)

theorem isHalfQuasiBall_iff {v₀ : V} {vseq : ℕ ≃ V} {p : Fin 2} {B : Finset V} :
    IsHalfQuasiBall T v₀ vseq p B ↔
      ∃ m : ℕ, B = (quasiBall vseq m).filter (fun v ↦ T.dist v₀ v % 2 = p.1) := by
  rw [IsHalfQuasiBall]

@[simp]
theorem isHalfQuasiBall_empty (v₀ : V) (vseq : ℕ ≃ V) (p : Fin 2) :
    IsHalfQuasiBall T v₀ vseq p ∅ :=
  ⟨0, by simp⟩

end OrderingsAndQuasiBalls

/-! ### 3. Extremal Mass, Majorization, and Greedy Arrangement -/

section DistributionsAndMajorization

variable {V : Type*}

/-- Extremal subset mass $p^*(s) = \sup \{ p(J) : J \subset V, |J| = s \}$. -/
noncomputable def topMass (p : PMF V) (s : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal}

theorem topMass_def (p : PMF V) (s : ℕ) :
    topMass p s = sSup {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal} := by
  rw [topMass]

/-- Total mass of a finite subset in `[0, 1]` for a `PMF`. -/
theorem sum_toReal_le_one (p : PMF V) (J : Finset V) : ∑ v ∈ J, (p v).toReal ≤ 1 := by
  have htsum : ∑' v, p v = 1 := p.tsum_coe
  have hne : ∀ v, p v ≠ ∞ := p.apply_ne_top
  have hsum : ∑' v, (p v).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq hne, htsum, ENNReal.toReal_one]
  have hsumm : Summable (fun v ↦ (p v).toReal) := by
    refine ENNReal.summable_toReal ?_
    rw [htsum]; exact ENNReal.one_ne_top
  exact (hsumm.sum_le_tsum J (fun _ _ ↦ ENNReal.toReal_nonneg)).trans_eq hsum

theorem topMass_nonneg (p : PMF V) (s : ℕ) : 0 ≤ topMass p s := by
  by_cases hne : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal}.Nonempty
  · obtain ⟨_, J, hJc, rfl⟩ := hne
    have hle : ∑ v ∈ J, (p v).toReal ≤ topMass p s :=
      le_csSup ⟨1, by rintro _ ⟨J', _, rfl⟩; exact sum_toReal_le_one p J'⟩ ⟨J, hJc, rfl⟩
    exact (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).trans hle
  · have hem : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [topMass, hem, Real.sSup_empty]

theorem topMass_le_one (p : PMF V) (s : ℕ) : topMass p s ≤ 1 := by
  by_cases hne : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal}.Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨J, _, rfl⟩
    exact sum_toReal_le_one p J
  · have hem : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [topMass, hem, Real.sSup_empty]; norm_num

@[simp]
theorem topMass_zero (p : PMF V) : topMass p 0 = 0 := by
  have hs : {r : ℝ | ∃ J : Finset V, J.card = 0 ∧ r = ∑ v ∈ J, (p v).toReal} = {0} := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.card_eq_zero, Set.mem_singleton_iff]
    constructor
    · rintro ⟨J, rfl, rfl⟩; simp
    · rintro rfl; exact ⟨∅, rfl, by simp⟩
  rw [topMass, hs, csSup_singleton]

theorem sum_toReal_le_topMass (p : PMF V) (J : Finset V) :
    ∑ v ∈ J, (p v).toReal ≤ topMass p J.card := by
  refine le_csSup ⟨1, ?_⟩ ⟨J, rfl, rfl⟩
  rintro _ ⟨J', _, rfl⟩; exact sum_toReal_le_one p J'

theorem topMass_mono [Infinite V] (p : PMF V) : Monotone (topMass p) := by
  classical
  intro s t hst
  by_cases hne : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨J, hJ, rfl⟩
    have hex : ∃ K : Finset V, J ⊆ K ∧ K.card = t := by
      have hinf : (Set.univ \ (J : Set V)).Infinite :=
        Set.infinite_univ.sdiff J.finite_toSet
      obtain ⟨D, hD_sub, hD_card⟩ := hinf.exists_subset_card_eq (t - s)
      refine ⟨J ∪ D, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint J D := Finset.disjoint_right.mpr fun x hxD hxJ ↦
        (hD_sub hxD).2 hxJ
      rw [Finset.card_union_of_disjoint hdisj, hJ, hD_card]
      omega
    obtain ⟨K, hJK, hKt⟩ := hex
    have hsum : ∑ v ∈ J, (p v).toReal ≤ ∑ v ∈ K, (p v).toReal :=
      Finset.sum_le_sum_of_subset_of_nonneg hJK fun _ _ _ ↦ ENNReal.toReal_nonneg
    exact hsum.trans (hKt ▸ sum_toReal_le_topMass p K)
  · have hem : {r : ℝ | ∃ J : Finset V, J.card = s ∧ r = ∑ v ∈ J, (p v).toReal} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hne
    rw [topMass, hem, Real.sSup_empty]
    exact topMass_nonneg p t

/-- Attainability of `topMass p s` on an infinite vertex set `V`. -/
theorem exists_finset_card_eq_sum_eq_topMass [Infinite V] (p : PMF V) (s : ℕ) :
    ∃ J : Finset V, J.card = s ∧ ∑ v ∈ J, (p v).toReal = topMass p s := by
  classical
  have hsumm : Summable (fun v ↦ (p v).toReal) :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  by_cases hfin : ∃ F : Finset V, F.card = s ∧ ∀ v ∈ F, 0 < (p v).toReal
  · obtain ⟨F₀, hF₀_card, hF₀_pos⟩ := hfin
    cases s with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ m =>
      have hF₀_ne : F₀.Nonempty := Finset.card_pos.mp (by rw [hF₀_card]; omega)
      let ε := F₀.inf' hF₀_ne (fun v ↦ (p v).toReal)
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]; exact hF₀_pos
      have hfin_ge : {v : V | ε ≤ (p v).toReal}.Finite := by
        by_contra hnf
        have hinf : {v : V | ε ≤ (p v).toReal}.Infinite := Set.not_finite.mp hnf
        have hsum_ge : ∀ N : ℕ, (N : ℝ) * ε ≤ ∑' v, (p v).toReal := fun N ↦ by
          obtain ⟨A, hA_sub, hA_card⟩ := hinf.exists_subset_card_eq N
          have h1 : (N : ℝ) * ε ≤ ∑ v ∈ A, (p v).toReal := by
            calc (N : ℝ) * ε = ∑ _v ∈ A, ε := by simp [hA_card]
              _ ≤ ∑ v ∈ A, (p v).toReal := Finset.sum_le_sum fun v hv ↦ hA_sub hv
          exact h1.trans (hsumm.sum_le_tsum A fun _ _ ↦ ENNReal.toReal_nonneg)
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        have h1 : (1 : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
        have h2 := hsum_ge N
        have hts : ∑' v, (p v).toReal = 1 := by
          rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
        linarith
      let G : Finset V := hfin_ge.toFinset ∪ F₀
      have hF₀_sub_G : F₀ ⊆ G := Finset.subset_union_right
      have hpow_ne : (G.powersetCard (m + 1)).Nonempty :=
        Finset.powersetCard_nonempty.mpr (hF₀_card ▸ Finset.card_le_card hF₀_sub_G)
      obtain ⟨J, hJG, hJmax⟩ := (G.powersetCard (m + 1)).exists_max_image
        (fun A ↦ ∑ v ∈ A, (p v).toReal) hpow_ne
      rw [Finset.mem_powersetCard] at hJG
      have hJ_opt : ∀ K : Finset V, K.card = m + 1 →
          ∑ v ∈ K, (p v).toReal ≤ ∑ v ∈ J, (p v).toReal := by
        intro K hKc
        by_cases hKG : K ⊆ G
        · exact hJmax K (Finset.mem_powersetCard.mpr ⟨hKG, hKc⟩)
        · have hreplace : ∀ (A : Finset V), A.card = m + 1 → ¬ A ⊆ G →
              ∃ B : Finset V, B.card = m + 1 ∧ (B \ G).card < (A \ G).card ∧
                ∑ v ∈ A, (p v).toReal ≤ ∑ v ∈ B, (p v).toReal := by
            intro A hAc hAG
            obtain ⟨x₀, hx₀A, hx₀G⟩ := Finset.not_subset.mp hAG
            have hpx₀_lt : (p x₀).toReal < ε := by
              by_contra hge; push Not at hge
              exact hx₀G (Finset.mem_union_left _ (hfin_ge.mem_toFinset.mpr hge))
            have hcard_AG : (A ∩ G).card < m + 1 := by
              have hss : A ∩ G ⊂ A := Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left,
                  fun h ↦ hx₀G (Finset.mem_inter.mp (by rw [h]; exact hx₀A)).2⟩
              have := Finset.card_lt_card hss
              omega
            obtain ⟨y, hyG, hyA⟩ : ∃ y ∈ G, y ∉ A := by
              by_contra hall
              push Not at hall
              have hle := Finset.card_le_card (show F₀ ⊆ A ∩ G from fun z hz ↦
                Finset.mem_inter.mpr ⟨hall z (hF₀_sub_G hz), hF₀_sub_G hz⟩)
              omega
            refine ⟨insert y (A.erase x₀), ?_, ?_, ?_⟩
            · have hy_ne : y ∉ A.erase x₀ := fun h ↦ hyA (Finset.mem_of_mem_erase h)
              rw [Finset.card_insert_of_notMem hy_ne, Finset.card_erase_of_mem hx₀A, hAc]; omega
            · have hsub : (insert y (A.erase x₀)) \ G ⊆ (A \ G).erase x₀ := by
                intro z hz
                rw [Finset.mem_sdiff, Finset.mem_insert] at hz
                rw [Finset.mem_erase, Finset.mem_sdiff]
                rcases hz.1 with rfl | hz'
                · exact absurd hyG hz.2
                · exact ⟨(Finset.mem_erase.mp hz').1, (Finset.mem_erase.mp hz').2, hz.2⟩
              refine (Finset.card_le_card hsub).trans_lt ?_
              exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hx₀A, hx₀G⟩)
            · have hy_ne : y ∉ A.erase x₀ := fun h ↦ hyA (Finset.mem_of_mem_erase h)
              rw [Finset.sum_insert hy_ne, Finset.sum_erase_eq_sub hx₀A]
              have hpy_ge : ε ≤ (p y).toReal := by
                rcases Finset.mem_union.mp hyG with hy1 | hy2
                · exact hfin_ge.mem_toFinset.mp hy1
                · exact Finset.inf'_le _ hy2
              linarith
          have hnat_rec : ∀ k : ℕ, ∀ A : Finset V, A.card = m + 1 → (A \ G).card = k →
              ∑ v ∈ A, (p v).toReal ≤ ∑ v ∈ J, (p v).toReal := by
            intro k
            induction k using Nat.strong_induction_on with
            | _ k ih =>
              intro A hAc hk
              by_cases hAG : A ⊆ G
              · exact hJmax A (Finset.mem_powersetCard.mpr ⟨hAG, hAc⟩)
              · obtain ⟨B, hBc, hBcard, hBsum⟩ := hreplace A hAc hAG
                exact hBsum.trans (ih (B \ G).card (hk ▸ hBcard) B hBc rfl)
          exact hnat_rec (K \ G).card K hKc rfl
      refine ⟨J, hJG.2, le_antisymm (sum_toReal_le_topMass p J |>.trans_eq (by rw [hJG.2])) ?_⟩
      exact csSup_le ⟨∑ v ∈ J, (p v).toReal, J, hJG.2, rfl⟩ fun r ⟨K, hKc, hr⟩ ↦
        hr ▸ hJ_opt K hKc
  · have hpos_fin : ({v : V | 0 < (p v).toReal}).Finite := by
      by_contra hnf
      have hinf : {v : V | 0 < (p v).toReal}.Infinite := Set.not_finite.mp hnf
      obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq s
      exact hfin ⟨F, hF_card, fun v hv ↦ hF_sub hv⟩
    let P := hpos_fin.toFinset
    have hP_card : P.card < s := by
      by_contra hge
      push Not at hge
      obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hge
      exact hfin ⟨F, hF_card, fun v hv ↦ hpos_fin.mem_toFinset.mp (hF_sub hv)⟩
    have hP_sum : ∑ v ∈ P, (p v).toReal = 1 := by
      have hts : ∑' v, (p v).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]
      rw [← hts]
      refine (tsum_eq_sum fun v hv ↦ ?_).symm
      by_contra hne
      have hpos : 0 < (p v).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)
      exact hv (hpos_fin.mem_toFinset.mpr hpos)
    have hinf_comp : (Set.univ \ (P : Set V)).Infinite := Set.infinite_univ.sdiff P.finite_toSet
    obtain ⟨D, hD_sub, hD_card⟩ := hinf_comp.exists_subset_card_eq (s - P.card)
    have hdisj : Disjoint P D := Finset.disjoint_right.mpr fun x hxD hxP ↦ (hD_sub hxD).2 hxP
    have hcard_eq : (P ∪ D).card = s := by
      rw [Finset.card_union_of_disjoint hdisj, hD_card]; omega
    have hD_zero : ∑ v ∈ D, (p v).toReal = 0 := Finset.sum_eq_zero fun v hv ↦ by
      by_contra hne
      exact (hD_sub hv).2 (hpos_fin.mem_toFinset.mpr
        (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne)))
    have hsum_eq : ∑ v ∈ P ∪ D, (p v).toReal = 1 := by
      rw [Finset.sum_union hdisj, hD_zero, add_zero, hP_sum]
    refine ⟨P ∪ D, hcard_eq, ?_⟩
    rw [hsum_eq]
    have hle1 : 1 ≤ topMass p s := by
      have := hcard_eq ▸ sum_toReal_le_topMass p (P ∪ D)
      rwa [hsum_eq] at this
    exact le_antisymm hle1 (topMass_le_one p s)

/-- A distribution `p` majorizes `q` iff $p^*(j) \ge q^*(j)$ for all $j \in \mathbb{N}$. -/
def Majorizes (p q : PMF V) : Prop :=
  ∀ j : ℕ, topMass q j ≤ topMass p j

theorem majorizes_def (p q : PMF V) :
    Majorizes p q ↔ ∀ j : ℕ, topMass q j ≤ topMass p j := by
  rw [Majorizes]

theorem Majorizes.refl (p : PMF V) : Majorizes p p := fun _ ↦ le_rfl

theorem Majorizes.trans {p q r : PMF V} (hpq : Majorizes p q) (hqr : Majorizes q r) :
    Majorizes p r := fun j ↦ (hqr j).trans (hpq j)

/-- A distribution `p : PMF V` is greedily arranged along `vseq` iff $p(v_i) \ge p(v_{i+1})$
for all $i \in \mathbb{N}$. -/
def IsGreedilyArranged (vseq : ℕ ≃ V) (p : PMF V) : Prop :=
  ∀ i : ℕ, p (vseq (i + 1)) ≤ p (vseq i)

theorem isGreedilyArranged_def (vseq : ℕ ≃ V) (p : PMF V) :
    IsGreedilyArranged vseq p ↔ ∀ i : ℕ, p (vseq (i + 1)) ≤ p (vseq i) := by
  rw [IsGreedilyArranged]

theorem IsGreedilyArranged.antitone {vseq : ℕ ≃ V} {p : PMF V} (hp : IsGreedilyArranged vseq p) :
    Antitone (fun i ↦ p (vseq i)) :=
  antitone_nat_of_succ_le hp

/-- A distribution `p : PMF V` is half-greedily arranged with respect to `(T, v₀, vseq)`
if it is supported on one parity class `V_r` ($r \in \{0, 1\}$) and is nonincreasing in `vseq`
order within that parity class. -/
def IsHalfGreedilyArranged (T : SimpleGraph V) (v₀ : V) (vseq : ℕ ≃ V) (p : PMF V) : Prop :=
  ∃ r : Fin 2, (∀ v : V, v ∉ parityClass T v₀ r → p v = 0) ∧
    ∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ r → vseq j ∈ parityClass T v₀ r →
      p (vseq j) ≤ p (vseq i)

theorem isHalfGreedilyArranged_def (T : SimpleGraph V) (v₀ : V) (vseq : ℕ ≃ V) (p : PMF V) :
    IsHalfGreedilyArranged T v₀ vseq p ↔
      ∃ r : Fin 2, (∀ v : V, v ∉ parityClass T v₀ r → p v = 0) ∧
        ∀ {i j : ℕ}, i ≤ j → vseq i ∈ parityClass T v₀ r → vseq j ∈ parityClass T v₀ r →
          p (vseq j) ≤ p (vseq i) := by
  rw [IsHalfGreedilyArranged]

end DistributionsAndMajorization

end Papers.arxiv_2302_00760
