module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "The existence of
   ground state solutions for nonlinear p-Laplacian equations on lattice graphs",
   arXiv:2310.08119, https://arxiv.org/abs/2310.08119v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.BakryEmery
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finsupp.Defs
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Lattice graph $\mathbb{Z}^N$ and discrete Sobolev/energy spaces

This module formalizes the lattice graph $\mathbb{Z}^N = (\mathbb{V}, \mathbb{E})$ (backed by
`SimpleGraph.intLatticeGraph`, `Combinatorics.Grid.intAxisPoint`, and `SimpleGraph.pLaplacian`)
and the discrete function spaces $\ell^p(\mathbb{V})$, $W^{1,p}(\mathbb{V})$, and the weighted
energy space $E$ for $1 \le p < \infty$ and positive potential $V : \mathbb{V} \to \mathbb{R}_{>0}$,
following Hua and Xu (arXiv:2310.08119).

## Main declarations

* `LatticeVertex`, `latticeAdj`, `latticeGraph`, `LatticeEdge`, `edgeSwap`: the $N$-dimensional
  integer lattice graph $\mathbb{Z}^N$ and directed-pair edge representation.
* `neighborEquiv`, `degree_latticeGraph`: coordinate bijection for neighbors in $\mathbb{Z}^N$ and
  constant vertex degree $2N$ (for all $N \in \mathbb{N}$, including $N = 0$).
* `basisVec`, `IsTPeriodic`, `periodicOmega`, `exists_bounds_of_isTPeriodic_pos`: $T$-periodic
  functions on $\mathbb{Z}^N$ and uniform positive bounds on $T$-periodic potentials.
* `grad`, `pLaplacian`, `pDirichletEnergy`: discrete gradient, $p$-Laplacian, and $p$-Dirichlet
  functional.
* `MemEnergySpace`, `MemW1p`, `EnergySpace`, `W1pSpace`, `lpReal`: weighted energy space $E$ as a
  complete normed vector space induced from the $\ell^p$ product of edge and vertex coordinates.
* `pDirichletEnergy_le_mul_lp`, `lpEquivEnergySpace`, `lpEquivW1pSpace`, `w1pEquivEnergySpace`,
  `lem2_1_norm_equiv`, `abs_apply_le_norm`: equivalence of $\ell^p(\mathbb{V})$,
  $W^{1,p}(\mathbb{V})$, and $E$ under $0 < V_1 \le V(x) \le V_2$.
* `energySpace_reflexive_of_bdd`, `energySpace_reflexive`: reflexivity of $E$ for $1 < p$.
* `integration_by_parts`, `integration_by_parts_fun`: discrete integration by parts against
  finitely supported test functions.
* `lp_embedding`, `lp_interpolation_ineq`, `energySpace_weak_subseq`: $\ell^p \hookrightarrow
  \ell^q$ embeddings, interpolation inequality, and weak/pointwise subsequence convergence in $E$.
* `ofFinsupp`, `deltaE`, `hasSum_deltaE`, `shiftEnergy`: finitely supported embeddings, vertex
  delta expansion, and isometric $T$-period lattice shifts on $E$.

## Source correspondence

Corresponds to `p-laplacian.tex`:
* Section 1 (lines 119--128, 148--150, 181--205): `LatticeVertex`, `latticeGraph`, `pLaplacian`,
  `pDirichletEnergy`, `basisVec`, `IsTPeriodic`, `EnergySpace`, `W1pSpace`, `lpReal`.
* Section 2, Lemma `\label{lem2.1}` (lines 236--252): `memW1p_iff_memℓp`,
  `memEnergySpace_iff_memℓp`, `lem2_1_norm_equiv`, `lpEquivEnergySpace`, `lpEquivW1pSpace`,
  `w1pEquivEnergySpace`.
* Section 2, Lemma `\label{reflexive}` (lines 254--260): `energySpace_reflexive_of_bdd`,
  `energySpace_reflexive`.
* Section 2, Integration by parts & Lemma `\label{embedding}` (lines 262--267, 307--320):
  `integration_by_parts_fun`, `integration_by_parts`, `lp_embedding`, `energySpace_weak_subseq`,
  `energySpace_weak_subseq_of_isTPeriodic`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2310_08119

section LatticeGraph

/-- Vertices of the $N$-dimensional integer lattice $\mathbb{Z}^N$. -/
abbrev LatticeVertex (N : ℕ) := Fin N → ℤ

/-- The standard lattice graph $\mathbb{Z}^N = (\mathbb{V}, \mathbb{E})$ as a `SimpleGraph`,
backed by `SimpleGraph.intLatticeGraph`. -/
abbrev latticeGraph (N : ℕ) : SimpleGraph (LatticeVertex N) :=
  SimpleGraph.intLatticeGraph N

/-- Adjacency relation on $\mathbb{Z}^N$: $\sum_{i=1}^N |x_i - y_i| = 1$. -/
abbrev latticeAdj {N : ℕ} (x y : LatticeVertex N) : Prop :=
  (latticeGraph N).Adj x y

/-- Unfolding characterization of `latticeAdj`. -/
theorem latticeAdj_def {N : ℕ} (x y : LatticeVertex N) :
    latticeAdj x y ↔ ∑ i : Fin N, |x i - y i| = 1 := SimpleGraph.intLatticeGraph_adj

/-- Coordinate $\ell^1$-distance characterization of adjacency in `latticeGraph N`. -/
theorem latticeGraph_adj {N : ℕ} {x y : LatticeVertex N} :
    (latticeGraph N).Adj x y ↔ ∑ i : Fin N, |x i - y i| = 1 := SimpleGraph.intLatticeGraph_adj

/-- Ordered adjacent vertex pairs in $\mathbb{Z}^N$, indexing directed edges `(x, y)` with
`x ~ y`. -/
abbrev LatticeEdge (N : ℕ) :=
  { e : LatticeVertex N × LatticeVertex N // (latticeGraph N).Adj e.1 e.2 }

/-- Orientation reversal on ordered edges of $\mathbb{Z}^N$. -/
def edgeSwap {N : ℕ} : LatticeEdge N ≃ LatticeEdge N where
  toFun e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  invFun e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem edgeSwap_fst {N : ℕ} (e : LatticeEdge N) : (edgeSwap e).1.1 = e.1.2 := by rfl
@[simp] theorem edgeSwap_snd {N : ℕ} (e : LatticeEdge N) : (edgeSwap e).1.2 = e.1.1 := by rfl
@[simp] theorem edgeSwap_edgeSwap {N : ℕ} (e : LatticeEdge N) : edgeSwap (edgeSwap e) = e := by rfl

/-- Standard $i$-th coordinate unit vector $e_i \in \mathbb{Z}^N$, backed by
`Combinatorics.Grid.intAxisPoint`. -/
abbrev basisVec {N : ℕ} (i : Fin N) : LatticeVertex N :=
  Combinatorics.Grid.intAxisPoint N i 1

theorem basisVec_apply {N : ℕ} (i j : Fin N) :
    basisVec i j = if j = i then 1 else 0 := Combinatorics.Grid.intAxisPoint_apply N i 1 j

/-- The $i$-th coordinate of `basisVec i` equals `1`. -/
theorem basisVec_self {N : ℕ} (i : Fin N) : basisVec i i = 1 :=
  Combinatorics.Grid.intAxisPoint_apply_self N i 1

/-- Off-diagonal coordinates of `basisVec i` equal `0`. -/
theorem basisVec_ne {N : ℕ} {i j : Fin N} (h : j ≠ i) : basisVec i j = 0 :=
  Combinatorics.Grid.intAxisPoint_apply_of_ne N 1 h

private lemma existsUnique_coord_of_latticeAdj {N : ℕ} {x y : LatticeVertex N}
    (h : latticeAdj x y) :
    ∃! i : Fin N, |x i - y i| = 1 ∧ ∀ j : Fin N, j ≠ i → x j = y j := by
  obtain ⟨i, hj_eq, hi1⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp h
  refine ⟨i, ⟨hi1, hj_eq⟩, fun k hk ↦ ?_⟩
  by_contra hki
  have hk1 := hk.1
  rw [hj_eq k hki, sub_self, abs_zero] at hk1; exact zero_ne_one hk1

private noncomputable def neighborToPair {N : ℕ} (x : LatticeVertex N)
    (y : (latticeGraph N).neighborSet x) : Fin N × Bool :=
  let i := Classical.choose (existsUnique_coord_of_latticeAdj y.2)
  (i, decide (y.1 i = x i + 1))

private def pairToNeighbor {N : ℕ} (x : LatticeVertex N) (p : Fin N × Bool) :
    (latticeGraph N).neighborSet x :=
  ⟨fun j ↦ if j = p.1 then (if p.2 then x j + 1 else x j - 1) else x j, by
    rw [SimpleGraph.mem_neighborSet, latticeGraph_adj, Finset.sum_eq_single p.1]
    · cases p.2 <;> simp
    · intro j _ hj; simp [hj]
    · intro hp; exact absurd (Finset.mem_univ p.1) hp⟩

/-- Bijection between the neighbors of $x \in \mathbb{Z}^N$ and signed coordinate directions
`Fin N × Bool`. -/
noncomputable def neighborEquiv {N : ℕ} (x : LatticeVertex N) :
    (latticeGraph N).neighborSet x ≃ Fin N × Bool where
  toFun := neighborToPair x
  invFun := pairToNeighbor x
  left_inv y := by
    rcases y with ⟨y, hy⟩
    have hspec := Classical.choose_spec (existsUnique_coord_of_latticeAdj hy)
    set i := Classical.choose (existsUnique_coord_of_latticeAdj hy)
    have hi := hspec.1
    ext j
    change (if j = i then (if decide (y i = x i + 1) then x j + 1 else x j - 1) else x j) = y j
    by_cases hj : j = i
    · rw [hj, ite_eq_left rfl]
      by_cases hb : y i = x i + 1
      · simp [hb]
      · rw [decide_eq_false hb, ite_eq_right (by decide)]
        rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 hi.1 with hpos | hneg <;> omega
    · rw [ite_eq_right hj, (hi.2 j hj).symm]
  right_inv p := by
    rcases p with ⟨i, b⟩
    let y := pairToNeighbor x (i, b)
    let h := existsUnique_coord_of_latticeAdj y.2
    set i' := Classical.choose h
    have hi_spec : |x i - y.1 i| = 1 ∧ ∀ j : Fin N, j ≠ i → x j = y.1 j :=
      ⟨by cases b <;> simp [y, pairToNeighbor], fun j hj ↦ by simp [y, pairToNeighbor, hj]⟩
    have hieq : i = i' := (Classical.choose_spec h).2 i hi_spec
    change (i', decide (y.1 i' = x i' + 1)) = (i, b)
    rw [← hieq]
    ext
    · rfl
    · cases b <;> simp [y, pairToNeighbor]; omega

@[simp]
theorem neighborEquiv_symm_apply {N : ℕ} (x : LatticeVertex N) (i : Fin N) (b : Bool) (j : Fin N) :
    ((neighborEquiv x).symm (i, b)).1 j =
      if j = i then (if b then x j + 1 else x j - 1) else x j := by rfl

/-- Every vertex in $\mathbb{Z}^N$ has degree $2N$ (including $0$ when $N = 0$). -/
theorem degree_latticeGraph {N : ℕ} (x : LatticeVertex N) :
    (latticeGraph N).degree x = 2 * N := SimpleGraph.intLatticeGraph_degree x

/-- Equivalence between ordered edges of $\mathbb{Z}^N$ and vertex-direction pairs. -/
noncomputable def edgeEquiv {N : ℕ} : LatticeEdge N ≃ LatticeVertex N × (Fin N × Bool) where
  toFun e := (e.1.1, neighborEquiv e.1.1 ⟨e.1.2, e.2⟩)
  invFun p := ⟨(p.1, ((neighborEquiv p.1).symm p.2).1), ((neighborEquiv p.1).symm p.2).2⟩
  left_inv e := Subtype.ext <| Prod.ext rfl
    (congrArg Subtype.val ((neighborEquiv e.1.1).symm_apply_apply ⟨e.1.2, e.2⟩))
  right_inv p := Prod.ext rfl ((neighborEquiv p.1).apply_symm_apply p.2)

@[simp] theorem edgeEquiv_apply_fst {N : ℕ} (e : LatticeEdge N) : (edgeEquiv e).1 = e.1.1 := by rfl
@[simp] theorem edgeEquiv_symm_apply_fst {N : ℕ} (p : LatticeVertex N × (Fin N × Bool)) :
    (edgeEquiv.symm p).1.1 = p.1 := by rfl

end LatticeGraph

section Periodicity

/-- A function $g : \mathbb{Z}^N \to \mathbb{R}$ is $T$-periodic if it is invariant under shifts
by $T e_i$ in every coordinate direction $i$. -/
def IsTPeriodic (N T : ℕ) (g : LatticeVertex N → ℝ) : Prop :=
  ∀ (x : LatticeVertex N) (i : Fin N), g (x + (T : ℤ) • basisVec i) = g x

/-- Unfolding characterization of `IsTPeriodic`. -/
theorem isTPeriodic_def (N T : ℕ) (g : LatticeVertex N → ℝ) :
    IsTPeriodic N T g ↔
      ∀ (x : LatticeVertex N) (i : Fin N), g (x + (T : ℤ) • basisVec i) = g x := by rfl

private lemma isTPeriodic_add_zsmul_basisVec {N T : ℕ} {g : LatticeVertex N → ℝ}
    (hg : IsTPeriodic N T g) (i : Fin N) (m : ℤ) :
    ∀ x : LatticeVertex N, g (x + (T : ℤ) • (m • basisVec i)) = g x := by
  induction m using Int.induction_on with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    have hstep : x + (T : ℤ) • (((k : ℤ) + 1) • basisVec i) =
        (x + (T : ℤ) • ((k : ℤ) • basisVec i)) + (T : ℤ) • basisVec i := by
      rw [add_smul, one_smul, smul_add, add_assoc]
    rw [hstep, hg, ih]
  | pred k ih =>
    intro x
    have hlin : (-(k : ℤ) - 1) • basisVec i + basisVec i = (-(k : ℤ)) • basisVec i := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have hstep : (x + (T : ℤ) • ((-(k : ℤ) - 1) • basisVec i)) + (T : ℤ) • basisVec i =
        x + (T : ℤ) • ((-(k : ℤ)) • basisVec i) := by rw [add_assoc, ← smul_add, hlin]
    rw [← hg (x + (T : ℤ) • ((-(k : ℤ) - 1) • basisVec i)) i, hstep, ih]

/-- A $T$-periodic function is invariant under arbitrary lattice translations by $T k$ for
$k \in \mathbb{Z}^N$. -/
theorem IsTPeriodic.add_smul {N T : ℕ} {g : LatticeVertex N → ℝ} (hg : IsTPeriodic N T g)
    (x k : LatticeVertex N) : g (x + (T : ℤ) • k) = g x := by
  have hk : k = ∑ i : Fin N, k i • basisVec i := by ext j; simp [Finset.sum_apply, mul_comm]
  have hs : ∀ s : Finset (Fin N), ∀ y : LatticeVertex N,
      g (y + (T : ℤ) • ∑ i ∈ s, k i • basisVec i) = g y := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro y; simp
    | @insert i s hi ih =>
      intro y
      rw [Finset.sum_insert hi, smul_add, ← add_assoc, ih, isTPeriodic_add_zsmul_basisVec hg]
  simpa only [← hk] using hs Finset.univ x

/-- Fundamental domain $\Omega = [0, T)^N \cap \mathbb{Z}^N$ for $T$-periodic functions. -/
def periodicOmega (N T : ℕ) : Set (LatticeVertex N) :=
  { x | ∀ i : Fin N, 0 ≤ x i ∧ x i < (T : ℤ) }

theorem mem_periodicOmega_iff {N T : ℕ} (x : LatticeVertex N) :
    x ∈ periodicOmega N T ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i < (T : ℤ) := by rfl

/-- The fundamental domain $\Omega = [0, T)^N \cap \mathbb{Z}^N$ is finite. -/
theorem finite_periodicOmega (N T : ℕ) : (periodicOmega N T).Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Ico (0 : ℤ) (T : ℤ)).subset fun _ hx i ↦ hx i

/-- Every vertex $y \in \mathbb{Z}^N$ shifts by a multiple of $T$ into the fundamental domain
$\Omega$. -/
theorem exists_shift_mem_periodicOmega {N T : ℕ} (hT : 0 < T) (y : LatticeVertex N) :
    ∃ k : LatticeVertex N, y - (T : ℤ) • k ∈ periodicOmega N T := by
  refine ⟨fun i ↦ y i / (T : ℤ), fun i ↦ ?_⟩
  have hTpos : (0 : ℤ) < T := Int.natCast_pos.mpr hT
  have hmod : y i - (T : ℤ) * (y i / (T : ℤ)) = y i % (T : ℤ) := by
    linarith [Int.mul_ediv_add_emod (y i) (T : ℤ)]
  simpa [hmod] using ⟨Int.emod_nonneg (y i) hTpos.ne', Int.emod_lt_of_pos (y i) hTpos⟩

/-- A positive $T$-periodic potential $V$ satisfies uniform bounds $0 < V_1 \le V(x) \le V_2$. -/
theorem exists_bounds_of_isTPeriodic_pos {N T : ℕ} {V : LatticeVertex N → ℝ} (hT : 0 < T)
    (hper : IsTPeriodic N T V) (hV : ∀ x, 0 < V x) :
    ∃ V₁ V₂ : ℝ, 0 < V₁ ∧ ∀ x : LatticeVertex N, V₁ ≤ V x ∧ V x ≤ V₂ := by
  let S : Finset (LatticeVertex N) := (finite_periodicOmega N T).toFinset
  have hSne : S.Nonempty := ⟨0, by
    rw [Set.Finite.mem_toFinset, mem_periodicOmega_iff]
    exact fun _ ↦ ⟨le_rfl, Int.natCast_pos.mpr hT⟩⟩
  refine ⟨S.inf' hSne V, S.sup' hSne V, (Finset.lt_inf'_iff hSne).mpr fun y _ ↦ hV y, fun x ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_mem_periodicOmega hT x
  have hxS : x - (T : ℤ) • k ∈ S := (Set.Finite.mem_toFinset _).mpr hk
  have hVx : V x = V (x - (T : ℤ) • k) := by
    simpa [sub_add_cancel] using hper.add_smul (x - (T : ℤ) • k) k
  rw [hVx]; exact ⟨Finset.inf'_le V hxS, Finset.le_sup' V hxS⟩

end Periodicity

section Operators

/-- Discrete difference operator $\nabla_{xy} u = u(y) - u(x)$. -/
def grad {N : ℕ} (u : LatticeVertex N → ℝ) (x y : LatticeVertex N) : ℝ := u y - u x

theorem grad_apply {N : ℕ} (u : LatticeVertex N → ℝ) (x y : LatticeVertex N) :
    grad u x y = u y - u x := by rfl
@[simp] theorem grad_zero {N : ℕ} (x y : LatticeVertex N) :
    grad (0 : LatticeVertex N → ℝ) x y = 0 := by simp [grad]
@[simp] theorem grad_add {N : ℕ} (u v : LatticeVertex N → ℝ) (x y : LatticeVertex N) :
    grad (u + v) x y = grad u x y + grad v x y := by simp [grad]; ring
@[simp] theorem grad_sub {N : ℕ} (u v : LatticeVertex N → ℝ) (x y : LatticeVertex N) :
    grad (u - v) x y = grad u x y - grad v x y := by simp [grad]; ring
@[simp] theorem grad_neg {N : ℕ} (u : LatticeVertex N → ℝ) (x y : LatticeVertex N) :
    grad (-u) x y = -grad u x y := by simp [grad]; ring
@[simp] theorem grad_smul {N : ℕ} (c : ℝ) (u : LatticeVertex N → ℝ) (x y : LatticeVertex N) :
    grad (c • u) x y = c * grad u x y := by simp [grad]; ring

/-- Discrete $p$-Laplacian $\Delta_p u(x) = \sum_{y \sim x} |u(y) - u(x)|^{p-2}(u(y) - u(x))$,
backed by `SimpleGraph.pLaplacian`. -/
noncomputable abbrev pLaplacian (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ)
    (x : LatticeVertex N) : ℝ :=
  (latticeGraph N).pLaplacian (fun _ _ ↦ 1) (fun _ ↦ 1) p u x

/-- Unfolding formula for the discrete $p$-Laplacian `pLaplacian`. -/
theorem pLaplacian_def (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ) (x : LatticeVertex N) :
    pLaplacian N p u x =
      ∑ y ∈ (latticeGraph N).neighborFinset x, |u y - u x| ^ (p - 2) * (u y - u x) := by
  simp [SimpleGraph.pLaplacian_def]

/-- The $p$-Dirichlet functional
$\mathcal{E}_p(u) = \frac{1}{2} \sum_{x \sim y} |u(y) - u(x)|^p$. -/
noncomputable def pDirichletEnergy (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p

/-- Unfolding formula for the $p$-Dirichlet functional `pDirichletEnergy`. -/
theorem pDirichletEnergy_def (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ) :
    pDirichletEnergy N p u = (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p := by rfl

/-- Nonnegativity of the $p$-Dirichlet functional `pDirichletEnergy`. -/
theorem pDirichletEnergy_nonneg (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ) :
    0 ≤ pDirichletEnergy N p u := by
  rw [pDirichletEnergy_def]; exact mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)

end Operators

section EnergySpaceDef

/-- Membership condition for the weighted energy space $E$: summability of $|\nabla_{xy} u|^p$
over ordered edges and of $V(x)|u(x)|^p$ over vertices. -/
def MemEnergySpace (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (u : LatticeVertex N → ℝ) : Prop :=
  Summable (fun e : LatticeEdge N ↦ |u e.1.2 - u e.1.1| ^ p) ∧
    Summable (fun x : LatticeVertex N ↦ V x * |u x| ^ p)

/-- Unfolding characterization of `MemEnergySpace`. -/
theorem memEnergySpace_def (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (u : LatticeVertex N → ℝ) :
    MemEnergySpace N V p u ↔
      Summable (fun e : LatticeEdge N ↦ |u e.1.2 - u e.1.1| ^ p) ∧
        Summable (fun x : LatticeVertex N ↦ V x * |u x| ^ p) := by rfl

/-- Membership condition for $W^{1,p}(\mathbb{V})$, i.e. `MemEnergySpace` with weight $V \equiv 1$.
-/
abbrev MemW1p (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ) : Prop :=
  MemEnergySpace N (fun _ ↦ 1) p u

/-- Real-valued $\ell^p$ sequence space with real exponent $p$. -/
abbrev lpReal (ι : Type*) (p : ℝ) := lp (fun _ : ι ↦ ℝ) (ENNReal.ofReal p)

private lemma toReal_ofReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (zero_le_one.trans hp)

private lemma pos_of_one_le {p : ℝ} (hp : 1 ≤ p) : 0 < p := zero_lt_one.trans_le hp

private lemma toReal_ofReal_pos {p : ℝ} (hp : 1 ≤ p) : 0 < (ENNReal.ofReal p).toReal := by
  rw [toReal_ofReal_of_one_le hp]; exact pos_of_one_le hp

private noncomputable def edgeCoordFun {N : ℕ} (p : ℝ) (u : LatticeVertex N → ℝ)
    (e : LatticeEdge N) : ℝ := (2 : ℝ)⁻¹ ^ (1 / p) * (u e.1.2 - u e.1.1)

private noncomputable def vertCoordFun {N : ℕ} (V : LatticeVertex N → ℝ) (p : ℝ)
    (u : LatticeVertex N → ℝ) (x : LatticeVertex N) : ℝ := (V x) ^ (1 / p) * u x

private lemma edgeCoordFun_norm_rpow {N : ℕ} {p : ℝ} (hp : 1 ≤ p) (u : LatticeVertex N → ℝ)
    (e : LatticeEdge N) :
    ‖edgeCoordFun p u e‖ ^ (ENNReal.ofReal p).toReal = (1 / 2 : ℝ) * |u e.1.2 - u e.1.1| ^ p := by
  have hp0 : 0 < p := pos_of_one_le hp
  have hc : 0 ≤ (2 : ℝ)⁻¹ ^ (1 / p) := Real.rpow_nonneg (by norm_num) _
  rw [toReal_ofReal_of_one_le hp, edgeCoordFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
    Real.mul_rpow hc (abs_nonneg _), ← Real.rpow_mul (by positivity),
    one_div_mul_cancel hp0.ne', Real.rpow_one, one_div]

private lemma vertCoordFun_norm_rpow {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) (u : LatticeVertex N → ℝ) (x : LatticeVertex N) :
    ‖vertCoordFun V p u x‖ ^ (ENNReal.ofReal p).toReal = V x * |u x| ^ p := by
  have hp0 : 0 < p := pos_of_one_le hp
  have hc : 0 ≤ (V x) ^ (1 / p) := Real.rpow_nonneg (hV x).le _
  rw [toReal_ofReal_of_one_le hp, vertCoordFun, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc,
    Real.mul_rpow hc (abs_nonneg _), ← Real.rpow_mul (hV x).le,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma memEnergySpace_iff_memℓp_coords {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) (u : LatticeVertex N → ℝ) :
    MemEnergySpace N V p u ↔
      Memℓp (edgeCoordFun p u) (ENNReal.ofReal p) ∧
        Memℓp (vertCoordFun V p u) (ENNReal.ofReal p) := by
  rw [memEnergySpace_def, memℓp_gen_iff (toReal_ofReal_pos hp),
    memℓp_gen_iff (toReal_ofReal_pos hp)]
  simp_rw [edgeCoordFun_norm_rpow hp, vertCoordFun_norm_rpow hp hV]
  rw [summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-- The weighted discrete energy space
$E = \{ u \in C(\mathbb{V}) : \|u\| < \infty \}$. -/
@[ext]
structure EnergySpace (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) where
  /-- Underlying vertex function. -/
  toFun : LatticeVertex N → ℝ
  /-- Finite energy condition. -/
  mem_energy' : MemEnergySpace N V p toFun

/-- The discrete Sobolev space $W^{1,p}(\mathbb{V})$ as the energy space with potential
$V \equiv 1$. -/
abbrev W1pSpace (N : ℕ) (p : ℝ) (hp : 1 ≤ p) :=
  EnergySpace N (fun _ ↦ 1) p hp (fun _ ↦ zero_lt_one)

namespace EnergySpace

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Function coercion for elements of `EnergySpace`. -/
instance instCoeFun : CoeFun (EnergySpace N V p hp hV) (fun _ ↦ LatticeVertex N → ℝ) :=
  ⟨EnergySpace.toFun⟩

/-- Unfolding formula for the function coercion of a constructor `EnergySpace.mk`. -/
theorem coeFn_mk (f : LatticeVertex N → ℝ) (hf : MemEnergySpace N V p f) :
    ((⟨f, hf⟩ : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = f := by rfl

/-- Finite-energy predicate `MemEnergySpace` for elements of `EnergySpace`. -/
theorem mem_energy (u : EnergySpace N V p hp hV) : MemEnergySpace N V p u := u.mem_energy'

/-- Summability of edge differences `|u(y) - u(x)|^p` for `u ∈ E`. -/
theorem summable_edge (u : EnergySpace N V p hp hV) :
    Summable (fun e : LatticeEdge N ↦ |u e.1.2 - u e.1.1| ^ p) := u.mem_energy'.1

/-- Summability of weighted vertex powers `V(x)|u(x)|^p` for `u ∈ E`. -/
theorem summable_vert (u : EnergySpace N V p hp hV) :
    Summable (fun x : LatticeVertex N ↦ V x * |u x| ^ p) := u.mem_energy'.2

/-- Injectivity of the underlying function projection `EnergySpace.toFun`. -/
theorem toFun_injective : Function.Injective (EnergySpace.toFun (N := N) (V := V) (p := p)
    (hp := hp) (hV := hV)) := fun _ _ h ↦ EnergySpace.ext h

/-- Zero element of `EnergySpace`. -/
instance instZero : Zero (EnergySpace N V p hp hV) where
  zero := ⟨0, by simp [memEnergySpace_def, Real.zero_rpow (pos_of_one_le hp).ne', summable_zero]⟩

/-- Underlying function of `(0 : EnergySpace ...)`. -/
theorem coe_zero : ((0 : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = 0 := by rfl
@[simp] theorem zero_apply (x : LatticeVertex N) : (0 : EnergySpace N V p hp hV) x = 0 := by rfl

/-- Pointwise addition on `EnergySpace`. -/
instance instAdd : Add (EnergySpace N V p hp hV) where
  add u v := ⟨⇑u + ⇑v, by
    rw [memEnergySpace_iff_memℓp_coords hp hV]
    have hu := (memEnergySpace_iff_memℓp_coords hp hV ⇑u).1 u.mem_energy'
    have hv := (memEnergySpace_iff_memℓp_coords hp hV ⇑v).1 v.mem_energy'
    have he : edgeCoordFun p (⇑u + ⇑v) = edgeCoordFun p ⇑u + edgeCoordFun p ⇑v := by
      ext e; simp [edgeCoordFun]; ring
    have hx : vertCoordFun V p (⇑u + ⇑v) = vertCoordFun V p ⇑u + vertCoordFun V p ⇑v := by
      ext x; simp [vertCoordFun]; ring
    exact ⟨he ▸ hu.1.add hv.1, hx ▸ hu.2.add hv.2⟩⟩

/-- Underlying function of `u + v` in `EnergySpace`. -/
theorem coe_add (u v : EnergySpace N V p hp hV) :
    ((u + v : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = u + v := by rfl
@[simp] theorem add_apply (u v : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (u + v) x = u x + v x := by rfl

/-- Pointwise negation on `EnergySpace`. -/
instance instNeg : Neg (EnergySpace N V p hp hV) where
  neg u := ⟨-⇑u, by
    rw [memEnergySpace_iff_memℓp_coords hp hV]
    have hu := (memEnergySpace_iff_memℓp_coords hp hV ⇑u).1 u.mem_energy'
    have he : edgeCoordFun p (-⇑u) = -edgeCoordFun p ⇑u := by ext e; simp [edgeCoordFun]; ring
    have hx : vertCoordFun V p (-⇑u) = -vertCoordFun V p ⇑u := by ext x; simp [vertCoordFun]
    exact ⟨he ▸ hu.1.neg, hx ▸ hu.2.neg⟩⟩

/-- Underlying function of `-u` in `EnergySpace`. -/
theorem coe_neg (u : EnergySpace N V p hp hV) :
    ((-u : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = -u := by rfl
@[simp] theorem neg_apply (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (-u) x = -u x := by rfl

/-- Pointwise subtraction on `EnergySpace`. -/
instance instSub : Sub (EnergySpace N V p hp hV) where
  sub u v := ⟨⇑u - ⇑v, by have h := (u + -v).mem_energy'; rwa [sub_eq_add_neg]⟩

/-- Underlying function of `u - v` in `EnergySpace`. -/
theorem coe_sub (u v : EnergySpace N V p hp hV) :
    ((u - v : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = u - v := by rfl
@[simp] theorem sub_apply (u v : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (u - v) x = u x - v x := by rfl

/-- Pointwise real scalar multiplication on `EnergySpace`. -/
instance instSMulReal : SMul ℝ (EnergySpace N V p hp hV) where
  smul c u := ⟨c • ⇑u, by
    rw [memEnergySpace_iff_memℓp_coords hp hV]
    have hu := (memEnergySpace_iff_memℓp_coords hp hV ⇑u).1 u.mem_energy'
    have he : edgeCoordFun p (c • ⇑u) = c • edgeCoordFun p ⇑u := by
      ext e; simp [edgeCoordFun]; ring
    have hx : vertCoordFun V p (c • ⇑u) = c • vertCoordFun V p ⇑u := by
      ext x; simp [vertCoordFun]; ring
    exact ⟨he ▸ hu.1.const_smul c, hx ▸ hu.2.const_smul c⟩⟩

/-- Underlying function of `c • u` in `EnergySpace`. -/
theorem coe_smul (c : ℝ) (u : EnergySpace N V p hp hV) :
    ((c • u : EnergySpace N V p hp hV) : LatticeVertex N → ℝ) = c • ⇑u := by rfl
@[simp] theorem smul_apply (c : ℝ) (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (c • u) x = c * u x := by rfl

/-- Natural-number scalar multiplication on `EnergySpace`. -/
instance instSMulNat : SMul ℕ (EnergySpace N V p hp hV) where
  smul n u := ⟨n • ⇑u, by
    have h : MemEnergySpace N V p ((n : ℝ) • ⇑u) := ((n : ℝ) • u).mem_energy'
    rwa [show (n : ℝ) • ⇑u = n • ⇑u by ext x; simp [nsmul_eq_mul]] at h⟩

/-- Integer scalar multiplication on `EnergySpace`. -/
instance instSMulInt : SMul ℤ (EnergySpace N V p hp hV) where
  smul n u := ⟨n • ⇑u, by
    have h : MemEnergySpace N V p ((n : ℝ) • ⇑u) := ((n : ℝ) • u).mem_energy'
    rwa [show (n : ℝ) • ⇑u = n • ⇑u by ext x; simp [zsmul_eq_mul]] at h⟩

/-- Additive commutative group structure on `EnergySpace`. -/
instance instAddCommGroup : AddCommGroup (EnergySpace N V p hp hV) :=
  Function.Injective.addCommGroup EnergySpace.toFun toFun_injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector space structure on `EnergySpace`. -/
instance instModuleReal : Module ℝ (EnergySpace N V p hp hV) :=
  Function.Injective.module ℝ
    { toFun := EnergySpace.toFun, map_add' := fun _ _ ↦ rfl, map_zero' := rfl }
    toFun_injective (fun _ _ ↦ rfl)

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → EnergySpace N V p hp hV)
    (x : LatticeVertex N) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

end EnergySpace

end EnergySpaceDef

section NormedStructure

variable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p} {hV : ∀ x, 0 < V x}

/-- Edge-difference coordinate map from $E$ to $\ell^p(\mathbb{E})$. -/
noncomputable def energyEdgeCoord (u : EnergySpace N V p hp hV) : lpReal (LatticeEdge N) p :=
  ⟨edgeCoordFun p u, by exact ((memEnergySpace_iff_memℓp_coords hp hV u).1 u.mem_energy').1⟩

@[simp] theorem energyEdgeCoord_apply (u : EnergySpace N V p hp hV) (e : LatticeEdge N) :
    energyEdgeCoord u e = (2 : ℝ)⁻¹ ^ (1 / p) * (u e.1.2 - u e.1.1) := by rfl

/-- Weighted vertex coordinate map from $E$ to $\ell^p(\mathbb{V})$. -/
noncomputable def energyVertCoord (u : EnergySpace N V p hp hV) : lpReal (LatticeVertex N) p :=
  ⟨vertCoordFun V p u, by exact ((memEnergySpace_iff_memℓp_coords hp hV u).1 u.mem_energy').2⟩

@[simp] theorem energyVertCoord_apply (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    energyVertCoord u x = (V x) ^ (1 / p) * u x := by rfl

/-- Isometric linear embedding of $E$ into the $\ell^p$ product
$\ell^p(\mathbb{E}) \times \ell^p(\mathbb{V})$. -/
noncomputable def energyToLpProd :
    EnergySpace N V p hp hV →ₗ[ℝ]
      WithLp (ENNReal.ofReal p) (lpReal (LatticeEdge N) p × lpReal (LatticeVertex N) p) where
  toFun u := WithLp.toLp (ENNReal.ofReal p) (energyEdgeCoord u, energyVertCoord u)
  map_add' u v := by apply (WithLp.equiv (ENNReal.ofReal p) _).injective; ext i <;> simp <;> ring
  map_smul' c u := by apply (WithLp.equiv (ENNReal.ofReal p) _).injective; ext i <;> simp <;> ring

@[simp] theorem energyToLpProd_fst (u : EnergySpace N V p hp hV) :
    (energyToLpProd u).fst = energyEdgeCoord u := by rfl
@[simp] theorem energyToLpProd_snd (u : EnergySpace N V p hp hV) :
    (energyToLpProd u).snd = energyVertCoord u := by rfl

/-- Injectivity of the canonical embedding `energyToLpProd : E →ₗ[ℝ] ℓ^p(E) × ℓ^p(V)`. -/
theorem energyToLpProd_injective :
    Function.Injective (energyToLpProd (N := N) (V := V) (p := p) (hp := hp) (hV := hV)) := by
  intro u v huv
  have hsnd : energyVertCoord u = energyVertCoord v := congrArg WithLp.snd huv
  ext x
  have hx := congrArg (fun f : lpReal (LatticeVertex N) p ↦ f x) hsnd
  simp only [energyVertCoord_apply] at hx
  exact mul_left_cancel₀ (Real.rpow_pos_of_pos (hV x) (1 / p)).ne' hx

/-- Induced normed additive commutative group structure on `EnergySpace`. -/
noncomputable instance instNormedAddCommGroupEnergySpace :
    NormedAddCommGroup (EnergySpace N V p hp hV) :=
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  NormedAddCommGroup.induced (EnergySpace N V p hp hV)
    (WithLp (ENNReal.ofReal p) (lpReal (LatticeEdge N) p × lpReal (LatticeVertex N) p))
    energyToLpProd energyToLpProd_injective

/-- Unfolding formula relating the norm on `EnergySpace` to `energyToLpProd`. -/
theorem energySpace_norm_def (u : EnergySpace N V p hp hV) : ‖u‖ = ‖energyToLpProd u‖ := by rfl

/-- Real normed space structure on `EnergySpace`. -/
noncomputable instance instNormedSpaceEnergySpace :
    NormedSpace ℝ (EnergySpace N V p hp hV) where
  norm_smul_le c u := by
    let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    rw [energySpace_norm_def, energySpace_norm_def, energyToLpProd.map_smul c u]
    exact norm_smul_le c (energyToLpProd u)

/-- Exact $p$-th power of the $\ell^p(\mathbb{E})$ norm of the edge coordinate `energyEdgeCoord u`.
-/
theorem energySpace_edgeCoord_norm_rpow (u : EnergySpace N V p hp hV) :
    ‖energyEdgeCoord u‖ ^ p = (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p := by
  have h := lp.norm_rpow_eq_tsum (toReal_ofReal_pos hp) (energyEdgeCoord u)
  rw [toReal_ofReal_of_one_le hp] at h
  rw [h, ← tsum_mul_left]
  exact tsum_congr fun e ↦ by
    have he := edgeCoordFun_norm_rpow hp u e; rwa [toReal_ofReal_of_one_le hp] at he

/-- Exact $p$-th power of the $\ell^p(\mathbb{V})$ norm of the vertex coordinate
`energyVertCoord u`. -/
theorem energySpace_vertCoord_norm_rpow (u : EnergySpace N V p hp hV) :
    ‖energyVertCoord u‖ ^ p = ∑' x : LatticeVertex N, V x * |u x| ^ p := by
  have h := lp.norm_rpow_eq_tsum (toReal_ofReal_pos hp) (energyVertCoord u)
  rw [toReal_ofReal_of_one_le hp] at h; rw [h]
  exact tsum_congr fun x ↦ by
    have hx := vertCoordFun_norm_rpow hp hV u x; rwa [toReal_ofReal_of_one_le hp] at hx

/-- The $p$-th power of the energy norm on $E$. -/
theorem energySpace_norm_rpow (u : EnergySpace N V p hp hV) :
    ‖u‖ ^ p = (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p +
      ∑' x : LatticeVertex N, V x * |u x| ^ p := by
  have hp_pos : 0 < p := pos_of_one_le hp
  have hprod := WithLp.prod_norm_eq_add (toReal_ofReal_pos hp) (energyToLpProd u)
  rw [toReal_ofReal_of_one_le hp, energyToLpProd_fst, energyToLpProd_snd] at hprod
  have hnn : 0 ≤ ‖energyEdgeCoord u‖ ^ p + ‖energyVertCoord u‖ ^ p :=
    add_nonneg (Real.rpow_nonneg (lp.norm_nonneg' _) _) (Real.rpow_nonneg (lp.norm_nonneg' _) _)
  rw [energySpace_norm_def, hprod, ← Real.rpow_mul hnn, one_div_mul_cancel hp_pos.ne',
    Real.rpow_one, energySpace_edgeCoord_norm_rpow, energySpace_vertCoord_norm_rpow]

/-- Explicit formula for the norm on $E$. -/
theorem energySpace_norm_eq (u : EnergySpace N V p hp hV) :
    ‖u‖ = ((1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p +
      ∑' x : LatticeVertex N, V x * |u x| ^ p) ^ (1 / p) := by
  have hp_pos : 0 < p := pos_of_one_le hp
  calc ‖u‖ = (‖u‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = _ := by rw [energySpace_norm_rpow]

/-- Upper bound on the $p$-Dirichlet edge sum by `‖u‖ ^ p`. -/
theorem energySpace_edge_tsum_le_norm_rpow (u : EnergySpace N V p hp hV) :
    (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p ≤ ‖u‖ ^ p := by
  rw [energySpace_norm_rpow]
  exact le_add_of_nonneg_right (tsum_nonneg fun x ↦ mul_nonneg (hV x).le (by positivity))

/-- Upper bound on the potential-weighted vertex sum by `‖u‖ ^ p`. -/
theorem energySpace_vert_tsum_le_norm_rpow (u : EnergySpace N V p hp hV) :
    ∑' x : LatticeVertex N, V x * |u x| ^ p ≤ ‖u‖ ^ p := by
  rw [energySpace_norm_rpow]
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity))

/-- Completeness of the energy space $E$. -/
noncomputable instance instCompleteSpaceEnergySpace : CompleteSpace (EnergySpace N V p hp hV) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hiso : Isometry
      (energyToLpProd (N := N) (V := V) (p := p) (hp := hp) (hV := hV)) :=
    AddMonoidHomClass.isometry_of_norm energyToLpProd fun _ ↦ rfl
  obtain ⟨lim, hlim⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  have hlim_fst : Tendsto (fun n ↦ energyEdgeCoord (u n)) atTop (𝓝 lim.fst) :=
    (WithLp.prod_continuous_ofLp _ _ _).fst.continuousAt.tendsto.comp hlim
  have hlim_snd : Tendsto (fun n ↦ energyVertCoord (u n)) atTop (𝓝 lim.snd) :=
    (WithLp.prod_continuous_ofLp _ _ _).snd.continuousAt.tendsto.comp hlim
  let w : LatticeVertex N → ℝ := fun x ↦ (V x) ^ (-(1 / p)) * lim.snd x
  have hw_pt : ∀ x : LatticeVertex N, Tendsto (fun n ↦ u n x) atTop (𝓝 (w x)) := fun x ↦ by
    have hcoord : Tendsto (fun n ↦ energyVertCoord (u n) x) atTop (𝓝 (lim.snd x)) :=
      ((lp.uniformContinuous_coe (p := ENNReal.ofReal p)).continuous.continuousAt.tendsto.comp
        hlim_snd).apply_nhds x
    have hpow : (V x) ^ (-(1 / p)) * (V x) ^ (1 / p) = 1 := by
      rw [← Real.rpow_add (hV x), neg_add_cancel, Real.rpow_zero]
    have heq : (fun n ↦ (V x) ^ (-(1 / p)) * energyVertCoord (u n) x) = fun n ↦ u n x := by
      ext n; rw [energyVertCoord_apply, ← mul_assoc, hpow, one_mul]
    rw [← heq]; exact hcoord.const_mul ((V x) ^ (-(1 / p)))
  have hw_vert : vertCoordFun V p w = ⇑lim.snd := by
    ext x
    have hpow : (V x) ^ (1 / p) * (V x) ^ (-(1 / p)) = 1 := by
      rw [← Real.rpow_add (hV x), add_neg_cancel, Real.rpow_zero]
    dsimp [vertCoordFun, w]; rw [← mul_assoc, hpow, one_mul]
  have hw_edge : edgeCoordFun p w = ⇑lim.fst := by
    ext e
    have h1 : Tendsto (fun n ↦ energyEdgeCoord (u n) e) atTop (𝓝 (lim.fst e)) :=
      ((lp.uniformContinuous_coe (p := ENNReal.ofReal p)).continuous.continuousAt.tendsto.comp
        hlim_fst).apply_nhds e
    have h2 : Tendsto (fun n ↦ energyEdgeCoord (u n) e) atTop (𝓝 (edgeCoordFun p w e)) := by
      simpa [edgeCoordFun] using ((hw_pt e.1.2).sub (hw_pt e.1.1)).const_mul ((2 : ℝ)⁻¹ ^ (1 / p))
    exact tendsto_nhds_unique h2 h1
  let wE : EnergySpace N V p hp hV := ⟨w, by
    rw [memEnergySpace_iff_memℓp_coords hp hV, hw_edge, hw_vert]
    exact ⟨lp.memℓp lim.fst, lp.memℓp lim.snd⟩⟩
  have hwE_prod : energyToLpProd wE = lim := by
    apply (WithLp.equiv (ENNReal.ofReal p) _).injective
    exact Prod.ext (Subtype.ext hw_edge) (Subtype.ext hw_vert)
  refine ⟨wE, ?_⟩
  rw [hiso.isUniformInducing.isInducing.tendsto_nhds_iff, hwE_prod]; exact hlim

end NormedStructure

section Lem2_1

private lemma summable_edge_fst_of_summable {N : ℕ} {g : LatticeVertex N → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Summable g) :
    Summable (fun e : LatticeEdge N ↦ g e.1.1) ∧
      ∑' e : LatticeEdge N, g e.1.1 = (2 * N : ℝ) * ∑' x, g x := by
  have hprod : Summable (fun q : LatticeVertex N × (Fin N × Bool) ↦ g q.1) := by
    rw [summable_prod_of_nonneg (fun q ↦ hg_nonneg q.1)]
    refine ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm] using hg.mul_left ((2 * N : ℕ) : ℝ)
  refine ⟨(edgeEquiv.symm.summable_iff).1 hprod, ?_⟩
  rw [← edgeEquiv.symm.tsum_eq]
  have h1 : (fun q : LatticeVertex N × (Fin N × Bool) ↦ g (edgeEquiv.symm q).1.1) =
      fun q ↦ g q.1 := rfl
  rw [h1, hprod.tsum_prod]
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [tsum_mul_left, mul_comm (N : ℝ) 2]

private lemma summable_edge_snd_of_summable {N : ℕ} {g : LatticeVertex N → ℝ}
    (hg_nonneg : ∀ x, 0 ≤ g x) (hg : Summable g) :
    Summable (fun e : LatticeEdge N ↦ g e.1.2) ∧
      ∑' e : LatticeEdge N, g e.1.2 = (2 * N : ℝ) * ∑' x, g x := by
  obtain ⟨hsum, htsum⟩ := summable_edge_fst_of_summable hg_nonneg hg
  exact ⟨(edgeSwap.summable_iff).1 hsum, htsum ▸ edgeSwap.tsum_eq (fun e ↦ g e.1.1)⟩

private lemma abs_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |a - b| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
  have h1 : |a - b| ^ p ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [sub_eq_add_neg] using abs_add_le a (-b)) (zero_le_one.trans hp)
  let f : Fin 2 → ℝ := ![|a|, |b|]
  have h2 : (|a| + |b|) ^ p ≤ (2 : ℝ) ^ (p - 1) * (|a| ^ p + |b| ^ p) := by
    simpa [f, Fin.sum_univ_two] using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp
      (fun i _ ↦ by fin_cases i <;> exact abs_nonneg _) (f := f)
  exact h1.trans h2

/-- Summability of edge differences from $\ell^p$ summability on vertices. -/
theorem summable_edge_abs_rpow_of_summable_vert {N : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {u : LatticeVertex N → ℝ} (hu : Summable (fun x : LatticeVertex N ↦ |u x| ^ p)) :
    Summable (fun e : LatticeEdge N ↦ |u e.1.2 - u e.1.1| ^ p) := by
  obtain ⟨h2, _⟩ := summable_edge_snd_of_summable (fun _ ↦ by positivity) hu
  obtain ⟨h1, _⟩ := summable_edge_fst_of_summable (fun _ ↦ by positivity) hu
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun e ↦ abs_sub_rpow_le hp (u e.1.2) (u e.1.1)) ((h2.add h1).mul_left _)

/-- Bound on the $p$-Dirichlet functional in terms of the $\ell^p$ sum. -/
theorem pDirichletEnergy_le_mul_lp {N : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : LatticeVertex N → ℝ}
    (hu : Summable (fun x : LatticeVertex N ↦ |u x| ^ p)) :
    pDirichletEnergy N p u ≤ (2 : ℝ) ^ (p - 1) * (2 * N) * ∑' x : LatticeVertex N, |u x| ^ p := by
  obtain ⟨h2, ht2⟩ := summable_edge_snd_of_summable (fun _ ↦ by positivity) hu
  obtain ⟨h1, ht1⟩ := summable_edge_fst_of_summable (fun _ ↦ by positivity) hu
  have hle : ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p ≤
      ∑' e : LatticeEdge N, (2 : ℝ) ^ (p - 1) * (|u e.1.2| ^ p + |u e.1.1| ^ p) :=
    (summable_edge_abs_rpow_of_summable_vert hp hu).tsum_le_tsum
      (fun e ↦ abs_sub_rpow_le hp (u e.1.2) (u e.1.1)) ((h2.add h1).mul_left _)
  rw [tsum_mul_left, h2.tsum_add h1, ht2, ht1] at hle; rw [pDirichletEnergy_def]
  calc (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p
      ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (p - 1) *
          ((2 * N : ℝ) * ∑' x, |u x| ^ p + (2 * N : ℝ) * ∑' x, |u x| ^ p)) := by gcongr
    _ = (2 : ℝ) ^ (p - 1) * (2 * N) * ∑' x : LatticeVertex N, |u x| ^ p := by ring

/-- Equivalent form of `pDirichletEnergy_le_mul_lp` with factor `2 ^ p * N`. -/
theorem pDirichletEnergy_le_two_pow_mul_lp {N : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : LatticeVertex N → ℝ}
    (hu : Summable (fun x : LatticeVertex N ↦ |u x| ^ p)) :
    pDirichletEnergy N p u ≤ (2 : ℝ) ^ p * N * ∑' x : LatticeVertex N, |u x| ^ p := by
  have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
    calc (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ ((p - 1) + 1) := (Real.rpow_add two_pos _ _).symm
      _ = (2 : ℝ) ^ p := by ring_nf
  calc pDirichletEnergy N p u
      ≤ (2 : ℝ) ^ (p - 1) * (2 * N) * ∑' x, |u x| ^ p := pDirichletEnergy_le_mul_lp hp hu
    _ = ((2 : ℝ) ^ (p - 1) * 2) * N * ∑' x, |u x| ^ p := by ring
    _ = (2 : ℝ) ^ p * N * ∑' x, |u x| ^ p := by rw [h2p]

private lemma summable_abs_rpow_of_lb {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {V₁ : ℝ}
    (hV₁ : 0 < V₁) (hV_lb : ∀ x, V₁ ≤ V x) {u : LatticeVertex N → ℝ}
    (hv : Summable (fun x ↦ V x * |u x| ^ p)) : Summable (fun x ↦ |u x| ^ p) := by
  have hV1_sum : Summable (fun x ↦ V₁ * |u x| ^ p) := hv.of_nonneg_of_le
    (fun _ ↦ mul_nonneg hV₁.le (by positivity))
    fun x ↦ mul_le_mul_of_nonneg_right (hV_lb x) (by positivity)
  simpa [hV₁.ne'] using hV1_sum.mul_left V₁⁻¹

/-- Equivalence of $W^{1,p}(\mathbb{V})$ and $\ell^p(\mathbb{V})$ membership. -/
theorem memW1p_iff_memℓp {N : ℕ} {p : ℝ} (hp : 1 ≤ p) {u : LatticeVertex N → ℝ} :
    MemW1p N p u ↔ Memℓp u (ENNReal.ofReal p) := by
  rw [MemW1p, memEnergySpace_def, memℓp_gen_iff (toReal_ofReal_pos hp)]
  simp only [toReal_ofReal_of_one_le hp, Real.norm_eq_abs, one_mul]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨summable_edge_abs_rpow_of_summable_vert hp h, h⟩⟩

/-- Equivalence of energy-space membership and $\ell^p(\mathbb{V})$ membership under
$0 < V_1 \le V(x) \le V_2$. -/
theorem memEnergySpace_iff_memℓp {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} (hp : 1 ≤ p)
    {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x ∧ V x ≤ V₂)
    {u : LatticeVertex N → ℝ} :
    MemEnergySpace N V p u ↔ Memℓp u (ENNReal.ofReal p) := by
  rw [memEnergySpace_def, memℓp_gen_iff (toReal_ofReal_pos hp)]
  simp only [toReal_ofReal_of_one_le hp, Real.norm_eq_abs]
  refine ⟨fun ⟨_, hv⟩ ↦ summable_abs_rpow_of_lb hV₁ (fun x ↦ (hVb x).1) hv, fun hu ↦
    ⟨summable_edge_abs_rpow_of_summable_vert hp hu, (hu.mul_left V₂).of_nonneg_of_le
      (fun x ↦ mul_nonneg (hV₁.trans_le (hVb x).1).le (by positivity))
      fun x ↦ mul_le_mul_of_nonneg_right (hVb x).2 (by positivity)⟩⟩

private lemma lem2_1_nu_ineq {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂)
    (u : EnergySpace N V p hp hV) (uW : W1pSpace N p hp) (huW : ∀ x, uW x = u x) :
    min (V₁ ^ (1 / p)) 1 * ‖uW‖ ≤ ‖u‖ ∧ ‖u‖ ≤ max (V₂ ^ (1 / p)) 1 * ‖uW‖ := by
  have hp0 : 0 < p := pos_of_one_le hp
  have hV₂ : 0 < V₂ := hV₁.trans_le ((hVb 0).1.trans (hVb 0).2)
  set ν₁ := min (V₁ ^ (1 / p)) 1
  set ν₂ := max (V₂ ^ (1 / p)) 1
  have hν₁_pos : 0 < ν₁ := lt_min (Real.rpow_pos_of_pos hV₁ _) zero_lt_one
  have hν₂_pos : 0 < ν₂ := zero_lt_one.trans_le (le_max_right _ _)
  have hν₁_p : ν₁ ^ p ≤ V₁ ∧ ν₁ ^ p ≤ 1 := ⟨
    (Real.rpow_le_rpow hν₁_pos.le (min_le_left _ _) hp0.le).trans_eq
      (by rw [← Real.rpow_mul hV₁.le, one_div_mul_cancel hp0.ne', Real.rpow_one]),
    (Real.rpow_le_rpow hν₁_pos.le (min_le_right _ _) hp0.le).trans_eq (Real.one_rpow p)⟩
  have hν₂_p : V₂ ≤ ν₂ ^ p ∧ 1 ≤ ν₂ ^ p := ⟨
    (by rw [← Real.rpow_mul hV₂.le, one_div_mul_cancel hp0.ne', Real.rpow_one] :
      V₂ = (V₂ ^ (1 / p)) ^ p) ▸
      Real.rpow_le_rpow (Real.rpow_nonneg hV₂.le _) (le_max_left _ _) hp0.le,
    (Real.one_rpow p).symm ▸ Real.rpow_le_rpow zero_le_one (le_max_right _ _) hp0.le⟩
  have hW_rpow : ‖uW‖ ^ p =
      (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p + ∑' x, |u x| ^ p := by
    simp [energySpace_norm_rpow, huW]
  have hu_sum_x : Summable (fun x ↦ |u x| ^ p) :=
    summable_abs_rpow_of_lb hV₁ (fun x ↦ (hVb x).1) u.summable_vert
  have hedge_nn : 0 ≤ (1 / 2 : ℝ) * ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p :=
    mul_nonneg (by norm_num) (tsum_nonneg fun _ ↦ by positivity)
  have h1 : (ν₁ * ‖uW‖) ^ p ≤ ‖u‖ ^ p := by
    rw [Real.mul_rpow hν₁_pos.le (norm_nonneg uW), hW_rpow, energySpace_norm_rpow, mul_add]
    have hV_le : ∑' x, ν₁ ^ p * |u x| ^ p ≤ ∑' x, V x * |u x| ^ p :=
      (hu_sum_x.mul_left _).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_right (hν₁_p.1.trans (hVb x).1) (by positivity))
        u.summable_vert
    rw [tsum_mul_left] at hV_le; exact add_le_add (mul_le_of_le_one_left hedge_nn hν₁_p.2) hV_le
  have h2 : ‖u‖ ^ p ≤ (ν₂ * ‖uW‖) ^ p := by
    rw [Real.mul_rpow hν₂_pos.le (norm_nonneg uW), hW_rpow, energySpace_norm_rpow, mul_add]
    have hV_le : ∑' x, V x * |u x| ^ p ≤ ∑' x, ν₂ ^ p * |u x| ^ p :=
      u.summable_vert.tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_right ((hVb x).2.trans hν₂_p.1) (by positivity))
        (hu_sum_x.mul_left _)
    rw [tsum_mul_left] at hV_le; exact add_le_add (le_mul_of_one_le_left hedge_nn hν₂_p.2) hV_le
  exact ⟨(Real.rpow_le_rpow_iff (by positivity) (norm_nonneg u) hp0).1 h1,
    (Real.rpow_le_rpow_iff (norm_nonneg u) (by positivity) hp0).1 h2⟩

private lemma lem2_1_w1p_lp_ineq {N : ℕ} {p : ℝ} {hp : 1 ≤ p}
    (uW : W1pSpace N p hp) (uL : lpReal (LatticeVertex N) p) (huL : ∀ x, uL x = uW x) :
    ‖uL‖ ≤ ‖uW‖ ∧ ‖uW‖ ≤ (1 + (2 : ℝ) ^ p * N) ^ (1 / p) * ‖uL‖ := by
  have hp0 : 0 < p := pos_of_one_le hp
  have huL_rpow : ‖uL‖ ^ p = ∑' x : LatticeVertex N, |uW x| ^ p := by
    have h := lp.norm_rpow_eq_tsum (toReal_ofReal_pos hp) uL
    rw [toReal_ofReal_of_one_le hp] at h; exact h.trans (tsum_congr fun x ↦ by simp [huL])
  have huW_rpow : ‖uW‖ ^ p = pDirichletEnergy N p uW + ‖uL‖ ^ p := by
    rw [energySpace_norm_rpow, pDirichletEnergy_def, huL_rpow]; simp
  have hu_sum : Summable (fun x ↦ |uW x| ^ p) := by simpa using uW.summable_vert
  have h1 : ‖uL‖ ^ p ≤ ‖uW‖ ^ p := huW_rpow ▸ le_add_of_nonneg_left (pDirichletEnergy_nonneg N p uW)
  have h2 : ‖uW‖ ^ p ≤ ((1 + (2 : ℝ) ^ p * N) ^ (1 / p) * ‖uL‖) ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (lp.norm_nonneg' uL),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one, huW_rpow,
      add_mul, one_mul, add_comm]
    refine add_le_add_right ?_ _
    simpa [huL_rpow] using pDirichletEnergy_le_two_pow_mul_lp hp hu_sum
  exact ⟨(Real.rpow_le_rpow_iff (lp.norm_nonneg' uL) (norm_nonneg uW) hp0).1 h1,
    (Real.rpow_le_rpow_iff (norm_nonneg uW)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (lp.norm_nonneg' uL)) hp0).1 h2⟩

/-- Pointwise bound $|u(x)| \le V(x)^{-1/p} \|u\|$ on $E$ without requiring uniform bounds on $V$.
-/
theorem abs_apply_le_norm_of_pos {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    |u x| ≤ (V x) ^ (-(1 / p)) * ‖u‖ := by
  have hp0 : 0 < p := pos_of_one_le hp
  have hVx := hV x
  have h1 : V x * |u x| ^ p ≤ ‖u‖ ^ p :=
    (u.summable_vert.le_tsum x fun y _ ↦ mul_nonneg (hV y).le (by positivity)).trans
      (energySpace_vert_tsum_le_norm_rpow u)
  have h2 : |u x| ^ p ≤ (V x)⁻¹ * ‖u‖ ^ p := by rw [inv_mul_eq_div, le_div_iff₀' hVx]; exact h1
  have h3 : (V x)⁻¹ = ((V x) ^ (-(1 / p))) ^ p := by
    rw [← Real.rpow_mul hVx.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
  rw [h3, ← Real.mul_rpow (Real.rpow_nonneg hVx.le _) (norm_nonneg u)] at h2
  exact (Real.rpow_le_rpow_iff (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hVx.le _) (norm_nonneg u)) hp0).1 h2

/-- Pointwise bound $|u(x)| \le V_1^{-1/p} \|u\|$ when $0 < V_1 \le V(x)$. -/
theorem abs_apply_le_norm {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} {V₁ : ℝ} (hV₁ : 0 < V₁) (hV_lb : ∀ x, V₁ ≤ V x)
    (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    |u x| ≤ V₁ ^ (-(1 / p)) * ‖u‖ := by
  have hneg : -(1 / p) ≤ 0 := neg_nonpos.mpr (one_div_nonneg.mpr (zero_le_one.trans hp))
  exact (abs_apply_le_norm_of_pos u x).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hV₁ (hV_lb x) hneg) (norm_nonneg u))

/-- Explicit norm-equivalence inequalities relating $\ell^p(\mathbb{V})$, $W^{1,p}(\mathbb{V})$,
and $E$. -/
theorem lem2_1_norm_equiv {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂)
    (u : EnergySpace N V p hp hV) :
    let ν₁ := min (V₁ ^ (1 / p)) 1
    let ν₂ := max (V₂ ^ (1 / p)) 1
    let uW : W1pSpace N p hp := ⟨⇑u, (memW1p_iff_memℓp hp).2
      ((memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy')⟩
    let uL : lpReal (LatticeVertex N) p :=
      ⟨⇑u, (memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy'⟩
    ν₁ * ‖uW‖ ≤ ‖u‖ ∧ ‖u‖ ≤ ν₂ * ‖uW‖ ∧
      ‖uL‖ ≤ ‖uW‖ ∧ ‖uW‖ ≤ (1 + (2 : ℝ) ^ p * N) ^ (1 / p) * ‖uL‖ ∧
      V₁ ^ (1 / p) * ‖uL‖ ≤ ‖u‖ ∧
      ‖u‖ ≤ ν₂ * (1 + (2 : ℝ) ^ p * N) ^ (1 / p) * ‖uL‖ := by
  intro ν₁ ν₂ uW uL
  obtain ⟨hnu1, hnu2⟩ := lem2_1_nu_ineq hV₁ hVb u uW (fun _ ↦ rfl)
  obtain ⟨hL1, hL2⟩ := lem2_1_w1p_lp_ineq uW uL (fun _ ↦ rfl)
  have hp0 : 0 < p := pos_of_one_le hp
  have hV1_le : (V₁ ^ (1 / p) * ‖uL‖) ^ p ≤ ‖u‖ ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg hV₁.le _) (lp.norm_nonneg' uL),
      ← Real.rpow_mul hV₁.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hL_rpow : ‖uL‖ ^ p = ∑' x, |u x| ^ p := by
      have h := lp.norm_rpow_eq_tsum (toReal_ofReal_pos hp) uL
      rw [toReal_ofReal_of_one_le hp] at h; exact h.trans (tsum_congr fun x ↦ by simp [uL])
    have hu_sum : Summable (fun x ↦ |u x| ^ p) :=
      summable_abs_rpow_of_lb hV₁ (fun x ↦ (hVb x).1) u.summable_vert
    rw [hL_rpow, ← tsum_mul_left]
    exact ((hu_sum.mul_left V₁).tsum_le_tsum
      (fun x ↦ mul_le_mul_of_nonneg_right (hVb x).1 (by positivity))
      u.summable_vert).trans (energySpace_vert_tsum_le_norm_rpow u)
  have hV1_norm : V₁ ^ (1 / p) * ‖uL‖ ≤ ‖u‖ := (Real.rpow_le_rpow_iff
    (mul_nonneg (Real.rpow_nonneg hV₁.le _) (lp.norm_nonneg' uL)) (norm_nonneg u) hp0).1 hV1_le
  have h_upper : ‖u‖ ≤ ν₂ * (1 + (2 : ℝ) ^ p * N) ^ (1 / p) * ‖uL‖ := hnu2.trans
    ((mul_le_mul_of_nonneg_left hL2 (zero_le_one.trans (le_max_right _ _))).trans_eq (by ring))
  exact ⟨hnu1, hnu2, hL1, hL2, hV1_norm, h_upper⟩

/-- Upper bound on the $\ell^p$ norm by a multiple of the energy norm. -/
theorem lp_norm_le_mul_energy_norm {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂)
    (u : EnergySpace N V p hp hV) :
    ‖(⟨⇑u, (memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy'⟩ :
      lpReal (LatticeVertex N) p)‖ ≤ V₁ ^ (-(1 / p)) * ‖u‖ := by
  have h := (lem2_1_norm_equiv hV₁ hVb u).2.2.2.2.1
  have hpow : V₁ ^ (-(1 / p)) * V₁ ^ (1 / p) = 1 := by
    rw [← Real.rpow_add hV₁, neg_add_cancel, Real.rpow_zero]
  calc ‖(⟨⇑u, (memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy'⟩ :
        lpReal (LatticeVertex N) p)‖
      = V₁ ^ (-(1 / p)) * (V₁ ^ (1 / p) * _) := by rw [← mul_assoc, hpow, one_mul]
    _ ≤ V₁ ^ (-(1 / p)) * ‖u‖ := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hV₁.le _)

/-- Topological linear equivalence between $\ell^p(\mathbb{V})$ and $E$. -/
noncomputable def lpEquivEnergySpace (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] {V₁ V₂ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂) :
    lpReal (LatticeVertex N) p ≃L[ℝ] EnergySpace N V p hp hV :=
  let toLin : lpReal (LatticeVertex N) p ≃ₗ[ℝ] EnergySpace N V p hp hV :=
    { toFun := fun f ↦ ⟨⇑f, by exact (memEnergySpace_iff_memℓp hp hV₁ hVb).2 (lp.memℓp f)⟩
      invFun := fun u ↦ ⟨⇑u, by exact (memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy'⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  { toLin with
    continuous_toFun := (toLin.toLinearMap.mkContinuous
      (max (V₂ ^ (1 / p)) 1 * (1 + (2 : ℝ) ^ p * N) ^ (1 / p)) fun f ↦
        (lem2_1_norm_equiv hV₁ hVb (toLin f)).2.2.2.2.2).continuous
    continuous_invFun := (toLin.symm.toLinearMap.mkContinuous (V₁ ^ (-(1 / p))) fun u ↦
      lp_norm_le_mul_energy_norm hV₁ hVb u).continuous }

@[simp] theorem lpEquivEnergySpace_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] {V₁ V₂ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂) (f : lpReal (LatticeVertex N) p) (x : LatticeVertex N) :
    lpEquivEnergySpace N V p hp hV hV₁ hVb f x = f x := by rfl
@[simp] theorem lpEquivEnergySpace_symm_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) [Fact (1 ≤ ENNReal.ofReal p)] {V₁ V₂ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂) (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (lpEquivEnergySpace N V p hp hV hV₁ hVb).symm u x = u x := by rfl

/-- Topological linear equivalence between $\ell^p(\mathbb{V})$ and $W^{1,p}(\mathbb{V})$. -/
noncomputable def lpEquivW1pSpace (N : ℕ) (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] :
    lpReal (LatticeVertex N) p ≃L[ℝ] W1pSpace N p hp :=
  lpEquivEnergySpace N (fun _ ↦ 1) p hp (fun _ ↦ zero_lt_one) zero_lt_one
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)

@[simp] theorem lpEquivW1pSpace_apply (N : ℕ) (p : ℝ) (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : lpReal (LatticeVertex N) p) (x : LatticeVertex N) :
    lpEquivW1pSpace N p hp f x = f x := by rfl
@[simp] theorem lpEquivW1pSpace_symm_apply (N : ℕ) (p : ℝ) (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : W1pSpace N p hp) (x : LatticeVertex N) :
    (lpEquivW1pSpace N p hp).symm u x = u x := by rfl

/-- Topological linear equivalence between $W^{1,p}(\mathbb{V})$ and $E$. -/
noncomputable def w1pEquivEnergySpace (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂) :
    W1pSpace N p hp ≃L[ℝ] EnergySpace N V p hp hV :=
  let toLin : W1pSpace N p hp ≃ₗ[ℝ] EnergySpace N V p hp hV :=
    { toFun := fun uW ↦ ⟨⇑uW, by
        exact (memEnergySpace_iff_memℓp hp hV₁ hVb).2 ((memW1p_iff_memℓp hp).1 uW.mem_energy')⟩
      invFun := fun u ↦ ⟨⇑u, by
        exact (memW1p_iff_memℓp hp).2 ((memEnergySpace_iff_memℓp hp hV₁ hVb).1 u.mem_energy')⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let ν₁ := min (V₁ ^ (1 / p)) 1
  { toLin with
    continuous_toFun := (toLin.toLinearMap.mkContinuous (max (V₂ ^ (1 / p)) 1) fun uW ↦
      (lem2_1_norm_equiv hV₁ hVb (toLin uW)).2.1).continuous
    continuous_invFun := (toLin.symm.toLinearMap.mkContinuous ν₁⁻¹ fun u ↦ by
      have hν₁ : 0 < ν₁ := lt_min (Real.rpow_pos_of_pos hV₁ _) zero_lt_one
      calc ‖toLin.symm u‖ = ν₁⁻¹ * (ν₁ * ‖toLin.symm u‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hν₁.ne', one_mul]
        _ ≤ ν₁⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left
            (lem2_1_norm_equiv hV₁ hVb u).1 (inv_nonneg.mpr hν₁.le)).continuous }

@[simp] theorem w1pEquivEnergySpace_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂)
    (uW : W1pSpace N p hp) (x : LatticeVertex N) :
    w1pEquivEnergySpace N V p hp hV hV₁ hVb uW x = uW x := by rfl
@[simp] theorem w1pEquivEnergySpace_symm_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ)
    (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) {V₁ V₂ : ℝ} (hV₁ : 0 < V₁) (hVb : ∀ x, V₁ ≤ V x ∧ V x ≤ V₂)
    (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (w1pEquivEnergySpace N V p hp hV hV₁ hVb).symm u x = u x := by rfl

end Lem2_1

section Reflexive

/-- Reflexivity of $E$ for $1 < p$ when the potential satisfies $0 < V_1 \le V(x) \le V_2$. -/
theorem energySpace_reflexive_of_bdd {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    (hp₁ : 1 < p) {hV : ∀ x, 0 < V x} {V₁ V₂ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x ∧ V x ≤ V₂) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (EnergySpace N V p hp hV)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have h1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).mpr hp₁
  exact (ContinuousLinearEquiv.surjective_inclusionInDoubleDual_iff
    (lpEquivEnergySpace N V p hp hV hV₁ hVb)).1
    (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := LatticeVertex N)
      (p := ENNReal.ofReal p) h1 ENNReal.ofReal_ne_top)

/-- Reflexivity of $E$ for $1 < p$ and a positive $T$-periodic potential $V$. -/
theorem energySpace_reflexive {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    (hp₁ : 1 < p) (hT : 0 < T) (hper : IsTPeriodic N T V) (hV : ∀ x, 0 < V x) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (EnergySpace N V p hp hV)) := by
  obtain ⟨V₁, V₂, hV₁, hVb⟩ := exists_bounds_of_isTPeriodic_pos hT hper hV
  exact energySpace_reflexive_of_bdd hp₁ hV₁ hVb

end Reflexive

section IntegrationByParts

private noncomputable def outEdges {N : ℕ} (x : LatticeVertex N) : Finset (LatticeEdge N) :=
  Finset.univ.map ⟨fun q : Fin N × Bool ↦ edgeEquiv.symm (x, q),
    fun _ _ h ↦ (Prod.ext_iff.mp (edgeEquiv.symm.injective h)).2⟩

private lemma mem_outEdges_iff {N : ℕ} (x : LatticeVertex N) (e : LatticeEdge N) :
    e ∈ outEdges x ↔ e.1.1 = x := by
  simp only [outEdges, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨by rintro ⟨q, rfl⟩; rfl, fun hx ↦ ⟨(edgeEquiv e).2, ?_⟩⟩
  have h1 : (x, (edgeEquiv e).2) = edgeEquiv e := Prod.ext hx.symm rfl
  change edgeEquiv.symm (x, (edgeEquiv e).2) = e; rw [h1, edgeEquiv.symm_apply_apply]

private lemma outEdges_disjoint {N : ℕ} {x y : LatticeVertex N} (h : x ≠ y) :
    Disjoint (outEdges x) (outEdges y) :=
  Finset.disjoint_left.2 fun _ hx hy ↦
    h (((mem_outEdges_iff x _).1 hx).symm.trans ((mem_outEdges_iff y _).1 hy))

/-- Finite set of ordered edges having at least one endpoint in `S`. -/
noncomputable def edgeSupport (N : ℕ) (S : Finset (LatticeVertex N)) : Finset (LatticeEdge N) :=
  S.biUnion fun x ↦ outEdges x ∪ (outEdges x).map edgeSwap.toEmbedding

theorem mem_edgeSupport_iff {N : ℕ} {S : Finset (LatticeVertex N)} {e : LatticeEdge N} :
    e ∈ edgeSupport N S ↔ e.1.1 ∈ S ∨ e.1.2 ∈ S := by
  simp only [edgeSupport, Finset.mem_biUnion, Finset.mem_union, Finset.mem_map,
    Equiv.toEmbedding_apply, mem_outEdges_iff]
  constructor
  · rintro ⟨x, hxS, h1 | ⟨e', he', rfl⟩⟩
    · exact Or.inl (h1 ▸ hxS)
    · rw [edgeSwap_snd, he']; exact Or.inr hxS
  · rintro (h1 | h2)
    · exact ⟨e.1.1, h1, Or.inl rfl⟩
    · exact ⟨e.1.2, h2, Or.inr ⟨edgeSwap e, rfl, edgeSwap_edgeSwap e⟩⟩

theorem edgeSwap_mem_edgeSupport_iff {N : ℕ} {S : Finset (LatticeVertex N)} {e : LatticeEdge N} :
    edgeSwap e ∈ edgeSupport N S ↔ e ∈ edgeSupport N S := by simp [mem_edgeSupport_iff, or_comm]

private lemma sum_outEdges_eq_neighborFinset {N : ℕ} (x : LatticeVertex N)
    (f : LatticeVertex N → ℝ) :
    ∑ e ∈ outEdges x, f e.1.2 = ∑ y ∈ (latticeGraph N).neighborFinset x, f y := by
  refine Finset.sum_nbij (fun e ↦ e.1.2) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro e he; rw [mem_outEdges_iff] at he; rw [SimpleGraph.mem_neighborFinset, ← he]; exact e.2
  · intro e₁ he₁ e₂ he₂ h
    exact Subtype.ext (Prod.ext (((mem_outEdges_iff x _).1 he₁).trans
      ((mem_outEdges_iff x _).1 he₂).symm) h)
  · intro y hy
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy
    exact ⟨⟨(x, y), hy⟩, (mem_outEdges_iff x _).2 rfl, rfl⟩

/-- Finite-support `HasSum` representation of the LHS edge sum in integration by parts. -/
theorem hasSum_pLaplacian_edge (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ)
    (v : LatticeVertex N →₀ ℝ) :
    HasSum
      (fun e : LatticeEdge N ↦
        (1 / 2 : ℝ) * (|u e.1.2 - u e.1.1| ^ (p - 2) * (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)))
      ((1 / 2 : ℝ) * ∑ e ∈ edgeSupport N v.support,
        |u e.1.2 - u e.1.1| ^ (p - 2) * (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)) := by
  rw [Finset.mul_sum]; refine hasSum_sum_of_ne_finset_zero fun e he ↦ ?_
  rw [mem_edgeSupport_iff, not_or, Finsupp.mem_support_iff, not_not, Finsupp.mem_support_iff,
    not_not] at he
  simp [he.1, he.2]

/-- Finite-support `HasSum` representation of the RHS vertex sum in integration by parts. -/
theorem hasSum_neg_pLaplacian_mul (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ)
    (v : LatticeVertex N →₀ ℝ) :
    HasSum (fun x : LatticeVertex N ↦ (-pLaplacian N p u x) * v x)
      (∑ x ∈ v.support, (-pLaplacian N p u x) * v x) := by
  refine hasSum_sum_of_ne_finset_zero fun x hx ↦ ?_
  rw [Finsupp.mem_support_iff, not_not] at hx; simp [hx]

/-- Discrete integration by parts for the $p$-Laplacian for an arbitrary function
$u : \mathbb{Z}^N \to \mathbb{R}$ and finitely supported $v \in C_c(\mathbb{V})$. -/
theorem integration_by_parts_fun (N : ℕ) (p : ℝ) (u : LatticeVertex N → ℝ)
    (v : LatticeVertex N →₀ ℝ) :
    (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
        |u e.1.2 - u e.1.1| ^ (p - 2) * (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) =
      ∑' x : LatticeVertex N, (-pLaplacian N p u x) * v x := by
  let g : LatticeEdge N → ℝ := fun e ↦ |u e.1.2 - u e.1.1| ^ (p - 2) * (u e.1.2 - u e.1.1)
  have hg_swap : ∀ e : LatticeEdge N, g (edgeSwap e) = -g e := fun e ↦ by
    simp only [g, edgeSwap_fst, edgeSwap_snd, abs_sub_comm (u e.1.1)]; ring
  have hL : (1 / 2 : ℝ) * ∑' e : LatticeEdge N, g e * (v e.1.2 - v e.1.1) =
      (1 / 2 : ℝ) * ∑ e ∈ edgeSupport N v.support, g e * (v e.1.2 - v e.1.1) := by
    rw [← tsum_mul_left, (hasSum_pLaplacian_edge N p u v).tsum_eq]
  rw [hL, (hasSum_neg_pLaplacian_mul N p u v).tsum_eq]
  have hsplit : ∑ e ∈ edgeSupport N v.support, g e * (v e.1.2 - v e.1.1) =
      ∑ e ∈ edgeSupport N v.support, g e * v e.1.2 -
        ∑ e ∈ edgeSupport N v.support, g e * v e.1.1 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap : ∑ e ∈ edgeSupport N v.support, g e * v e.1.2 =
      - ∑ e ∈ edgeSupport N v.support, g e * v e.1.1 := by
    have hbij : ∑ e ∈ edgeSupport N v.support, g e * v e.1.2 =
        ∑ e ∈ edgeSupport N v.support, g (edgeSwap e) * v (edgeSwap e).1.2 :=
      Finset.sum_nbij edgeSwap (fun _ he ↦ edgeSwap_mem_edgeSupport_iff.2 he)
        (fun _ _ _ _ h ↦ edgeSwap.injective h)
        (fun e he ↦ ⟨edgeSwap e, edgeSwap_mem_edgeSupport_iff.2 he, edgeSwap_edgeSwap e⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [hg_swap, edgeSwap_snd]; ring
  have hbi : ∑ e ∈ edgeSupport N v.support, g e * v e.1.1 =
      ∑ x ∈ v.support, pLaplacian N p u x * v x := by
    have hsub : v.support.biUnion outEdges ⊆ edgeSupport N v.support := fun e he ↦ by
      obtain ⟨x, hx, hxe⟩ := Finset.mem_biUnion.1 he
      exact mem_edgeSupport_iff.2 (Or.inl ((mem_outEdges_iff x e).1 hxe ▸ hx))
    have hzero : ∀ e ∈ edgeSupport N v.support, e ∉ v.support.biUnion outEdges →
        g e * v e.1.1 = 0 := fun e _ he ↦ by
      rw [Finset.mem_biUnion, not_exists] at he
      simp [Finsupp.notMem_support_iff.1 fun h1 ↦ he e.1.1 ⟨h1, (mem_outEdges_iff e.1.1 e).2 rfl⟩]
    rw [← Finset.sum_subset hsub hzero, Finset.sum_biUnion fun _ _ _ _ h ↦ outEdges_disjoint h]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hcongr : ∑ e ∈ outEdges x, g e * v e.1.1 = (∑ e ∈ outEdges x, g e) * v x := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e he ↦ by rw [(mem_outEdges_iff x e).1 he]
    rw [hcongr, pLaplacian_def]; congr 1
    calc ∑ e ∈ outEdges x, g e
        = ∑ e ∈ outEdges x, |u e.1.2 - u x| ^ (p - 2) * (u e.1.2 - u x) :=
            Finset.sum_congr rfl fun e he ↦ by dsimp [g]; rw [(mem_outEdges_iff x e).1 he]
      _ = ∑ y ∈ (latticeGraph N).neighborFinset x, |u y - u x| ^ (p - 2) * (u y - u x) :=
            sum_outEdges_eq_neighborFinset x fun y ↦ |u y - u x| ^ (p - 2) * (u y - u x)
  rw [hsplit, hswap, hbi]; simp only [neg_mul, Finset.sum_neg_distrib]; ring

/-- Discrete integration by parts for the $p$-Laplacian on $E$. -/
theorem integration_by_parts {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (u : EnergySpace N V p hp hV) (v : LatticeVertex N →₀ ℝ) :
    (1 / 2 : ℝ) * ∑' e : LatticeEdge N,
        |u e.1.2 - u e.1.1| ^ (p - 2) * (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1) =
      ∑' x : LatticeVertex N, (-pLaplacian N p u x) * v x :=
  integration_by_parts_fun N p u v

end IntegrationByParts

section Embeddings

/-- Continuous embedding $\ell^p \hookrightarrow \ell^q$ for $1 \le p \le q \le \infty$. -/
theorem lp_embedding {ι : Type*} {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {u : ι → ℝ} (hu : Memℓp u (ENNReal.ofReal p)) :
    Memℓp u (ENNReal.ofReal q) ∧ Memℓp u ∞ ∧
      ‖(⟨u, hu.of_exponent_ge (ENNReal.ofReal_le_ofReal hpq)⟩ : lpReal ι q)‖ ≤
        ‖(⟨u, hu⟩ : lpReal ι p)‖ ∧
      ‖(⟨u, hu.of_exponent_ge le_top⟩ : lp (fun _ : ι ↦ ℝ) ∞)‖ ≤
        ‖(⟨u, hu⟩ : lpReal ι p)‖ := by
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (pos_of_one_le hp)).ne'
  exact ⟨hu.of_exponent_ge (ENNReal.ofReal_le_ofReal hpq), hu.of_exponent_ge le_top,
    lp.norm_le_norm_of_exponent_le hp_ne (ENNReal.ofReal_le_ofReal hpq) (fun _ ↦ rfl),
    lp.norm_le_norm_of_exponent_le hp_ne le_top (fun _ ↦ rfl)⟩

/-- Interpolation inequality $\|u\|_q^q \le \|u\|_\infty^{q-p} \|u\|_p^p$ and $\|u\|_\infty \le
\|u\|_p$ for $1 \le p < q$. -/
theorem lp_interpolation_ineq {ι : Type*} {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (u : lpReal ι p) :
    let uq : lpReal ι q :=
      ⟨⇑u, (lp.memℓp u).of_exponent_ge (ENNReal.ofReal_le_ofReal hpq.le)⟩
    let uinf : lp (fun _ : ι ↦ ℝ) ∞ := ⟨⇑u, (lp.memℓp u).of_exponent_ge le_top⟩
    ‖uq‖ ^ q ≤ ‖uinf‖ ^ (q - p) * ‖u‖ ^ p ∧ ‖uinf‖ ≤ ‖u‖ := by
  intro uq uinf
  have hq : 1 ≤ q := hp.trans hpq.le
  have hp_rpow : ‖u‖ ^ p = ∑' i : ι, |u i| ^ p := by
    simpa [toReal_ofReal_of_one_le hp] using lp.norm_rpow_eq_tsum (toReal_ofReal_pos hp) u
  have hq_rpow : ‖uq‖ ^ q = ∑' i : ι, |u i| ^ q := by
    simpa [toReal_ofReal_of_one_le hq, uq] using lp.norm_rpow_eq_tsum (toReal_ofReal_pos hq) uq
  have hsum_p : Summable (fun i : ι ↦ |u i| ^ p) := by
    simpa [toReal_ofReal_of_one_le hp] using (lp.memℓp u).summable (toReal_ofReal_pos hp)
  have hsum_q : Summable (fun i : ι ↦ |u i| ^ q) := by
    simpa [toReal_ofReal_of_one_le hq, uq] using (lp.memℓp uq).summable (toReal_ofReal_pos hq)
  have hpt : ∀ i : ι, |u i| ^ q ≤ ‖uinf‖ ^ (q - p) * |u i| ^ p := fun i ↦ by
    have hi : |u i| ≤ ‖uinf‖ := by
      simpa [uinf] using lp.norm_apply_le_norm ENNReal.top_ne_zero uinf i
    rw [show |u i| ^ q = |u i| ^ (q - p) * |u i| ^ p by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : q - p + p ≠ 0), sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hi (by linarith : 0 ≤ q - p))
      (Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨?_, (lp_embedding hp hpq.le (lp.memℓp u)).2.2.2⟩
  rw [hq_rpow, hp_rpow, ← tsum_mul_left]; exact hsum_q.tsum_le_tsum hpt (hsum_p.mul_left _)

/-- Fractional-exponent form of the interpolation inequality:
$\|u\|_q \le \|u\|_\infty^{(q-p)/q} \|u\|_p^{p/q}$. -/
theorem lp_interpolation_rpow {ι : Type*} {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (u : lpReal ι p) :
    let uq : lpReal ι q :=
      ⟨⇑u, (lp.memℓp u).of_exponent_ge (ENNReal.ofReal_le_ofReal hpq.le)⟩
    let uinf : lp (fun _ : ι ↦ ℝ) ∞ := ⟨⇑u, (lp.memℓp u).of_exponent_ge le_top⟩
    ‖uq‖ ≤ ‖uinf‖ ^ ((q - p) / q) * ‖u‖ ^ (p / q) := by
  intro uq uinf
  have hq0 : 0 < q := (pos_of_one_le hp).trans hpq
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (lp.norm_nonneg' uq) _)
    (lp_interpolation_ineq hp hpq u).1 (by positivity : 0 ≤ 1 / q)
  rw [← Real.rpow_mul (lp.norm_nonneg' uq), mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (Real.rpow_nonneg (lp.norm_nonneg' uinf) _)
      (Real.rpow_nonneg (lp.norm_nonneg' u) _),
    ← Real.rpow_mul (lp.norm_nonneg' uinf), ← Real.rpow_mul (lp.norm_nonneg' u),
    mul_one_div, mul_one_div] at h2
  exact h2

/-- Evaluation at a vertex $x \in \mathbb{Z}^N$ as a continuous linear functional on $E$. -/
noncomputable def evalCLM {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (x : LatticeVertex N) : EnergySpace N V p hp hV →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ u x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    ((V x) ^ (-(1 / p))) (fun u ↦ by simpa using abs_apply_le_norm_of_pos u x)

@[simp] theorem evalCLM_apply {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (x : LatticeVertex N) (u : EnergySpace N V p hp hV) :
    evalCLM x u = u x := by rfl

/-- Weak and pointwise subsequence compactness for norm-bounded sequences in $E$. -/
theorem energySpace_weak_subseq {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    (hp₁ : 1 < p) {hV : ∀ x, 0 < V x} {V₁ V₂ : ℝ} (hV₁ : 0 < V₁)
    (hVb : ∀ x : LatticeVertex N, V₁ ≤ V x ∧ V x ≤ V₂)
    {u : ℕ → EnergySpace N V p hp hV} (hbdd : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) :
    ∃ (u_lim : EnergySpace N V p hp hV) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (EnergySpace N V p hp hV) (u (σ n))) atTop
        (𝓝 (toWeakSpace ℝ (EnergySpace N V p hp hV) u_lim)) ∧
      ∀ x : LatticeVertex N, Tendsto (fun n ↦ u (σ n) x) atTop (𝓝 (u_lim x)) := by
  obtain ⟨C, hC⟩ := hbdd
  have href := energySpace_reflexive_of_bdd (N := N) (V := V) (hp := hp) hp₁ (hV := hV) hV₁ hVb
  let K : Set (EnergySpace N V p hp hV) := Metric.closedBall 0 (max C 0)
  have hK_seq : IsSeqCompact (toWeakSpace ℝ (EnergySpace N V p hp hV) '' K) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall href 0 (max C 0))
  have hu_mem : ∀ n, toWeakSpace ℝ (EnergySpace N V p hp hV) (u n) ∈
      toWeakSpace ℝ (EnergySpace N V p hp hV) '' K := fun n ↦
    ⟨u n, by
      simp only [K, Metric.mem_closedBall, dist_zero_right]
      exact (hC n).trans (le_max_left C 0), rfl⟩
  obtain ⟨w, ⟨u_lim, _, rfl⟩, σ, hσ, hweak⟩ := hK_seq hu_mem
  refine ⟨u_lim, σ, hσ, hweak, fun x ↦ ?_⟩
  have hcont : Continuous (fun z : WeakSpace ℝ (EnergySpace N V p hp hV) ↦
      evalCLM x ((toWeakSpace ℝ (EnergySpace N V p hp hV)).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (EnergySpace N V p hp hV)).flip (evalCLM x)
  have hpt : Tendsto (fun n ↦ evalCLM x ((toWeakSpace ℝ (EnergySpace N V p hp hV)).symm
      (toWeakSpace ℝ (EnergySpace N V p hp hV) (u (σ n))))) atTop
      (𝓝 (evalCLM x ((toWeakSpace ℝ (EnergySpace N V p hp hV)).symm
        (toWeakSpace ℝ (EnergySpace N V p hp hV) u_lim)))) :=
    hcont.continuousAt.tendsto.comp hweak
  simpa only [LinearEquiv.symm_apply_apply, evalCLM_apply] using hpt

/-- Weak and pointwise subsequence compactness for norm-bounded sequences in $E$ with positive
$T$-periodic potential $V$. -/
theorem energySpace_weak_subseq_of_isTPeriodic {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ}
    {hp : 1 ≤ p} (hp₁ : 1 < p) (hT : 0 < T) (hper : IsTPeriodic N T V) {hV : ∀ x, 0 < V x}
    {u : ℕ → EnergySpace N V p hp hV} (hbdd : ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C) :
    ∃ (u_lim : EnergySpace N V p hp hV) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (EnergySpace N V p hp hV) (u (σ n))) atTop
        (𝓝 (toWeakSpace ℝ (EnergySpace N V p hp hV) u_lim)) ∧
      ∀ x : LatticeVertex N, Tendsto (fun n ↦ u (σ n) x) atTop (𝓝 (u_lim x)) := by
  obtain ⟨V₁, V₂, hV₁, hVb⟩ := exists_bounds_of_isTPeriodic_pos hT hper hV
  exact energySpace_weak_subseq hp₁ hV₁ hVb hbdd

end Embeddings

section BasisAndShift

/-- Linear embedding of finitely supported functions $C_c(\mathbb{V})$ into $E$. -/
def ofFinsupp (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p) (hV : ∀ x, 0 < V x) :
    (LatticeVertex N →₀ ℝ) →ₗ[ℝ] EnergySpace N V p hp hV where
  toFun v := ⟨v, by
    have hp0 : 0 < p := pos_of_one_le hp
    refine ⟨?_, ?_⟩
    · refine summable_of_ne_finset_zero (s := edgeSupport N v.support) fun e he ↦ ?_
      rw [mem_edgeSupport_iff, not_or, Finsupp.mem_support_iff, not_not, Finsupp.mem_support_iff,
        not_not] at he; simp [he.1, he.2, Real.zero_rpow hp0.ne']
    · refine summable_of_ne_finset_zero (s := v.support) fun x hx ↦ ?_
      rw [Finsupp.mem_support_iff, not_not] at hx; simp [hx, Real.zero_rpow hp0.ne']⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ofFinsupp_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) (v : LatticeVertex N →₀ ℝ) (x : LatticeVertex N) :
    ofFinsupp N V p hp hV v x = v x := by rfl

/-- Kronecker delta function $\delta_x \in E$ supported at vertex $x$. -/
noncomputable def deltaE (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) (x : LatticeVertex N) : EnergySpace N V p hp hV :=
  ofFinsupp N V p hp hV (Finsupp.single x 1)

@[simp]
theorem deltaE_apply (N : ℕ) (V : LatticeVertex N → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hV : ∀ x, 0 < V x) (x y : LatticeVertex N) :
    deltaE N V p hp hV x y = if y = x then 1 else 0 := by
  by_cases h : y = x
  · simp [deltaE, h]
  · simp [deltaE, h]

private lemma tsum_compl_eq_tsum_sub {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (hf : Summable f) :
    ∑' y, (f y - if y ∈ s then f y else 0) = (∑' y, f y) - ∑ y ∈ s, f y := by
  have hfin : Summable (fun y ↦ if y ∈ s then f y else 0) :=
    summable_of_ne_finset_zero fun y hy ↦ ite_eq_right hy
  have hfin_eq : ∑' y, (if y ∈ s then f y else 0) = ∑ y ∈ s, f y := by
    rw [(hasSum_sum_of_ne_finset_zero (f := fun y ↦ if y ∈ s then f y else 0)
      (s := s) (fun y hy ↦ ite_eq_right hy)).tsum_eq]
    exact Finset.sum_congr rfl fun y hy ↦ ite_eq_left hy
  rw [hf.tsum_sub hfin, hfin_eq]

/-- Series expansion $u = \sum_{x \in \mathbb{V}} u(x) \delta_x$ in $E$ whenever
$\sum_x |u(x)|^p < \infty$. -/
theorem hasSum_deltaE_of_summable {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (u : EnergySpace N V p hp hV)
    (hu : Summable (fun x : LatticeVertex N ↦ |u x| ^ p)) :
    HasSum (fun x : LatticeVertex N ↦ u x • deltaE N V p hp hV x) u := by
  classical
  have hp0 : 0 < p := pos_of_one_le hp
  rw [HasSum, Metric.tendsto_nhds]; intro ε hε
  let F : Finset (LatticeVertex N) → ℝ := fun s ↦
    (2 : ℝ) ^ (p - 1) * (2 * N) * ((∑' x, |u x| ^ p) - ∑ x ∈ s, |u x| ^ p) +
      ((∑' x, V x * |u x| ^ p) - ∑ x ∈ s, V x * |u x| ^ p)
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : Finset (LatticeVertex N) ↦
        (∑' x, |u x| ^ p) - ∑ x ∈ s, |u x| ^ p) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' x, |u x| ^ p)).sub hu.hasSum
    have h2 : Tendsto (fun s : Finset (LatticeVertex N) ↦
        (∑' x, V x * |u x| ^ p) - ∑ x ∈ s, V x * |u x| ^ p) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ∑' x, V x * |u x| ^ p)).sub u.summable_vert.hasSum
    simpa [F] using (h1.const_mul ((2 : ℝ) ^ (p - 1) * (2 * N))).add h2
  filter_upwards [hF_lim.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p))] with s hs
  let us := ∑ x ∈ s, u x • deltaE N V p hp hV x
  let rs := u - us
  have hrs_pt : ∀ y : LatticeVertex N, rs y = if y ∈ s then 0 else u y := fun y ↦ by
    have hrs : rs y = u y - ∑ x ∈ s, u x * (if y = x then 1 else 0) := by simp [rs, us]
    rw [hrs]; by_cases hy : y ∈ s <;> simp [hy]
  have hrs_vert : ∀ y : LatticeVertex N,
      V y * |rs y| ^ p = V y * |u y| ^ p - if y ∈ s then V y * |u y| ^ p else 0 := fun y ↦ by
    rw [hrs_pt y]; by_cases hy : y ∈ s <;> simp [hy, Real.zero_rpow hp0.ne']
  have hrs_abs : ∀ y : LatticeVertex N,
      |rs y| ^ p = |u y| ^ p - if y ∈ s then |u y| ^ p else 0 := fun y ↦ by
    rw [hrs_pt y]; by_cases hy : y ∈ s <;> simp [hy, Real.zero_rpow hp0.ne']
  have hsum_rs_abs : Summable (fun y ↦ |rs y| ^ p) := by
    refine hu.of_nonneg_of_le (fun _ ↦ by positivity) fun y ↦ ?_
    rw [hrs_pt y]; by_cases hy : y ∈ s
    · rw [ite_eq_left hy, abs_zero, Real.zero_rpow hp0.ne']; exact Real.rpow_nonneg (abs_nonneg _) _
    · rw [ite_eq_right hy]
  have hdist_rpow : (dist us u) ^ p < ε ^ p := by
    rw [dist_comm, dist_eq_norm]
    calc ‖rs‖ ^ p
        = pDirichletEnergy N p rs + ∑' y, V y * |rs y| ^ p := by
            rw [energySpace_norm_rpow, ← pDirichletEnergy_def]
      _ ≤ (2 : ℝ) ^ (p - 1) * (2 * N) * ∑' y, |rs y| ^ p + ∑' y, V y * |rs y| ^ p := by
            gcongr; exact pDirichletEnergy_le_mul_lp hp hsum_rs_abs
      _ = F s := by
            rw [tsum_congr hrs_abs, tsum_compl_eq_tsum_sub s _ hu,
              tsum_congr hrs_vert, tsum_compl_eq_tsum_sub s _ u.summable_vert]
      _ < ε ^ p := hs
  exact (Real.rpow_lt_rpow_iff dist_nonneg hε.le hp0).1 hdist_rpow

/-- Series expansion $u = \sum_{x \in \mathbb{V}} u(x) \delta_x$ in $E$ when $0 < V_1 \le V(x)$. -/
theorem hasSum_deltaE {N : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} {V₁ : ℝ} (hV₁ : 0 < V₁) (hV_lb : ∀ x, V₁ ≤ V x)
    (u : EnergySpace N V p hp hV) :
    HasSum (fun x : LatticeVertex N ↦ u x • deltaE N V p hp hV x) u := by
  have hV1_sum : Summable (fun x ↦ V₁ * |u x| ^ p) :=
    u.summable_vert.of_nonneg_of_le (fun _ ↦ mul_nonneg hV₁.le (by positivity))
      fun x ↦ mul_le_mul_of_nonneg_right (hV_lb x) (by positivity)
  exact hasSum_deltaE_of_summable u (by simpa [hV₁.ne'] using hV1_sum.mul_left V₁⁻¹)

/-- Series expansion $u = \sum_{x \in \mathbb{V}} u(x) \delta_x$ in $E$ for positive $T$-periodic
$V$. -/
theorem hasSum_deltaE_of_isTPeriodic {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    (hT : 0 < T) (hper : IsTPeriodic N T V) {hV : ∀ x, 0 < V x}
    (u : EnergySpace N V p hp hV) :
    HasSum (fun x : LatticeVertex N ↦ u x • deltaE N V p hp hV x) u := by
  obtain ⟨V₁, _, hV₁, hVb⟩ := exists_bounds_of_isTPeriodic_pos hT hper hV
  exact hasSum_deltaE hV₁ (fun x ↦ (hVb x).1) u

private def edgeShift {N T : ℕ} (k : LatticeVertex N) : LatticeEdge N ≃ LatticeEdge N where
  toFun e := ⟨(e.1.1 + (T : ℤ) • k, e.1.2 + (T : ℤ) • k), by
    simpa [latticeGraph_adj, latticeAdj, add_sub_add_right_eq_sub] using e.2⟩
  invFun e := ⟨(e.1.1 - (T : ℤ) • k, e.1.2 - (T : ℤ) • k), by
    simpa [latticeGraph_adj, latticeAdj, sub_sub_sub_cancel_right] using e.2⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

/-- Isometric lattice-translation operator $u \mapsto u(\cdot + T k)$ on $E$ for a $T$-periodic
potential $V$. -/
noncomputable def shiftEnergy {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (hper : IsTPeriodic N T V) (k : LatticeVertex N) :
    EnergySpace N V p hp hV ≃ₗᵢ[ℝ] EnergySpace N V p hp hV :=
  let toFun_mem : ∀ u : EnergySpace N V p hp hV, ∀ m : LatticeVertex N,
      MemEnergySpace N V p (fun x ↦ u (x + (T : ℤ) • m)) := fun u m ↦ ⟨
    (Equiv.summable_iff (edgeShift (T := T) m)).2 u.summable_edge,
    let τ : LatticeVertex N ≃ LatticeVertex N := Equiv.addRight ((T : ℤ) • m)
    by
      have h2 : (fun x : LatticeVertex N ↦ V x * |u (x + (T : ℤ) • m)| ^ p) =
          (fun x : LatticeVertex N ↦ V x * |u x| ^ p) ∘ τ := by
        ext x; simp only [Function.comp_apply, τ, Equiv.coe_addRight, hper.add_smul x m]
      rw [h2]; exact (Equiv.summable_iff τ).2 u.summable_vert⟩
  let toLin : EnergySpace N V p hp hV ≃ₗ[ℝ] EnergySpace N V p hp hV :=
    { toFun := fun u ↦ ⟨fun x ↦ u (x + (T : ℤ) • k), toFun_mem u k⟩
      invFun := fun u ↦ ⟨fun x ↦ u (x + (T : ℤ) • (-k)), toFun_mem u (-k)⟩
      left_inv := fun u ↦ by ext x; simp [smul_neg, add_assoc]
      right_inv := fun u ↦ by ext x; simp [smul_neg, add_assoc]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLin with
    norm_map' := fun u ↦ by
      have hp0 : 0 < p := pos_of_one_le hp
      suffices ‖toLin u‖ ^ p = ‖u‖ ^ p from
        Real.rpow_left_injOn hp0.ne' (norm_nonneg _) (norm_nonneg _) this
      rw [energySpace_norm_rpow, energySpace_norm_rpow]
      have hedge : ∑' e : LatticeEdge N, |(toLin u) e.1.2 - (toLin u) e.1.1| ^ p =
          ∑' e : LatticeEdge N, |u e.1.2 - u e.1.1| ^ p :=
        (edgeShift (T := T) k).tsum_eq (fun e : LatticeEdge N ↦ |u e.1.2 - u e.1.1| ^ p)
      let τ : LatticeVertex N ≃ LatticeVertex N := Equiv.addRight ((T : ℤ) • k)
      have hvert : ∑' x : LatticeVertex N, V x * |(toLin u) x| ^ p =
          ∑' x : LatticeVertex N, V x * |u x| ^ p := by
        have heq : (fun x : LatticeVertex N ↦ V x * |(toLin u) x| ^ p) =
            fun x ↦ V (τ x) * |u (τ x)| ^ p := by
          ext x
          change V x * |u (x + (T : ℤ) • k)| ^ p = V (x + (T : ℤ) • k) * |u (x + (T : ℤ) • k)| ^ p
          rw [hper.add_smul x k]
        rw [heq]; exact τ.tsum_eq (fun x : LatticeVertex N ↦ V x * |u x| ^ p)
      rw [hedge, hvert] }

@[simp] theorem shiftEnergy_apply {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (hper : IsTPeriodic N T V) (k : LatticeVertex N)
    (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    shiftEnergy hper k u x = u (x + (T : ℤ) • k) := by rfl

@[simp] theorem shiftEnergy_symm_apply {N T : ℕ} {V : LatticeVertex N → ℝ} {p : ℝ} {hp : 1 ≤ p}
    {hV : ∀ x, 0 < V x} (hper : IsTPeriodic N T V) (k : LatticeVertex N)
    (u : EnergySpace N V p hp hV) (x : LatticeVertex N) :
    (shiftEnergy hper k).symm u x = u (x - (T : ℤ) • k) := by
  have h : (shiftEnergy hper k).symm u x = u (x + (T : ℤ) • (-k)) := by rfl
  rw [h, smul_neg, sub_eq_add_neg]

end BasisAndShift

end Papers.arxiv_2310_08119
