module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. M. Mavlonov, Kh. N. Khushvaktov, G. P.
   Arzikulov, F. H. Haydarov, "On positive fixed points of operator of Hammerstein type with
   degenerate kernel and Gibbs Measures", arXiv:2306.08496 (v1),
   https://arxiv.org/abs/2306.08496. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
public import Papers.arxiv_2306_08496.Operators

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Cayley Tree Hamiltonians, Splitting Gibbs Measures, and Boundary Integral Equations

This module formalizes Section 2.1 of I. M. Mavlonov, Kh. N. Khushvaktov, G. P. Arzikulov, and
F. H. Haydarov, *On positive fixed points of operator of Hammerstein type with degenerate kernel
and Gibbs Measures* (`arXiv:2306.08496v1`).

## Main declarations

- `treeBall`, `treeSphere`, `treeSuccessors`, `treeBallEdges`: finite root balls $V_n$, spheres
  $W_n$, direct successor sets $S(x)$, and oriented edges $L_n$ on a locally finite $(k+1)$-regular
  tree $\Im^k = (V, L)$, together with layer-cardinality, disjoint-union, edge-decomposition, and
  concrete Cayley-tree inhabitation theorems (`exists_cayleyTree_witness`).
- `ConfigSpace`, `FiniteConfig`, `configMetric`: the spin configuration spaces $\Omega = [0,1]^V$
  and $\Omega_A = [0,1]^A$ and the cylinder metric $\rho(\sigma, \sigma')$ on $\Omega$.
- `unitSpinMeasure`, `finiteSpinMeasure`, `finiteHamiltonian`, `boltzmannWeight`, `partitionFun`,
  `gibbsFiniteMeasure`: the Lebesgue measure on $[0,1]$, product reference measure $\lambda_A$,
  finite-volume Hamiltonian $H_n(\sigma_n)$, partition function $Z_n > 0$, and finite-volume Gibbs
  probability measures $\mu^{(n)}$ on $\Omega_{V_n}$.
- `kolmogorov_extension_theorem`, `IsCompatibleGibbsFamily`, `IsSplittingGibbsMeasure`,
  `existsUnique_splittingGibbsMeasure_of_compatible`: Kolmogorov's projective extension theorem
  (Theorem `Kol`) and unique reconstruction of a splitting Gibbs measure $\mu$ on $\Omega$ from
  a compatible family $\{\mu^{(n)}\}_{n \ge 1}$.
- `boundaryFunc`, `interactionKernel`, `compatible_gibbsFiniteMeasure_iff`,
  `translationInvariantField`,
  `existsUnique_translationInvariant_splittingGibbsMeasure_of_fixedPoint`,
  `splittingGibbsMeasure_ne_of_renormFixedPoint_ne`: equivalence between compatibility of
  $\{\mu^{(n)}\}_{n \ge 1}$ and the boundary integral equation for
  $f(t, x) = \exp(h_{t,x} - h_{0,x})$ (Proposition `p1`), and construction of distinct unique
  translation-invariant splitting Gibbs measures from distinct positive fixed points of $R_k$.

## Source correspondence

- Cayley tree $\Im^k$, balls $V_n$, spheres $W_n$, successors $S(x)$:
  `main.tex`, lines 188–190.
- Configuration space $\Omega = [0,1]^V$ and metric $\rho$:
  `main.tex`, lines 192–210.
- Hamiltonian `e1.1`, Gibbs distribution `e2`, partition function `e3`:
  `main.tex`, lines 212–236.
- Theorem `Kol`, compatibility `e4`, and splitting Gibbs measures:
  `main.tex`, lines 245–269.
- Proposition `p1` (`e5`) and translation-invariant reduction `e1.2`:
  `main.tex`, lines 270–302.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_08496

open MeasureTheory Set
open scoped ENNReal

/-! ### Cayley Tree $\Im^k = (V, L)$, Balls, Spheres, and Direct Successors -/

section CayleyTree

variable {V : Type*} {G : SimpleGraph V}

/-- The closed ball $V_n = \{x \in V : d(x^0, x) \le n\}$ of radius $n$ around root $x^0$ in a
locally finite tree. -/
noncomputable def treeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) : Finset V :=
  hG.ballFinset x₀ n

@[simp] theorem mem_treeBall_iff {hG : G.IsTree} [G.LocallyFinite] {x₀ x : V} {n : ℕ} :
    x ∈ treeBall hG x₀ n ↔ G.dist x₀ x ≤ n := hG.mem_ballFinset_iff

@[simp] theorem treeBall_zero (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    treeBall hG x₀ 0 = {x₀} := by ext x; simp [hG.connected.dist_eq_zero_iff, eq_comm]

/-- Balls $V_n$ are monotone with respect to radius $n$. -/
theorem treeBall_mono (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) {m n : ℕ} (hmn : m ≤ n) :
    treeBall hG x₀ m ⊆ treeBall hG x₀ n := fun _ hx ↦
  mem_treeBall_iff.mpr ((mem_treeBall_iff.mp hx).trans hmn)

/-- Every finite subset of vertices lies inside $V_n$ for some $n \ge 1$. -/
theorem exists_mem_treeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (J : Finset V) :
    ∃ n : ℕ, 1 ≤ n ∧ J ⊆ treeBall hG x₀ n :=
  ⟨max 1 (J.sup (G.dist x₀)), le_max_left _ _, fun _ hx ↦
    mem_treeBall_iff.mpr ((Finset.le_sup (f := G.dist x₀) hx).trans (le_max_right _ _))⟩

/-- The sphere $W_n = \{x \in V : d(x^0, x) = n\}$ of radius $n$ around root $x^0$. -/
noncomputable def treeSphere (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) : Finset V := by
  classical exact (treeBall hG x₀ n).filter fun x ↦ G.dist x₀ x = n

@[simp] theorem mem_treeSphere_iff {hG : G.IsTree} [G.LocallyFinite] {x₀ x : V} {n : ℕ} :
    x ∈ treeSphere hG x₀ n ↔ G.dist x₀ x = n := by
  classical
  simp only [treeSphere, Finset.mem_filter, mem_treeBall_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

@[simp] theorem treeSphere_zero (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    treeSphere hG x₀ 0 = {x₀} := by ext x; simp [hG.connected.dist_eq_zero_iff, eq_comm]

/-- Every vertex in $W_n$ belongs to $V_n$. -/
theorem treeSphere_subset_treeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    treeSphere hG x₀ n ⊆ treeBall hG x₀ n := fun _ hx ↦
  mem_treeBall_iff.mpr (mem_treeSphere_iff.mp hx).le

/-- Every vertex in $W_n$ for $n \ge 1$ is distinct from the root $x^0$. -/
theorem ne_root_of_mem_treeSphere {hG : G.IsTree} [G.LocallyFinite] {x₀ x : V} {n : ℕ}
    (hn : 1 ≤ n) (hx : x ∈ treeSphere hG x₀ n) : x ≠ x₀ := by
  rintro rfl; have hd := mem_treeSphere_iff.mp hx; rw [SimpleGraph.dist_self] at hd; omega

/-- The ball $V_n$ and the next sphere $W_{n+1}$ are disjoint. -/
theorem disjoint_treeBall_treeSphere_succ (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    Disjoint (treeBall hG x₀ n) (treeSphere hG x₀ (n + 1)) := by
  rw [Finset.disjoint_left]; intro x h1 h2; rw [mem_treeBall_iff] at h1
  rw [mem_treeSphere_iff] at h2; omega

/-- Ball layer decomposition $V_{n+1} = V_n \cup W_{n+1}$. -/
theorem treeBall_succ_eq_union [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    treeBall hG x₀ (n + 1) = treeBall hG x₀ n ∪ treeSphere hG x₀ (n + 1) := by
  ext x; simp only [mem_treeBall_iff, Finset.mem_union, mem_treeSphere_iff]; omega

/-- The set $S(x)$ of direct successors of $x$ in the rooted tree $(G, x^0)$. -/
noncomputable def treeSuccessors (hG : G.IsTree) [G.LocallyFinite] (x₀ x : V) : Finset V :=
  hG.childrenFinset x₀ x

@[simp] theorem mem_treeSuccessors_iff {hG : G.IsTree} [G.LocallyFinite] {x₀ x y : V} :
    y ∈ treeSuccessors hG x₀ x ↔ G.Adj x y ∧ G.dist x₀ y = G.dist x₀ x + 1 := by
  rw [treeSuccessors, hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq]

/-- Every direct successor of $x$ is distinct from the root $x^0$. -/
theorem treeSuccessors_ne_root {hG : G.IsTree} [G.LocallyFinite] {x₀ x y : V}
    (hy : y ∈ treeSuccessors hG x₀ x) : y ≠ x₀ := by
  rintro rfl; obtain ⟨_, hd⟩ := mem_treeSuccessors_iff.mp hy
  rw [SimpleGraph.dist_self] at hd; omega

/-- At the root $x^0$, the direct successors coincide with all neighbors of $x^0$. -/
theorem treeSuccessors_root_eq_neighborFinset (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    treeSuccessors hG x₀ x₀ = G.neighborFinset x₀ := by
  ext y
  simp only [mem_treeSuccessors_iff, SimpleGraph.dist_self, zero_add,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.1, fun hadj ↦ ⟨hadj, SimpleGraph.dist_eq_one_iff_adj.mpr hadj⟩⟩

/-- In a $(k+1)$-regular tree, the root $x^0$ has exactly $k + 1$ direct successors. -/
theorem card_treeSuccessors_root {k : ℕ} (hG : G.IsTree) [G.LocallyFinite]
    (hReg : G.IsRegularOfDegree (k + 1)) (x₀ : V) : (treeSuccessors hG x₀ x₀).card = k + 1 := by
  rw [treeSuccessors_root_eq_neighborFinset, SimpleGraph.card_neighborFinset_eq_degree, hReg x₀]

/-- At any non-root vertex $x \ne x^0$, the neighbors of $x$ split into its unique parent and
its direct successors $S(x)$. -/
theorem neighborFinset_eq_insert_treeSuccessors [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    {x₀ x : V} (hx : x ≠ x₀) :
    G.neighborFinset x = insert (hG.treeParent x₀ x) (treeSuccessors hG x₀ x) ∧
      hG.treeParent x₀ x ∉ treeSuccessors hG x₀ x := by
  refine ⟨?_, fun hmem ↦ ?_⟩
  · ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, mem_treeSuccessors_iff]
    rw [hG.adj_iff_isChild_or_isChild (o := x₀), hG.isChild_iff_adj_and_dist_eq,
      ← hG.treeParent_eq_iff hx, eq_comm (a := y)]
    tauto
  · obtain ⟨_, hd1⟩ := mem_treeSuccessors_iff.mp hmem
    have hd2 := hG.vertexLength_treeParent_add_one (o := x₀) hx
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hd2; omega

/-- In a $(k+1)$-regular tree, every non-root vertex $x \ne x^0$ has exactly $k$ direct
successors. -/
theorem card_treeSuccessors_of_ne_root {k : ℕ} (hG : G.IsTree) [G.LocallyFinite]
    (hReg : G.IsRegularOfDegree (k + 1)) {x₀ x : V} (hx : x ≠ x₀) :
    (treeSuccessors hG x₀ x).card = k := by
  classical
  obtain ⟨hins, hnotmem⟩ := neighborFinset_eq_insert_treeSuccessors hG hx
  have hdeg : (G.neighborFinset x).card = k + 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hReg x]
  rw [hins, Finset.card_insert_of_notMem hnotmem] at hdeg; omega

/-- Sphere layer decomposition $W_{n+1} = \bigsqcup_{x \in W_n} S(x)$. -/
theorem treeSphere_succ_eq_biUnion [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (x₀ : V) (n : ℕ) :
    treeSphere hG x₀ (n + 1) = (treeSphere hG x₀ n).biUnion (treeSuccessors hG x₀) := by
  ext y; simp only [mem_treeSphere_iff, Finset.mem_biUnion, mem_treeSuccessors_iff]
  refine ⟨fun hy ↦ ?_, fun ⟨_, hx, _, hy⟩ ↦ by omega⟩
  have hy0 : y ≠ x₀ := by rintro rfl; rw [SimpleGraph.dist_self] at hy; omega
  have hpar := hG.isChild_iff_adj_and_dist_eq.mp (hG.isChild_treeParent (o := x₀) hy0)
  exact ⟨hG.treeParent x₀ y, by omega, hpar.1, hpar.2⟩

/-- Distinct vertices on $W_n$ have pairwise disjoint successor sets $S(x)$. -/
theorem pairwiseDisjoint_treeSuccessors (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    (treeSphere hG x₀ n : Set V).PairwiseDisjoint (treeSuccessors hG x₀) := by
  intro x₁ _ x₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro y hy₁ hy₂
  exact hne ((hG.isChild_iff_adj_and_dist_eq.mpr (mem_treeSuccessors_iff.mp hy₁)).unique_parent
    (hG.isChild_iff_adj_and_dist_eq.mpr (mem_treeSuccessors_iff.mp hy₂)))

/-- The set $L_n$ of edges inside $V_n$, canonically oriented away from the root $x^0$ from
parent $x$ to child $y \in S(x)$. -/
noncomputable def treeBallEdges (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    Finset (V × V) := by
  classical
  exact (treeBall hG x₀ n).biUnion fun x ↦
    ((treeSuccessors hG x₀ x).filter (· ∈ treeBall hG x₀ n)).image (x, ·)

@[simp] theorem mem_treeBallEdges_iff {hG : G.IsTree} [G.LocallyFinite] {x₀ : V} {n : ℕ}
    {e : V × V} :
    e ∈ treeBallEdges hG x₀ n ↔
      e.1 ∈ treeBall hG x₀ n ∧ e.2 ∈ treeBall hG x₀ n ∧
        G.Adj e.1 e.2 ∧ G.dist x₀ e.2 = G.dist x₀ e.1 + 1 := by
  classical
  simp only [treeBallEdges, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    mem_treeSuccessors_iff]
  exact ⟨fun ⟨x, hx, y, ⟨⟨hadj, hdist⟩, hy⟩, h⟩ ↦ h ▸ ⟨hx, hy, hadj, hdist⟩,
    fun ⟨hx, hy, hadj, hdist⟩ ↦ ⟨e.1, hx, e.2, ⟨⟨hadj, hdist⟩, hy⟩, Prod.ext rfl rfl⟩⟩

@[simp] theorem treeBallEdges_zero (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) :
    treeBallEdges hG x₀ 0 = ∅ := by
  ext e; simp only [mem_treeBallEdges_iff, treeBall_zero, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro h1 h2 hadj _; rw [h1, h2] at hadj; exact G.loopless.irrefl x₀ hadj

/-- The boundary edge set between $W_n$ and $W_{n+1}$. -/
noncomputable def boundaryEdges (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    Finset (V × V) := by
  classical exact (treeSphere hG x₀ n).biUnion fun x ↦ (treeSuccessors hG x₀ x).image (x, ·)

@[simp] theorem mem_boundaryEdges_iff {hG : G.IsTree} [G.LocallyFinite] {x₀ : V} {n : ℕ}
    {e : V × V} :
    e ∈ boundaryEdges hG x₀ n ↔ e.1 ∈ treeSphere hG x₀ n ∧ e.2 ∈ treeSuccessors hG x₀ e.1 := by
  classical
  simp only [boundaryEdges, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ h ▸ ⟨hx, hy⟩,
    fun ⟨hx, hy⟩ ↦ ⟨e.1, hx, e.2, hy, Prod.ext rfl rfl⟩⟩

/-- The edge sets $L_n$ and boundary edges between $W_n$ and $W_{n+1}$ are disjoint. -/
theorem disjoint_treeBallEdges_boundaryEdges (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    Disjoint (treeBallEdges hG x₀ n) (boundaryEdges hG x₀ n) := by
  rw [Finset.disjoint_left]; intro e he1 he2
  obtain ⟨_, hy, _, _⟩ := mem_treeBallEdges_iff.mp he1
  obtain ⟨hx, hsucc⟩ := mem_boundaryEdges_iff.mp he2
  rw [mem_treeBall_iff] at hy; rw [mem_treeSphere_iff] at hx
  obtain ⟨_, hd⟩ := mem_treeSuccessors_iff.mp hsucc; omega

/-- Edge decomposition $L_{n+1} = L_n \cup \{(x, y) : x \in W_n,\, y \in S(x)\}$. -/
theorem treeBallEdges_succ_eq_union [DecidableEq V] (hG : G.IsTree) [G.LocallyFinite]
    (x₀ : V) (n : ℕ) :
    treeBallEdges hG x₀ (n + 1) = treeBallEdges hG x₀ n ∪ boundaryEdges hG x₀ n := by
  ext e; simp only [mem_treeBallEdges_iff, Finset.mem_union, mem_boundaryEdges_iff,
    mem_treeBall_iff, mem_treeSphere_iff, mem_treeSuccessors_iff]
  constructor
  · rintro ⟨_, h2, hadj, hd⟩
    rcases Nat.lt_or_eq_of_le h2 with hlt | heq
    · exact Or.inl ⟨by omega, by omega, hadj, hd⟩
    · exact Or.inr ⟨by omega, hadj, hd⟩
  · rintro (⟨h1, h2, hadj, hd⟩ | ⟨h1, hadj, hd⟩) <;> exact ⟨by omega, by omega, hadj, hd⟩

/-- Non-vacuity witness: for every $k \in \mathbb{N}$, the free product of $(k + 1)$ involutions
equipped with its Cayley graph is a locally finite $(k + 1)$-regular tree. -/
theorem exists_cayleyTree_witness (k : ℕ) :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (_ : V),
      G.IsTree ∧ G.IsRegularOfDegree (k + 1) := by
  refine ⟨Group.InvolutionFreeProduct (Fin (k + 1)),
    SimpleGraph.involutionCayleyTree (Fin (k + 1)),
    SimpleGraph.instLocallyFiniteInvolutionCayleyTree, 1,
    SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)), ?_⟩
  simpa using SimpleGraph.isRegularOfDegree_involutionCayleyTree (α := Fin (k + 1))

end CayleyTree

/-! ### Spin Configurations $\Omega = [0,1]^V$ and Metric $\rho$ -/

section ConfigurationSpace

/-- The space $\Omega = [0, 1]^V$ of all spin configurations on the vertex set $V$. -/
abbrev ConfigSpace (V : Type*) := V → UnitInterval

/-- The space $\Omega_A = [0, 1]^A$ of finite-volume spin configurations on $A \subseteq V$. -/
abbrev FiniteConfig {V : Type*} (A : Finset V) := A → UnitInterval

/-- The $n$-th summand $2^{-n} \mathbf{1}_{\sigma(x_n) \ne \sigma'(x_n)}$ of the configuration
metric $\rho$. -/
noncomputable def configMetricTerm {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * if σ (e n) = σ' (e n) then 0 else 1

/-- The cylinder metric
$\rho(\sigma, \sigma') = \sum_{n \ge 0} 2^{-n} \mathbf{1}_{\sigma(x_n) \ne \sigma'(x_n)}$ on
$\Omega = [0,1]^V$ relative to an enumeration $e : \mathbb{N} \simeq V$. -/
noncomputable def configMetric {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) : ℝ :=
  ∑' n : ℕ, configMetricTerm e σ σ' n

private lemma configMetricTerm_nonneg {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) (n : ℕ) :
    0 ≤ configMetricTerm e σ σ' n := by unfold configMetricTerm; split_ifs <;> positivity

private lemma configMetricTerm_le_pow {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) (n : ℕ) :
    configMetricTerm e σ σ' n ≤ (2 : ℝ)⁻¹ ^ n := by unfold configMetricTerm; split_ifs <;> simp

/-- Summability of the series defining `configMetric`. -/
theorem summable_configMetricTerm {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) :
    Summable (configMetricTerm e σ σ') :=
  Summable.of_nonneg_of_le (configMetricTerm_nonneg e σ σ') (configMetricTerm_le_pow e σ σ')
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

/-- Nonnegativity of `configMetric`. -/
theorem configMetric_nonneg {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) :
    0 ≤ configMetric e σ σ' := tsum_nonneg (configMetricTerm_nonneg e σ σ')

/-- Zero self-distance for `configMetric`. -/
@[simp] theorem configMetric_self {V : Type*} (e : ℕ ≃ V) (σ : ConfigSpace V) :
    configMetric e σ σ = 0 := by simp [configMetric, configMetricTerm]

/-- Symmetry of `configMetric`. -/
theorem configMetric_comm {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) :
    configMetric e σ σ' = configMetric e σ' σ := by
  unfold configMetric configMetricTerm; congr 1 with n
  by_cases h : σ (e n) = σ' (e n) <;> simp [h, Ne.symm]

/-- Triangle inequality for `configMetric`. -/
theorem configMetric_triangle {V : Type*} (e : ℕ ≃ V) (σ₁ σ₂ σ₃ : ConfigSpace V) :
    configMetric e σ₁ σ₃ ≤ configMetric e σ₁ σ₂ + configMetric e σ₂ σ₃ := by
  rw [configMetric, configMetric, configMetric,
    ← (summable_configMetricTerm e σ₁ σ₂).tsum_add (summable_configMetricTerm e σ₂ σ₃)]
  refine (summable_configMetricTerm e σ₁ σ₃).tsum_le_tsum (fun n ↦ ?_)
    ((summable_configMetricTerm e σ₁ σ₂).add (summable_configMetricTerm e σ₂ σ₃))
  simp only [configMetricTerm]
  have h1 : (if σ₁ (e n) = σ₃ (e n) then (0 : ℝ) else 1) ≤
      (if σ₁ (e n) = σ₂ (e n) then 0 else 1) + (if σ₂ (e n) = σ₃ (e n) then 0 else 1) := by
    split_ifs <;> simp_all
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) n]

/-- Identity of indiscernibles for `configMetric`:
$\rho(\sigma, \sigma') = 0 \iff \sigma = \sigma'$. -/
theorem configMetric_eq_zero_iff {V : Type*} (e : ℕ ≃ V) (σ σ' : ConfigSpace V) :
    configMetric e σ σ' = 0 ↔ σ = σ' := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ configMetric_self e σ⟩
  funext x; obtain ⟨n, rfl⟩ := e.surjective x
  have hn : configMetricTerm e σ σ' n = 0 :=
    le_antisymm (h0 ▸ (summable_configMetricTerm e σ σ').le_tsum n
      (fun m _ ↦ configMetricTerm_nonneg e σ σ' m)) (configMetricTerm_nonneg e σ σ' n)
  simp only [configMetricTerm, mul_eq_zero, pow_eq_zero_iff', inv_eq_zero, OfNat.ofNat_ne_zero,
    ne_eq, false_and, false_or] at hn
  by_contra hne; simp [hne] at hn

end ConfigurationSpace

/-! ### Finite-Volume Hamiltonian, Partition Function, and Gibbs Distributions $\mu^{(n)}$ -/

section FiniteVolumeGibbs

/-- Lebesgue measure restricted to the compact unit interval $[0, 1]$. -/
noncomputable def unitSpinMeasure : Measure UnitInterval := (volume : Measure ℝ).comap Subtype.val

/-- The product Lebesgue probability measure $\lambda_A$ on $\Omega_A = [0, 1]^A$. -/
noncomputable def finiteSpinMeasure {V : Type*} (A : Finset V) : Measure (FiniteConfig A) :=
  Measure.pi fun _ : A ↦ unitSpinMeasure

private instance instIsProbabilityMeasureUnitSpinMeasure : IsProbabilityMeasure unitSpinMeasure :=
  ⟨by rw [unitSpinMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    Subtype.coe_image_univ, Real.volume_Icc]; norm_num⟩

private instance instIsOpenPosMeasureUnitSpinMeasure : unitSpinMeasure.IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [unitSpinMeasure, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.1 hU
  have hne : (W ∩ Set.Ioo (0 : ℝ) 1).Nonempty :=
    mem_closure_iff.1 ((closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)).symm ▸ x₀.2) W hW_open hx₀
  refine (((hW_open.inter isOpen_Ioo).measure_pos volume hne).trans_le (measure_mono ?_)).ne'
  rintro y ⟨hyW, hyIoo⟩; exact ⟨⟨y, Set.Ioo_subset_Icc_self hyIoo⟩, hyW, rfl⟩

/-- The finite-volume reference product measure $\lambda_A$ is a probability measure. -/
instance instIsProbabilityMeasureFiniteSpinMeasure {V : Type*} (A : Finset V) :
    IsProbabilityMeasure (finiteSpinMeasure A) := Measure.pi.instIsProbabilityMeasure _

private instance instIsOpenPosMeasureFiniteSpinMeasure {V : Type*} (A : Finset V) :
    (finiteSpinMeasure A).IsOpenPosMeasure := by
  classical
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  obtain ⟨I, u, h⟩ := isOpen_pi_iff.mp hU x hx
  let v : A → Set UnitInterval := fun a ↦ if a ∈ I then u a else Set.univ
  have hv_open : ∀ a, IsOpen (v a) := fun a ↦ by
    by_cases ha : a ∈ I
    · simp [v, ha, (h.1 a ha).1]
    · simp [v, ha]
  have hxv : ∀ a, x a ∈ v a := fun a ↦ by
    by_cases ha : a ∈ I
    · simp [v, ha, (h.1 a ha).2]
    · simp [v, ha]
  have hvU : Set.pi Set.univ v ⊆ U := fun y hy ↦ h.2 fun a ha ↦ by
    have hya : y a ∈ v a := hy a trivial
    simpa [v, Finset.mem_coe.mp ha] using hya
  intro hU_zero
  have hzero : finiteSpinMeasure A (Set.pi Set.univ v) = 0 := measure_mono_null hvU hU_zero
  rw [finiteSpinMeasure, Measure.pi_pi, Finset.prod_eq_zero_iff] at hzero
  obtain ⟨a, _, ha0⟩ := hzero
  exact ((hv_open a).measure_pos unitSpinMeasure ⟨x a, hxv a⟩).ne' ha0

/-- Bridge between Bochner integration against `unitSpinMeasure` and the interval integral
$\int_0^1 g(\mathrm{proj}_{[0,1]}(u))\,du$. -/
theorem integral_unitSpinMeasure_eq_intervalIntegral (g : UnitInterval → ℝ) :
    ∫ t : UnitInterval, g t ∂unitSpinMeasure =
      ∫ u in (0 : ℝ)..1, g (Set.projIcc 0 1 zero_le_one u) := by
  have h1 := MeasureTheory.integral_subtype_comap (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    measurableSet_Icc (fun u : ℝ ↦ g (Set.projIcc 0 1 zero_le_one u))
  simp only [Set.projIcc_val] at h1
  rw [unitSpinMeasure, h1, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

private lemma continuous_sum_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prod_finset {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∏ i ∈ s, f i a := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

/-- The finite-volume Hamiltonian
$H_n(\sigma_n) = -J \sum_{\langle x, y \rangle \in L_n} \xi_{\sigma_n(x), \sigma_n(y)}$ on
$\Omega_{V_n}$. -/
noncomputable def finiteHamiltonian (J : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ)) (n : ℕ)
    (σ : FiniteConfig (treeBall hG x₀ n)) : ℝ :=
  -J * ∑ e ∈ (treeBallEdges hG x₀ n).attach,
    ξ (σ ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
      σ ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩)

/-- Boundary field sum $\sum_{x \in W_n} h_{\sigma_n(x), x}$ on $W_n$ for $n \ge 1$. -/
noncomputable def boundarySum (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) {n : ℕ} (hn : 1 ≤ n)
    (σ : FiniteConfig (treeBall hG x₀ n)) : ℝ :=
  ∑ x ∈ (treeSphere hG x₀ n).attach,
    h ⟨x.1, ne_root_of_mem_treeSphere hn x.2⟩ (σ ⟨x.1, treeSphere_subset_treeBall hG x₀ n x.2⟩)

variable (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
  (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))

/-- The Boltzmann exponent $-\beta H_n(\sigma_n) + \sum_{x \in W_n} h_{\sigma_n(x), x}$ on
$\Omega_{V_n}$ for $n \ge 1$. -/
noncomputable def gibbsExponent {n : ℕ} (hn : 1 ≤ n) (σ : FiniteConfig (treeBall hG x₀ n)) : ℝ :=
  -β * finiteHamiltonian hG x₀ J ξ n σ + boundarySum hG x₀ h hn σ

/-- The unnormalized Boltzmann weight
$\exp(-\beta H_n(\sigma_n) + \sum_{x \in W_n} h_{\sigma_n(x), x})$ on $\Omega_{V_n}$. -/
noncomputable def boltzmannWeight {n : ℕ} (hn : 1 ≤ n) (σ : FiniteConfig (treeBall hG x₀ n)) : ℝ :=
  Real.exp (gibbsExponent hG x₀ J β ξ h hn σ)

/-- The finite-volume partition function
$Z_n = \int_{\Omega_{V_n}} \exp(-\beta H_n(\sigma_n) + \sum_{x \in W_n} h_{\sigma_n(x), x})\,
d\lambda_{V_n}(\sigma_n)$. -/
noncomputable def partitionFun (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  MeasureTheory.gibbsPartition (finiteSpinMeasure (treeBall hG x₀ n)) 1
    (-gibbsExponent hG x₀ J β ξ h hn)

/-- Integral representation of `partitionFun`. -/
theorem partitionFun_eq_integral (n : ℕ) (hn : 1 ≤ n) :
    partitionFun hG x₀ J β ξ h n hn =
      ∫ σ, boltzmannWeight hG x₀ J β ξ h hn σ ∂finiteSpinMeasure (treeBall hG x₀ n) := by
  simp only [partitionFun, MeasureTheory.gibbsPartition_def, boltzmannWeight, one_mul]
  congr 1 with σ; simp

private lemma continuous_boltzmannWeight {n : ℕ} (hn : 1 ≤ n) :
    Continuous (boltzmannWeight hG x₀ J β ξ h hn) := by
  unfold boltzmannWeight gibbsExponent finiteHamiltonian boundarySum
  refine Real.continuous_exp.comp ((continuous_const.mul (continuous_const.mul
    (continuous_sum_finset (α := FiniteConfig (treeBall hG x₀ n)) _ _ fun e _ ↦
      ξ.continuous.comp ((continuous_apply _).prodMk (continuous_apply _))))).add
    (continuous_sum_finset (α := FiniteConfig (treeBall hG x₀ n)) _ _ fun x _ ↦
      (h _).continuous.comp (continuous_apply _)))

private lemma integrable_boltzmannWeight {n : ℕ} (hn : 1 ≤ n) :
    Integrable (boltzmannWeight hG x₀ J β ξ h hn) (finiteSpinMeasure (treeBall hG x₀ n)) :=
  (continuous_boltzmannWeight hG x₀ J β ξ h hn).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The finite-volume partition function $Z_n$ is strictly positive for every $n \ge 1$. -/
theorem partitionFun_pos (n : ℕ) (hn : 1 ≤ n) : 0 < partitionFun hG x₀ J β ξ h n hn := by
  rw [partitionFun]; refine MeasureTheory.gibbsPartition_pos ?_
  convert integrable_boltzmannWeight hG x₀ J β ξ h hn using 2 with σ; simp [boltzmannWeight]

/-- The finite-volume Gibbs probability distribution $\mu^{(n)}$ on $\Omega_{V_n}$ for $n \ge 1$.
-/
noncomputable def gibbsFiniteMeasure (n : ℕ) (hn : 1 ≤ n) :
    Measure (FiniteConfig (treeBall hG x₀ n)) :=
  MeasureTheory.gibbsMeasure (finiteSpinMeasure (treeBall hG x₀ n)) 1
    (-gibbsExponent hG x₀ J β ξ h hn)

/-- Each finite-volume Gibbs distribution $\mu^{(n)}$ ($n \ge 1$) is a probability measure. -/
instance isProbabilityMeasure_gibbsFiniteMeasure (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (gibbsFiniteMeasure hG x₀ J β ξ h n hn) := by
  rw [gibbsFiniteMeasure]; refine MeasureTheory.isProbabilityMeasure_gibbsMeasure ?_
  convert integrable_boltzmannWeight hG x₀ J β ξ h hn using 2 with σ; simp [boltzmannWeight]

/-- Evaluation of $\mu^{(n)}$ on any set $S \subseteq \Omega_{V_n}$. -/
theorem gibbsFiniteMeasure_apply (n : ℕ) (hn : 1 ≤ n) (S : Set (FiniteConfig (treeBall hG x₀ n))) :
    gibbsFiniteMeasure hG x₀ J β ξ h n hn S =
      ∫⁻ σ in S,
        ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h hn σ / partitionFun hG x₀ J β ξ h n hn)
          ∂finiteSpinMeasure (treeBall hG x₀ n) := by
  rw [gibbsFiniteMeasure, MeasureTheory.gibbsMeasure_apply, partitionFun]
  congr 1; funext σ; simp [boltzmannWeight]

end FiniteVolumeGibbs

/-! ### Kolmogorov Extension Theorem (`Kol`) & Splitting Gibbs Measures -/

section KolmogorovAndSplitting

/-- **Kolmogorov Extension Theorem (Theorem `Kol`)**: any projective family of probability
measures on standard Borel coordinate spaces indexed by an arbitrary type $\iota$ admits a unique
projective limit probability measure on $\prod_{t \in \iota} \Omega_t$. -/
theorem kolmogorov_extension_theorem {ι : Type*} (Ω : ι → Type*)
    [∀ t, MeasurableSpace (Ω t)] [∀ t, StandardBorelSpace (Ω t)]
    (P : ∀ J : Finset ι, Measure (∀ j : J, Ω j))
    [∀ J, IsProbabilityMeasure (P J)]
    (hP : MeasureTheory.IsProjectiveMeasureFamily P) :
    ∃! μ : Measure (∀ t, Ω t),
      IsProbabilityMeasure μ ∧ MeasureTheory.IsProjectiveLimit μ P := by
  obtain ⟨μ, hlim, huniq⟩ := MeasureTheory.existsUnique_isProjectiveLimit P hP
  exact ⟨μ, ⟨hlim.isProbabilityMeasure, hlim⟩, fun ν hν ↦ huniq ν hν.2⟩

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

/-- Coordinate restriction from $\Omega_{V_n}$ to $\Omega_{V_m}$ for $m \le n$. -/
noncomputable def restrictBallSub {m n : ℕ} (hmn : m ≤ n)
    (σ : FiniteConfig (treeBall hG x₀ n)) : FiniteConfig (treeBall hG x₀ m) :=
  fun x ↦ σ ⟨x.1, treeBall_mono hG x₀ hmn x.2⟩

private lemma measurable_restrictBallSub {m n : ℕ} (hmn : m ≤ n) :
    Measurable (restrictBallSub hG x₀ hmn) :=
  measurable_pi_iff.mpr fun x ↦
    measurable_pi_apply (⟨x.1, treeBall_mono hG x₀ hmn x.2⟩ : treeBall hG x₀ n)

/-- Coordinate restriction from full configurations $\Omega = [0,1]^V$ to $\Omega_{V_n}$. -/
noncomputable def restrictBall (n : ℕ) : ConfigSpace V → FiniteConfig (treeBall hG x₀ n) :=
  (treeBall hG x₀ n).restrict

variable (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
  (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))

/-- Compatibility condition `e4`: $\pi_{V_n}(\mu^{(n+1)}) = \mu^{(n)}$ for every $n \ge 1$. -/
def IsCompatibleGibbsFamily : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n),
    (gibbsFiniteMeasure hG x₀ J β ξ h (n + 1) (Nat.succ_pos n)).map
        (restrictBallSub hG x₀ (Nat.le_succ n)) =
      gibbsFiniteMeasure hG x₀ J β ξ h n hn

/-- A probability measure $\mu$ on $\Omega = [0,1]^V$ is a *splitting Gibbs measure* if its
marginal on $V_n$ coincides with $\mu^{(n)}$ for every $n \ge 1$. -/
def IsSplittingGibbsMeasure (μ : Measure (ConfigSpace V)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (n : ℕ) (hn : 1 ≤ n),
      μ.map (restrictBall hG x₀ n) = gibbsFiniteMeasure hG x₀ J β ξ h n hn

private lemma map_restrictBallSub_of_le (hcompat : IsCompatibleGibbsFamily hG x₀ J β ξ h)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (gibbsFiniteMeasure hG x₀ J β ξ h n (hm.trans hmn)).map (restrictBallSub hG x₀ hmn) =
      gibbsFiniteMeasure hG x₀ J β ξ h m hm := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero =>
    have hid : restrictBallSub hG x₀ (Nat.le_add_right m 0) = id := funext fun _ ↦ rfl
    simp [hid]
  | succ d ih =>
    have h1 : restrictBallSub hG x₀ (Nat.le_add_right m (d + 1)) =
        restrictBallSub hG x₀ (Nat.le_add_right m d) ∘
          restrictBallSub hG x₀ (Nat.le_succ (m + d)) := funext fun _ ↦ rfl
    rw [h1, ← Measure.map_map (measurable_restrictBallSub hG x₀ _)
      (measurable_restrictBallSub hG x₀ _)]
    exact (congrArg (Measure.map _) (hcompat (m + d) (by omega))).trans (ih (by omega))

omit hG [G.LocallyFinite] J β ξ h in
private noncomputable def finsetRadius (G : SimpleGraph V) (x₀ : V) (J' : Finset V) : ℕ :=
  max 1 (J'.sup (G.dist x₀))

omit hG [G.LocallyFinite] J β ξ h in
private lemma one_le_finsetRadius (G : SimpleGraph V) (x₀ : V) (J' : Finset V) :
    1 ≤ finsetRadius G x₀ J' := le_max_left _ _

omit J β ξ h in
private lemma subset_treeBall_finsetRadius (J' : Finset V) :
    J' ⊆ treeBall hG x₀ (finsetRadius G x₀ J') := fun _ hx ↦
  mem_treeBall_iff.mpr ((Finset.le_sup (f := G.dist x₀) hx).trans (le_max_right _ _))

/-- Coordinate projection from $\Omega_A$ to $\Omega_{J'}$ for $J' \subseteq A$. -/
def restrictSubset {V : Type*} {J' A : Finset V} (hsub : J' ⊆ A) (σ : FiniteConfig A) :
    FiniteConfig J' := fun x ↦ σ ⟨x.1, hsub x.2⟩

omit hG [G.LocallyFinite] x₀ J β ξ h in
private lemma measurable_restrictSubset {J' A : Finset V} (hsub : J' ⊆ A) :
    Measurable (restrictSubset hsub) :=
  measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (⟨x.1, hsub x.2⟩ : A)

private noncomputable def ballProjectiveFamily (J' : Finset V) : Measure (FiniteConfig J') :=
  (gibbsFiniteMeasure hG x₀ J β ξ h (finsetRadius G x₀ J') (one_le_finsetRadius G x₀ J')).map
    (restrictSubset (subset_treeBall_finsetRadius hG x₀ J'))

private instance isProbabilityMeasure_ballProjectiveFamily (J' : Finset V) :
    IsProbabilityMeasure (ballProjectiveFamily hG x₀ J β ξ h J') :=
  (Measure.isProbabilityMeasure_map_iff (measurable_restrictSubset _).aemeasurable).mpr
    inferInstance

private lemma isProjectiveMeasureFamily_ballProjectiveFamily
    (hcompat : IsCompatibleGibbsFamily hG x₀ J β ξ h) :
    MeasureTheory.IsProjectiveMeasureFamily (α := fun _ : V ↦ UnitInterval)
      (ballProjectiveFamily hG x₀ J β ξ h) := by
  intro J' I' hIJ
  let N := max (finsetRadius G x₀ I') (finsetRadius G x₀ J')
  have hI := map_restrictBallSub_of_le hG x₀ J β ξ h hcompat (n := N)
    (one_le_finsetRadius G x₀ I') (le_max_left _ _)
  have hJ := map_restrictBallSub_of_le hG x₀ J β ξ h hcompat (n := N)
    (one_le_finsetRadius G x₀ J') (le_max_right _ _)
  unfold ballProjectiveFamily
  rw [← hI, ← hJ,
    Measure.map_map (measurable_restrictSubset _) (measurable_restrictBallSub hG x₀ _),
    Measure.map_map (measurable_restrictSubset _) (measurable_restrictBallSub hG x₀ _)]
  change _ = Measure.map (restrictSubset hIJ) _
  rw [Measure.map_map (measurable_restrictSubset hIJ)
    ((measurable_restrictSubset _).comp (measurable_restrictBallSub hG x₀ _))]
  rfl

private lemma ballProjectiveFamily_treeBall (hcompat : IsCompatibleGibbsFamily hG x₀ J β ξ h)
    (n : ℕ) (hn : 1 ≤ n) :
    ballProjectiveFamily hG x₀ J β ξ h (treeBall hG x₀ n) =
      gibbsFiniteMeasure hG x₀ J β ξ h n hn := by
  let N := max n (finsetRadius G x₀ (treeBall hG x₀ n))
  have h1 := map_restrictBallSub_of_le hG x₀ J β ξ h hcompat (n := N)
    (one_le_finsetRadius G x₀ (treeBall hG x₀ n)) (le_max_right _ _)
  have h2 := map_restrictBallSub_of_le hG x₀ J β ξ h hcompat (n := N) hn (le_max_left _ _)
  unfold ballProjectiveFamily
  rw [← h1, ← h2,
    Measure.map_map (measurable_restrictSubset _) (measurable_restrictBallSub hG x₀ _)]
  rfl

/-- If the finite-volume Gibbs distributions $\{\mu^{(n)}\}_{n \ge 1}$ are compatible, then there
exists a unique splitting Gibbs measure $\mu$ on $\Omega = [0,1]^V$. -/
theorem existsUnique_splittingGibbsMeasure_of_compatible
    (hcompat : IsCompatibleGibbsFamily hG x₀ J β ξ h) :
    ∃! μ : Measure (ConfigSpace V), IsSplittingGibbsMeasure hG x₀ J β ξ h μ := by
  have hP := isProjectiveMeasureFamily_ballProjectiveFamily hG x₀ J β ξ h hcompat
  obtain ⟨μ, ⟨hprob, hlim⟩, huniq⟩ :=
    kolmogorov_extension_theorem (fun _ : V ↦ UnitInterval)
      (ballProjectiveFamily hG x₀ J β ξ h) hP
  refine ⟨μ, ⟨hprob, fun n hn ↦ ?_⟩, fun ν ⟨_, hν⟩ ↦ huniq ν ⟨‹_›, fun J' ↦ ?_⟩⟩
  · rw [restrictBall, hlim (treeBall hG x₀ n),
      ballProjectiveFamily_treeBall hG x₀ J β ξ h hcompat n hn]
  · have hsub := subset_treeBall_finsetRadius hG x₀ J'
    have hcomp : J'.restrict =
        restrictSubset hsub ∘ restrictBall hG x₀ (finsetRadius G x₀ J') := funext fun _ ↦ rfl
    rw [hcomp, ← Measure.map_map (measurable_restrictSubset hsub) (Finset.measurable_restrict _),
      hν _ (one_le_finsetRadius G x₀ J')]
    rfl

end KolmogorovAndSplitting

/-! ### Boundary Integral Equation (Proposition `p1`) & Translation-Invariant Case -/

section PropositionP1

/-- The boundary function $f(t, x) = \exp(h_{t, x} - h_{0, x})$ associated with $h$. -/
noncomputable def boundaryFunc {V : Type*} {x₀ : V}
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (x : {x : V // x ≠ x₀}) (t : UnitInterval) : ℝ :=
  Real.exp (h x t - h x ⟨0, by norm_num⟩)

/-- The Boltzmann interaction kernel $K(t, u) = \exp(J \beta \xi(t, u))$ on $[0,1]^2$. -/
noncomputable def interactionKernel (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ)) :
    C(UnitInterval × UnitInterval, ℝ) where
  toFun p := Real.exp (J * β * ξ p)
  continuous_toFun := Real.continuous_exp.comp (continuous_const.mul ξ.continuous)

@[simp] theorem interactionKernel_apply (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (t u : UnitInterval) : interactionKernel J β ξ (t, u) = Real.exp (J * β * ξ (t, u)) := rfl

/-- The Boltzmann kernel $K(t, u) = \exp(J \beta \xi(t, u))$ is strictly positive everywhere. -/
theorem interactionKernel_pos (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (t u : UnitInterval) : 0 < interactionKernel J β ξ (t, u) := Real.exp_pos _

private noncomputable def childIntegralFactor {V : Type*} {x₀ : V} (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (y : {y : V // y ≠ x₀}) (t : UnitInterval) : ℝ :=
  ∫ u : UnitInterval, Real.exp (J * β * ξ (t, u) + h y u) ∂unitSpinMeasure

private lemma childIntegralFactor_pos {V : Type*} {x₀ : V} (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (y : {y : V // y ≠ x₀}) (t : UnitInterval) : 0 < childIntegralFactor J β ξ h y t := by
  rw [childIntegralFactor, integral_unitSpinMeasure_eq_intervalIntegral]
  refine intervalIntegral_unit_pos_of_continuous ?_ (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨0, by norm_num, Real.exp_pos _⟩
  exact Real.continuous_exp.comp ((continuous_const.mul
    (ξ.continuous.comp (continuous_const.prodMk continuous_projIcc))).add
    ((h y).continuous.comp continuous_projIcc))

private lemma continuous_childIntegralFactor {V : Type*} {x₀ : V} (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (y : {y : V // y ≠ x₀}) : Continuous (childIntegralFactor J β ξ h y) := by
  have heq : childIntegralFactor J β ξ h y = fun t : UnitInterval ↦
      ∫ u in (0 : ℝ)..1, Real.exp (J * β * ξ (t, Set.projIcc 0 1 zero_le_one u) +
        h y (Set.projIcc 0 1 zero_le_one u)) :=
    funext fun _ ↦ integral_unitSpinMeasure_eq_intervalIntegral _
  rw [heq]
  have hcont : Continuous (fun p : UnitInterval × ℝ ↦
      Real.exp (J * β * ξ (p.1, Set.projIcc 0 1 zero_le_one p.2) +
        h y (Set.projIcc 0 1 zero_le_one p.2))) :=
    Real.continuous_exp.comp ((continuous_const.mul
      (ξ.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))).add
      ((h y).continuous.comp (continuous_projIcc.comp continuous_snd)))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont 0 1

private lemma childIntegralFactor_eq_kernel_mul_boundaryFunc {V : Type*} {x₀ : V} (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (y : {y : V // y ≠ x₀}) (t : UnitInterval) :
    childIntegralFactor J β ξ h y t =
      Real.exp (h y ⟨0, by norm_num⟩) *
        ∫ u in (0 : ℝ)..1, Real.exp (J * β * ξ (t, Set.projIcc 0 1 zero_le_one u)) *
          boundaryFunc h y (Set.projIcc 0 1 zero_le_one u) := by
  rw [childIntegralFactor, integral_unitSpinMeasure_eq_intervalIntegral,
    ← intervalIntegral.integral_const_mul]
  congr 1 with u; simp only [boundaryFunc]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

variable {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite] (x₀ : V)

private noncomputable def sphereFactor (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (x : V) (t : UnitInterval) : ℝ :=
  ∏ y ∈ (treeSuccessors hG x₀ x).attach,
    childIntegralFactor J β ξ h ⟨y.1, treeSuccessors_ne_root y.2⟩ t

private lemma sphereFactor_pos (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (x : V) (t : UnitInterval) :
    0 < sphereFactor hG x₀ J β ξ h x t :=
  Finset.prod_pos fun _ _ ↦ childIntegralFactor_pos J β ξ h _ t

private noncomputable def marginalDensity (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (n : ℕ)
    (σ : FiniteConfig (treeBall hG x₀ n)) : ℝ :=
  Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σ) *
    ∏ x ∈ (treeSphere hG x₀ n).attach,
      sphereFactor hG x₀ J β ξ h x.1 (σ ⟨x.1, treeSphere_subset_treeBall hG x₀ n x.2⟩)

private lemma continuous_marginalDensity (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (n : ℕ) :
    Continuous (marginalDensity hG x₀ J β ξ h n) := by
  refine (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    (continuous_sum_finset (α := FiniteConfig (treeBall hG x₀ n)) _ _ fun _ _ ↦
      ξ.continuous.comp ((continuous_apply _).prodMk (continuous_apply _)))))).mul ?_
  exact continuous_prod_finset (α := FiniteConfig (treeBall hG x₀ n)) _ _ fun _ _ ↦
    continuous_prod_finset (α := FiniteConfig (treeBall hG x₀ n)) _ _ fun _ _ ↦
      (continuous_childIntegralFactor J β ξ h _).comp (continuous_apply _)

private lemma treeParent_mem_treeBall_of_mem_sphere {n : ℕ} {y : V}
    (hy : y ∈ treeSphere hG x₀ (n + 1)) : hG.treeParent x₀ y ∈ treeBall hG x₀ n := by
  have hy0 := ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) hy
  have hpar := hG.vertexLength_treeParent_add_one (o := x₀) hy0
  rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, mem_treeSphere_iff.mp hy] at hpar
  rw [mem_treeBall_iff]; omega

private noncomputable def mergeBallSphere (n : ℕ)
    (p : FiniteConfig (treeBall hG x₀ n) × FiniteConfig (treeSphere hG x₀ (n + 1))) :
    FiniteConfig (treeBall hG x₀ (n + 1)) := fun z ↦ by
  classical
  exact if hz : z.1 ∈ treeBall hG x₀ n then p.1 ⟨z.1, hz⟩
  else p.2 ⟨z.1, (Finset.mem_union.mp (treeBall_succ_eq_union hG x₀ n ▸ z.2)).resolve_left hz⟩

private lemma restrictBallSub_mergeBallSphere (n : ℕ)
    (p : FiniteConfig (treeBall hG x₀ n) × FiniteConfig (treeSphere hG x₀ (n + 1))) :
    restrictBallSub hG x₀ (Nat.le_succ n) (mergeBallSphere hG x₀ n p) = p.1 := by
  classical ext x; dsimp only [restrictBallSub, mergeBallSphere]; simp [x.2]

private lemma continuous_mergeBallSphere (n : ℕ) : Continuous (mergeBallSphere hG x₀ n) := by
  classical
  refine continuous_pi fun z ↦ ?_; dsimp only [mergeBallSphere]
  split_ifs; · exact (continuous_apply _).comp continuous_fst
  · exact (continuous_apply _).comp continuous_snd

private lemma measurePreserving_mergeBallSphere (n : ℕ) :
    MeasurePreserving (mergeBallSphere hG x₀ n)
      ((finiteSpinMeasure (treeBall hG x₀ n)).prod (finiteSpinMeasure (treeSphere hG x₀ (n + 1))))
      (finiteSpinMeasure (treeBall hG x₀ (n + 1))) := by
  classical
  have hm := (continuous_mergeBallSphere hG x₀ n).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s1 : ∀ x : treeBall hG x₀ n, Set UnitInterval := fun x ↦
    s ⟨x.1, treeBall_mono hG x₀ (Nat.le_succ n) x.2⟩
  let s2 : ∀ y : treeSphere hG x₀ (n + 1), Set UnitInterval := fun y ↦
    s ⟨y.1, treeSphere_subset_treeBall hG x₀ (n + 1) y.2⟩
  have hpre : mergeBallSphere hG x₀ n ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ s1) ×ˢ (Set.pi Set.univ s2) := by
    ext ⟨σ, η⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
      mergeBallSphere, s1, s2]
    refine ⟨fun hall ↦ ⟨fun x ↦ ?_, fun y ↦ ?_⟩, fun ⟨h1, h2⟩ z ↦ ?_⟩
    · simpa [x.2] using hall ⟨x.1, treeBall_mono hG x₀ (Nat.le_succ n) x.2⟩
    · have hnot : y.1 ∉ treeBall hG x₀ n :=
        Finset.disjoint_right.mp (disjoint_treeBall_treeSphere_succ hG x₀ n) y.2
      simpa [hnot] using hall ⟨y.1, treeSphere_subset_treeBall hG x₀ (n + 1) y.2⟩
    · split_ifs with hz; · exact h1 ⟨z.1, hz⟩
      · exact h2 ⟨z.1, (Finset.mem_union.mp (treeBall_succ_eq_union hG x₀ n ▸ z.2)).resolve_left hz⟩
  rw [hpre, Measure.prod_prod, finiteSpinMeasure, finiteSpinMeasure, Measure.pi_pi, Measure.pi_pi]
  have hp1 : (∏ x : treeBall hG x₀ n, unitSpinMeasure (s1 x)) =
      ∏ x ∈ treeBall hG x₀ n,
        if hx : x ∈ treeBall hG x₀ (n + 1) then unitSpinMeasure (s ⟨x, hx⟩) else 1 := by
    rw [← Finset.prod_coe_sort (treeBall hG x₀ n)
      (fun x ↦ if hx : x ∈ treeBall hG x₀ (n + 1) then unitSpinMeasure (s ⟨x, hx⟩) else 1)]
    exact Finset.prod_congr rfl fun x _ ↦ by simp [s1, treeBall_mono hG x₀ (Nat.le_succ n) x.2]
  have hp2 : (∏ y : treeSphere hG x₀ (n + 1), unitSpinMeasure (s2 y)) =
      ∏ y ∈ treeSphere hG x₀ (n + 1),
        if hy : y ∈ treeBall hG x₀ (n + 1) then unitSpinMeasure (s ⟨y, hy⟩) else 1 := by
    rw [← Finset.prod_coe_sort (treeSphere hG x₀ (n + 1))
      (fun y ↦ if hy : y ∈ treeBall hG x₀ (n + 1) then unitSpinMeasure (s ⟨y, hy⟩) else 1)]
    exact Finset.prod_congr rfl fun y _ ↦ by simp [s2, treeSphere_subset_treeBall hG x₀ (n + 1) y.2]
  rw [hp1, hp2, ← Finset.prod_union (disjoint_treeBall_treeSphere_succ hG x₀ n),
    ← treeBall_succ_eq_union, ← Finset.prod_coe_sort (treeBall hG x₀ (n + 1))
      (fun z ↦ if hz : z ∈ treeBall hG x₀ (n + 1) then unitSpinMeasure (s ⟨z, hz⟩) else 1)]
  exact Finset.prod_congr rfl fun z _ ↦ by simp [z.2]

private lemma boltzmannWeight_mergeBallSphere (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (n : ℕ)
    (σ : FiniteConfig (treeBall hG x₀ n)) (η : FiniteConfig (treeSphere hG x₀ (n + 1))) :
    boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n (σ, η)) =
      Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σ) *
        ∏ y : treeSphere hG x₀ (n + 1),
          Real.exp (J * β * ξ (σ ⟨hG.treeParent x₀ y.1,
            treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, η y) +
            h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ (η y)) := by
  classical
  have h1 : ∀ x : treeBall hG x₀ n,
      mergeBallSphere hG x₀ n (σ, η) ⟨x.1, treeBall_mono hG x₀ (Nat.le_succ n) x.2⟩ = σ x :=
    fun x ↦ by simp [mergeBallSphere, x.2]
  have h2 : ∀ y : treeSphere hG x₀ (n + 1),
      mergeBallSphere hG x₀ n (σ, η) ⟨y.1, treeSphere_subset_treeBall hG x₀ (n + 1) y.2⟩ =
        η y := fun y ↦ by
    have hnot : y.1 ∉ treeBall hG x₀ n :=
      Finset.disjoint_right.mp (disjoint_treeBall_treeSphere_succ hG x₀ n) y.2
    simp [mergeBallSphere, hnot]
  let g : V × V → ℝ := fun e ↦
    if he : e ∈ treeBallEdges hG x₀ (n + 1) then
      ξ (mergeBallSphere hG x₀ n (σ, η) ⟨e.1, (mem_treeBallEdges_iff.mp he).1⟩,
        mergeBallSphere hG x₀ n (σ, η) ⟨e.2, (mem_treeBallEdges_iff.mp he).2.1⟩)
    else 0
  have hedge :
      (∑ e ∈ (treeBallEdges hG x₀ (n + 1)).attach,
        ξ (mergeBallSphere hG x₀ n (σ, η) ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
          mergeBallSphere hG x₀ n (σ, η) ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩)) =
      (∑ e ∈ (treeBallEdges hG x₀ n).attach,
        ξ (σ ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
          σ ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩)) +
      (∑ y : treeSphere hG x₀ (n + 1),
        ξ (σ ⟨hG.treeParent x₀ y.1, treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, η y)) := by
    have hatt :
        (∑ e ∈ (treeBallEdges hG x₀ (n + 1)).attach,
          ξ (mergeBallSphere hG x₀ n (σ, η) ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
            mergeBallSphere hG x₀ n (σ, η) ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩)) =
        ∑ e ∈ treeBallEdges hG x₀ (n + 1), g e := by
      refine Eq.trans ?_ (Finset.sum_attach (treeBallEdges hG x₀ (n + 1)) g)
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have he2 := e.2; dsimp only [g]; simp only [he2, ↓reduceDIte]
    rw [hatt, treeBallEdges_succ_eq_union,
      Finset.sum_union (disjoint_treeBallEdges_boundaryEdges hG x₀ n)]
    congr 1
    · rw [← Finset.sum_attach (treeBallEdges hG x₀ n) g]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have he1 : e.1 ∈ treeBallEdges hG x₀ (n + 1) :=
        treeBallEdges_succ_eq_union hG x₀ n ▸ Finset.mem_union_left _ e.2
      dsimp only [g]; simp only [he1, ↓reduceDIte]
      rw [h1 ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
        h1 ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩]
    · refine Finset.sum_bij (fun e he ↦ ⟨e.2, by
        obtain ⟨hx, hsucc⟩ := mem_boundaryEdges_iff.mp he
        exact treeSphere_succ_eq_biUnion hG x₀ n ▸ Finset.mem_biUnion.mpr ⟨e.1, hx, hsucc⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro e₁ he₁ e₂ he₂ h_eq
        have hy_eq : e₁.2 = e₂.2 := congrArg Subtype.val h_eq
        have hc₁ := hG.isChild_iff_adj_and_dist_eq.mpr
          (mem_treeSuccessors_iff.mp (mem_boundaryEdges_iff.mp he₁).2)
        have hc₂ := hG.isChild_iff_adj_and_dist_eq.mpr
          (mem_treeSuccessors_iff.mp (hy_eq ▸ (mem_boundaryEdges_iff.mp he₂).2))
        exact Prod.ext (hc₁.unique_parent hc₂) hy_eq
      · intro y _
        have hy0 := ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2
        obtain ⟨hadj, hdist⟩ :=
          hG.isChild_iff_adj_and_dist_eq.mp (hG.isChild_treeParent (o := x₀) hy0)
        refine ⟨(hG.treeParent x₀ y.1, y.1), mem_boundaryEdges_iff.mpr ⟨?_, ?_⟩, Subtype.ext rfl⟩
        · dsimp only; rw [mem_treeSphere_iff]; rw [mem_treeSphere_iff.mp y.2] at hdist; omega
        · exact mem_treeSuccessors_iff.mpr ⟨hadj, hdist⟩
      · intro e he
        have he1 : e ∈ treeBallEdges hG x₀ (n + 1) :=
          treeBallEdges_succ_eq_union hG x₀ n ▸ Finset.mem_union_right _ he
        have hc := hG.isChild_iff_adj_and_dist_eq.mpr
          (mem_treeSuccessors_iff.mp (mem_boundaryEdges_iff.mp he).2)
        have hp_eq : hG.treeParent x₀ e.2 = e.1 := hG.isAncestor_treeParent_of_isChild hc
        have hy_sp : e.2 ∈ treeSphere hG x₀ (n + 1) :=
          treeSphere_succ_eq_biUnion hG x₀ n ▸ Finset.mem_biUnion.mpr
            ⟨e.1, (mem_boundaryEdges_iff.mp he).1, (mem_boundaryEdges_iff.mp he).2⟩
        dsimp only [g]; simp only [he1, ↓reduceDIte]; rw [h2 ⟨e.2, hy_sp⟩]; congr 1
        refine Prod.ext ?_ rfl
        rw [h1 ⟨e.1, treeSphere_subset_treeBall hG x₀ n (mem_boundaryEdges_iff.mp he).1⟩]
        exact congrArg σ (Subtype.ext hp_eq.symm)
  have hbdry : boundarySum hG x₀ h (by omega) (mergeBallSphere hG x₀ n (σ, η)) =
      ∑ y : treeSphere hG x₀ (n + 1),
        h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ (η y) := by
    unfold boundarySum; rw [← Finset.sum_coe_sort_eq_attach]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [h2 y]
  simp only [boltzmannWeight, gibbsExponent, finiteHamiltonian, hedge, hbdry]
  have hlin :
      -β * (-J * ((∑ e ∈ (treeBallEdges hG x₀ n).attach,
        ξ (σ ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
          σ ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩)) +
        ∑ y : treeSphere hG x₀ (n + 1),
          ξ (σ ⟨hG.treeParent x₀ y.1, treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, η y))) +
      ∑ y : treeSphere hG x₀ (n + 1),
        h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ (η y) =
      (-β * (-J * ∑ e ∈ (treeBallEdges hG x₀ n).attach,
        ξ (σ ⟨e.1.1, (mem_treeBallEdges_iff.mp e.2).1⟩,
          σ ⟨e.1.2, (mem_treeBallEdges_iff.mp e.2).2.1⟩))) +
      ∑ y : treeSphere hG x₀ (n + 1),
        (J * β * ξ (σ ⟨hG.treeParent x₀ y.1,
          treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, η y) +
          h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ (η y)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hlin, Real.exp_add, Real.exp_sum]

private lemma integral_boltzmannWeight_mergeBallSphere (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (n : ℕ) (σ : FiniteConfig (treeBall hG x₀ n)) :
    (∫ η, boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n (σ, η))
      ∂finiteSpinMeasure (treeSphere hG x₀ (n + 1))) =
      marginalDensity hG x₀ J β ξ h n σ := by
  classical
  simp_rw [boltzmannWeight_mergeBallSphere]
  rw [integral_const_mul, finiteSpinMeasure,
    MeasureTheory.integral_fintype_prod_eq_prod (fun (y : treeSphere hG x₀ (n + 1))
      (u : UnitInterval) ↦ Real.exp (J * β * ξ (σ ⟨hG.treeParent x₀ y.1,
        treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, u) +
        h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ u))]
  unfold marginalDensity sphereFactor; congr 1
  let f_sphere : V → ℝ := fun y ↦
    if hy : y ∈ treeSphere hG x₀ (n + 1) then
      childIntegralFactor J β ξ h ⟨y, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) hy⟩
        (σ ⟨hG.treeParent x₀ y, treeParent_mem_treeBall_of_mem_sphere hG x₀ hy⟩)
    else 1
  have hprod :
      (∏ y : treeSphere hG x₀ (n + 1),
        ∫ u : UnitInterval, Real.exp (J * β * ξ (σ ⟨hG.treeParent x₀ y.1,
          treeParent_mem_treeBall_of_mem_sphere hG x₀ y.2⟩, u) +
          h ⟨y.1, ne_root_of_mem_treeSphere (by omega : 1 ≤ n + 1) y.2⟩ u) ∂unitSpinMeasure) =
      ∏ y ∈ treeSphere hG x₀ (n + 1), f_sphere y := by
    rw [← Finset.prod_coe_sort (treeSphere hG x₀ (n + 1)) f_sphere]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    have hy2 := y.2; dsimp only [f_sphere]; simp only [hy2, ↓reduceDIte]; rfl
  rw [hprod, treeSphere_succ_eq_biUnion,
    Finset.prod_biUnion (pairwiseDisjoint_treeSuccessors hG x₀ n),
    ← Finset.prod_attach (treeSphere hG x₀ n)
      (fun x ↦ ∏ i ∈ treeSuccessors hG x₀ x, f_sphere i)]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [← Finset.prod_attach (treeSuccessors hG x₀ x.1) f_sphere]
  refine Finset.prod_congr rfl fun y _ ↦ ?_
  have hy : y.1 ∈ treeSphere hG x₀ (n + 1) :=
    treeSphere_succ_eq_biUnion hG x₀ n ▸ Finset.mem_biUnion.mpr ⟨x.1, x.2, y.2⟩
  have hc := hG.isChild_iff_adj_and_dist_eq.mpr (mem_treeSuccessors_iff.mp y.2)
  dsimp only [f_sphere]; simp only [hy, ↓reduceDIte]; congr 2
  exact Subtype.ext (hG.isAncestor_treeParent_of_isChild hc)

private lemma map_restrictBallSub_succ_apply (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) (n : ℕ)
    {S : Set (FiniteConfig (treeBall hG x₀ n))} (hS : MeasurableSet S) :
    ((gibbsFiniteMeasure hG x₀ J β ξ h (n + 1) (by omega)).map
        (restrictBallSub hG x₀ (Nat.le_succ n))) S =
      ∫⁻ σ in S,
        ENNReal.ofReal (marginalDensity hG x₀ J β ξ h n σ /
          partitionFun hG x₀ J β ξ h (n + 1) (by omega))
          ∂finiteSpinMeasure (treeBall hG x₀ n) := by
  have hm_res : Measurable (restrictBallSub hG x₀ (Nat.le_succ n)) :=
    measurable_restrictBallSub hG x₀ (Nat.le_succ n)
  have hm_dens : Measurable (fun z : FiniteConfig (treeBall hG x₀ (n + 1)) ↦
      ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h (by omega) z /
        partitionFun hG x₀ J β ξ h (n + 1) (by omega))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_boltzmannWeight hG x₀ J β ξ h (by omega)).measurable.div_const _)
  rw [Measure.map_apply hm_res hS, gibbsFiniteMeasure_apply,
    ← (measurePreserving_mergeBallSphere hG x₀ n).map_eq,
    MeasureTheory.setLIntegral_map (hm_res hS) hm_dens
      (measurePreserving_mergeBallSphere hG x₀ n).measurable]
  have hpre : mergeBallSphere hG x₀ n ⁻¹' (restrictBallSub hG x₀ (Nat.le_succ n) ⁻¹' S) =
      S ×ˢ Set.univ := by ext p; simp [restrictBallSub_mergeBallSphere]
  have hprod_int :
      (∫⁻ p in S ×ˢ Set.univ,
        ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n p) /
          partitionFun hG x₀ J β ξ h (n + 1) (by omega))
          ∂((finiteSpinMeasure (treeBall hG x₀ n)).prod
            (finiteSpinMeasure (treeSphere hG x₀ (n + 1))))) =
      ∫⁻ σ in S, ∫⁻ η,
        ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h (by omega)
          (mergeBallSphere hG x₀ n (σ, η)) / partitionFun hG x₀ J β ξ h (n + 1) (by omega))
          ∂finiteSpinMeasure (treeSphere hG x₀ (n + 1))
          ∂finiteSpinMeasure (treeBall hG x₀ n) := by
    have hm_ind : AEMeasurable
        ((S ×ˢ Set.univ).indicator fun p ↦
          ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n p) /
            partitionFun hG x₀ J β ξ h (n + 1) (by omega)))
        ((finiteSpinMeasure (treeBall hG x₀ n)).prod
          (finiteSpinMeasure (treeSphere hG x₀ (n + 1)))) :=
      (hm_dens.comp (continuous_mergeBallSphere hG x₀ n).measurable).aemeasurable.indicator
        (hS.prod MeasurableSet.univ)
    rw [← MeasureTheory.lintegral_indicator (hS.prod MeasurableSet.univ),
      MeasureTheory.lintegral_prod _ (hf := hm_ind), ← MeasureTheory.lintegral_indicator hS]
    refine lintegral_congr fun σ ↦ ?_
    by_cases hσ : σ ∈ S <;> simp [hσ, Set.indicator_of_mem, Set.indicator_of_notMem]
  rw [hpre, hprod_int]
  refine setLIntegral_congr_fun hS fun σ _ ↦ ?_
  have hint : Integrable
      (fun η ↦ boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n (σ, η)) /
        partitionFun hG x₀ J β ξ h (n + 1) (by omega))
      (finiteSpinMeasure (treeSphere hG x₀ (n + 1))) :=
    (((continuous_boltzmannWeight hG x₀ J β ξ h (by omega)).comp
      ((continuous_mergeBallSphere hG x₀ n).comp (continuous_const.prodMk continuous_id))).div_const
      _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᶠ[ae (finiteSpinMeasure (treeSphere hG x₀ (n + 1)))]
      fun η ↦ boltzmannWeight hG x₀ J β ξ h (by omega) (mergeBallSphere hG x₀ n (σ, η)) /
        partitionFun hG x₀ J β ξ h (n + 1) (by omega) :=
    Filter.Eventually.of_forall fun _ ↦
      div_nonneg (Real.exp_pos _).le (partitionFun_pos hG x₀ J β ξ h (n + 1) (by omega)).le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_div, integral_boltzmannWeight_mergeBallSphere]

private lemma partitionFun_succ_eq_integral_marginalDensity (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ))
    (n : ℕ) :
    partitionFun hG x₀ J β ξ h (n + 1) (by omega) =
      ∫ σ, marginalDensity hG x₀ J β ξ h n σ ∂finiteSpinMeasure (treeBall hG x₀ n) := by
  have hprob : ((gibbsFiniteMeasure hG x₀ J β ξ h (n + 1) (by omega)).map
      (restrictBallSub hG x₀ (Nat.le_succ n))) Set.univ = 1 :=
    ((Measure.isProbabilityMeasure_map_iff
      (measurable_restrictBallSub hG x₀ (Nat.le_succ n)).aemeasurable).mpr
      inferInstance).measure_univ
  rw [map_restrictBallSub_succ_apply hG x₀ J β ξ h n MeasurableSet.univ,
    setLIntegral_univ] at hprob
  have hint : Integrable
      (fun σ ↦ marginalDensity hG x₀ J β ξ h n σ /
        partitionFun hG x₀ J β ξ h (n + 1) (by omega))
      (finiteSpinMeasure (treeBall hG x₀ n)) :=
    ((continuous_marginalDensity hG x₀ J β ξ h n).div_const _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnonneg : 0 ≤ᶠ[ae (finiteSpinMeasure (treeBall hG x₀ n))]
      fun σ ↦ marginalDensity hG x₀ J β ξ h n σ /
        partitionFun hG x₀ J β ξ h (n + 1) (by omega) :=
    Filter.Eventually.of_forall fun _ ↦
      div_nonneg (mul_nonneg (Real.exp_pos _).le
        (Finset.prod_nonneg fun x _ ↦ (sphereFactor_pos hG x₀ J β ξ h x.1 _).le))
        (partitionFun_pos hG x₀ J β ξ h (n + 1) (by omega)).le
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    ENNReal.ofReal_eq_one, integral_div,
    div_eq_one_iff_eq (partitionFun_pos hG x₀ J β ξ h (n + 1) (by omega)).ne'] at hprob
  exact hprob.symm

/-- **Proposition `p1` (`eq. e5`)**: the finite-volume Gibbs distributions
$\mu^{(n)}(\sigma_n)$, $n = 1, 2, \ldots$, are compatible if and only if for every
$x \in V \setminus \{x^0\}$ and $t \in [0, 1]$,
$$f(t, x) = \prod_{y \in S(x)} \frac{\int_0^1 \exp(J \beta \xi_{tu}) f(u, y)\,du}
{\int_0^1 \exp(J \beta \xi_{0u}) f(u, y)\,du},$$
where $f(t, x) = \exp(h_{t, x} - h_{0, x})$. -/
theorem compatible_gibbsFiniteMeasure_iff (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    (h : {x : V // x ≠ x₀} → C(UnitInterval, ℝ)) :
    IsCompatibleGibbsFamily hG x₀ J β ξ h ↔
      ∀ (x : {x : V // x ≠ x₀}) (t : UnitInterval),
        boundaryFunc h x t =
          ∏ y ∈ (treeSuccessors hG x₀ x.1).attach,
            (∫ u in (0 : ℝ)..1,
              Real.exp (J * β * ξ (t, Set.projIcc 0 1 zero_le_one u)) *
                boundaryFunc h ⟨y.1, treeSuccessors_ne_root y.2⟩
                  (Set.projIcc 0 1 zero_le_one u)) /
            (∫ u in (0 : ℝ)..1,
              Real.exp (J * β * ξ (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u)) *
                boundaryFunc h ⟨y.1, treeSuccessors_ne_root y.2⟩
                  (Set.projIcc 0 1 zero_le_one u)) := by
  constructor
  · intro hcompat x₁ t
    let n := G.dist x₀ x₁.1
    have hn : 1 ≤ n := by
      by_contra hlt
      exact x₁.2 (hG.connected.dist_eq_zero_iff.mp (by omega : G.dist x₀ x₁.1 = 0)).symm
    have hx₁_mem : x₁.1 ∈ treeSphere hG x₀ n := mem_treeSphere_iff.mpr rfl
    have hdens_ae :
        (fun σ ↦ ENNReal.ofReal (marginalDensity hG x₀ J β ξ h n σ /
          partitionFun hG x₀ J β ξ h (n + 1) (by omega))) =ᵐ[finiteSpinMeasure (treeBall hG x₀ n)]
        (fun σ ↦ ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h hn σ /
          partitionFun hG x₀ J β ξ h n hn)) := by
      refine (MeasureTheory.withDensity_eq_iff_of_sigmaFinite ?_ ?_).mp ?_
      · exact (ENNReal.measurable_ofReal.comp
          ((continuous_marginalDensity hG x₀ J β ξ h n).div_const _).measurable).aemeasurable
      · exact (ENNReal.measurable_ofReal.comp
          ((continuous_boltzmannWeight hG x₀ J β ξ h hn).div_const _).measurable).aemeasurable
      · ext S hS
        rw [withDensity_apply _ hS, withDensity_apply _ hS,
          ← map_restrictBallSub_succ_apply hG x₀ J β ξ h n hS, hcompat n hn,
          gibbsFiniteMeasure_apply]
    have hdens_eq :
        (fun σ ↦ marginalDensity hG x₀ J β ξ h n σ /
          partitionFun hG x₀ J β ξ h (n + 1) (by omega)) =
        (fun σ ↦ boltzmannWeight hG x₀ J β ξ h hn σ / partitionFun hG x₀ J β ξ h n hn) := by
      refine (Continuous.ae_eq_iff_eq (μ := finiteSpinMeasure (treeBall hG x₀ n))
        ((continuous_marginalDensity hG x₀ J β ξ h n).div_const _)
        ((continuous_boltzmannWeight hG x₀ J β ξ h hn).div_const _)).mp ?_
      filter_upwards [hdens_ae] with σ hσ
      have hpos1 : 0 < marginalDensity hG x₀ J β ξ h n σ /
          partitionFun hG x₀ J β ξ h (n + 1) (by omega) :=
        div_pos (mul_pos (Real.exp_pos _)
          (Finset.prod_pos fun x _ ↦ sphereFactor_pos hG x₀ J β ξ h x.1 _))
          (partitionFun_pos hG x₀ J β ξ h (n + 1) (by omega))
      exact (ENNReal.ofReal_eq_ofReal_iff hpos1.le
        (div_pos (Real.exp_pos _) (partitionFun_pos hG x₀ J β ξ h n hn)).le).mp hσ
    classical
    let σt : FiniteConfig (treeBall hG x₀ n) := fun z ↦ if z.1 = x₁.1 then t else ⟨0, by norm_num⟩
    let σ0 : FiniteConfig (treeBall hG x₀ n) := fun _ ↦ ⟨0, by norm_num⟩
    have h_at_t := congrFun hdens_eq σt
    have h_at_0 := congrFun hdens_eq σ0
    have h_ratio :
        marginalDensity hG x₀ J β ξ h n σt / marginalDensity hG x₀ J β ξ h n σ0 =
          boltzmannWeight hG x₀ J β ξ h hn σt / boltzmannWeight hG x₀ J β ξ h hn σ0 := by
      have hZ1 := (partitionFun_pos hG x₀ J β ξ h (n + 1) (by omega)).ne'
      have hZn := (partitionFun_pos hG x₀ J β ξ h n hn).ne'
      have hM0 : marginalDensity hG x₀ J β ξ h n σ0 ≠ 0 :=
        (mul_pos (Real.exp_pos _)
          (Finset.prod_pos fun x _ ↦ sphereFactor_pos hG x₀ J β ξ h x.1 _)).ne'
      have hB0 : boltzmannWeight hG x₀ J β ξ h hn σ0 ≠ 0 := (Real.exp_pos _).ne'
      rw [div_eq_div_iff hZ1 hZn] at h_at_t h_at_0
      rw [div_eq_div_iff hM0 hB0]
      have hmul : (marginalDensity hG x₀ J β ξ h n σt * boltzmannWeight hG x₀ J β ξ h hn σ0) *
          partitionFun hG x₀ J β ξ h n hn =
          (boltzmannWeight hG x₀ J β ξ h hn σt * marginalDensity hG x₀ J β ξ h n σ0) *
          partitionFun hG x₀ J β ξ h n hn := by
        calc (marginalDensity hG x₀ J β ξ h n σt * boltzmannWeight hG x₀ J β ξ h hn σ0) *
                partitionFun hG x₀ J β ξ h n hn
            = (marginalDensity hG x₀ J β ξ h n σt * partitionFun hG x₀ J β ξ h n hn) *
                boltzmannWeight hG x₀ J β ξ h hn σ0 := by ring
          _ = (boltzmannWeight hG x₀ J β ξ h hn σt *
                partitionFun hG x₀ J β ξ h (n + 1) (by omega)) *
                boltzmannWeight hG x₀ J β ξ h hn σ0 := by rw [h_at_t]
          _ = boltzmannWeight hG x₀ J β ξ h hn σt *
                (boltzmannWeight hG x₀ J β ξ h hn σ0 *
                  partitionFun hG x₀ J β ξ h (n + 1) (by omega)) := by ring
          _ = boltzmannWeight hG x₀ J β ξ h hn σt *
                (marginalDensity hG x₀ J β ξ h n σ0 * partitionFun hG x₀ J β ξ h n hn) := by
              rw [← h_at_0]
          _ = (boltzmannWeight hG x₀ J β ξ h hn σt * marginalDensity hG x₀ J β ξ h n σ0) *
                partitionFun hG x₀ J β ξ h n hn := by ring
      exact mul_right_cancel₀ hZn hmul
    have h_lhs_ratio :
        marginalDensity hG x₀ J β ξ h n σt / marginalDensity hG x₀ J β ξ h n σ0 =
          (Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σt) /
            Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σ0)) *
          (sphereFactor hG x₀ J β ξ h x₁.1 t /
            sphereFactor hG x₀ J β ξ h x₁.1 ⟨0, by norm_num⟩) := by
      simp only [marginalDensity, mul_div_mul_comm]; congr 1; rw [← Finset.prod_div_distrib]
      rw [Finset.prod_eq_single ⟨x₁.1, hx₁_mem⟩
        (fun y _ hy ↦ by
          have hne : y.1 ≠ x₁.1 := fun hval ↦ hy (Subtype.ext hval)
          simp [σt, σ0, hne, div_self (sphereFactor_pos hG x₀ J β ξ h y.1 _).ne'])
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
      simp [σt, σ0]
    have h_rhs_ratio :
        boltzmannWeight hG x₀ J β ξ h hn σt / boltzmannWeight hG x₀ J β ξ h hn σ0 =
          (Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σt) /
            Real.exp (-β * finiteHamiltonian hG x₀ J ξ n σ0)) *
          boundaryFunc h x₁ t := by
      simp only [boltzmannWeight, gibbsExponent, Real.exp_add, mul_div_mul_comm]; congr 1
      unfold boundarySum; rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_div_distrib]
      rw [Finset.prod_eq_single ⟨x₁.1, hx₁_mem⟩
        (fun y _ hy ↦ by
          have hne : y.1 ≠ x₁.1 := fun hval ↦ hy (Subtype.ext hval); simp [σt, σ0, hne])
        (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
      simp [σt, σ0, boundaryFunc, Real.exp_sub]
    rw [h_lhs_ratio, h_rhs_ratio] at h_ratio
    have h_sphere := mul_left_cancel₀
      (div_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne') h_ratio
    rw [← h_sphere, sphereFactor, sphereFactor, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun y _ ↦ ?_
    rw [childIntegralFactor_eq_kernel_mul_boundaryFunc,
      childIntegralFactor_eq_kernel_mul_boundaryFunc,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · intro heq n hn
    have h_pointwise : ∀ σ : FiniteConfig (treeBall hG x₀ n),
        marginalDensity hG x₀ J β ξ h n σ =
          (∏ x ∈ (treeSphere hG x₀ n).attach,
            Real.exp (-h ⟨x.1, ne_root_of_mem_treeSphere hn x.2⟩ ⟨0, by norm_num⟩) *
              sphereFactor hG x₀ J β ξ h x.1 ⟨0, by norm_num⟩) *
            boltzmannWeight hG x₀ J β ξ h hn σ := by
      intro σ; unfold marginalDensity boltzmannWeight gibbsExponent boundarySum
      rw [Real.exp_add, Real.exp_sum, mul_left_comm, ← Finset.prod_mul_distrib]; congr 1
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      let x' : {z : V // z ≠ x₀} := ⟨x.1, ne_root_of_mem_treeSphere hn x.2⟩
      let t := σ ⟨x.1, treeSphere_subset_treeBall hG x₀ n x.2⟩
      have h_ratio_x :
          sphereFactor hG x₀ J β ξ h x.1 t /
            sphereFactor hG x₀ J β ξ h x.1 ⟨0, by norm_num⟩ = boundaryFunc h x' t := by
        rw [sphereFactor, sphereFactor, ← Finset.prod_div_distrib, heq x' t]
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        rw [childIntegralFactor_eq_kernel_mul_boundaryFunc,
          childIntegralFactor_eq_kernel_mul_boundaryFunc,
          mul_div_mul_left _ _ (Real.exp_pos _).ne']
      have h_mul :=
        (div_eq_iff (sphereFactor_pos hG x₀ J β ξ h x.1 ⟨0, by norm_num⟩).ne').mp h_ratio_x
      rw [h_mul, boundaryFunc, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]; ring
    set C : ℝ := ∏ x ∈ (treeSphere hG x₀ n).attach,
      Real.exp (-h ⟨x.1, ne_root_of_mem_treeSphere hn x.2⟩ ⟨0, by norm_num⟩) *
        sphereFactor hG x₀ J β ξ h x.1 ⟨0, by norm_num⟩
    have hC_pos : 0 < C := Finset.prod_pos fun x _ ↦
      mul_pos (Real.exp_pos _) (sphereFactor_pos hG x₀ J β ξ h x.1 _)
    have hZ_rel : partitionFun hG x₀ J β ξ h (n + 1) (by omega) =
        C * partitionFun hG x₀ J β ξ h n hn := by
      rw [partitionFun_succ_eq_integral_marginalDensity, partitionFun_eq_integral]
      simp_rw [h_pointwise]; exact integral_const_mul C _
    ext S hS
    rw [map_restrictBallSub_succ_apply hG x₀ J β ξ h n hS, gibbsFiniteMeasure_apply]
    refine setLIntegral_congr_fun hS fun σ _ ↦ ?_
    rw [h_pointwise σ, hZ_rel, mul_div_mul_left _ _ hC_pos.ne']

omit hG [G.LocallyFinite] in
/-- Translation-invariant boundary field $h_{t, x} = \log f(t)$ induced by a strictly positive
continuous function $f \in C([0, 1], (0, \infty))$. -/
noncomputable def translationInvariantField (f : C(UnitInterval, ℝ)) (hf_pos : ∀ t, 0 < f t) :
    {x : V // x ≠ x₀} → C(UnitInterval, ℝ) :=
  fun _ ↦
    { toFun := fun t ↦ Real.log (f t)
      continuous_toFun := continuous_iff_continuousAt.mpr fun t ↦
        (Real.continuousAt_log (hf_pos t).ne').comp f.continuous.continuousAt }

omit hG [G.LocallyFinite] in
/-- Evaluating `boundaryFunc` on a translation-invariant field built from a positive fixed point
$f \in C_0^+[0,1]$ of $R_k$ recovers $f(t)$ at every site $x \ne x^0$. -/
theorem boundaryFunc_translationInvariantField (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ)) (k : ℕ) {f : C(UnitInterval, ℝ)}
    (hf : f ∈ NonzeroPositiveCone) (hfix : renormOperator (interactionKernel J β ξ) k f = f)
    (x : {x : V // x ≠ x₀}) (t : UnitInterval) :
    boundaryFunc
        (translationInvariantField x₀ f
          (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix))
        x t = f t := by
  have hf_pos := renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix
  have hf0 : f ⟨0, by norm_num⟩ = 1 :=
    renormOperator_apply_zero_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix
  simp only [boundaryFunc, translationInvariantField, ContinuousMap.coe_mk]
  rw [hf0, Real.log_one, sub_zero, Real.exp_log (hf_pos t)]

/-- Any positive fixed point $f \in C_0^+[0,1]$ of the renormalization operator $R_k$ induces a
compatible translation-invariant family of finite-volume Gibbs distributions on a $(k+1)$-regular
tree. -/
theorem compatible_translationInvariantField_of_fixedPoint {k : ℕ}
    (hReg : G.IsRegularOfDegree (k + 1)) (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    {f : C(UnitInterval, ℝ)} (hf : f ∈ NonzeroPositiveCone)
    (hfix : renormOperator (interactionKernel J β ξ) k f = f) :
    IsCompatibleGibbsFamily hG x₀ J β ξ
      (translationInvariantField x₀ f
        (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix)) := by
  rw [compatible_gibbsFiniteMeasure_iff]
  intro x t
  rw [boundaryFunc_translationInvariantField x₀ J β ξ k hf hfix x t]
  have hterm : ∀ y ∈ (treeSuccessors hG x₀ x.1).attach,
      (∫ u in (0 : ℝ)..1,
        Real.exp (J * β * ξ (t, Set.projIcc 0 1 zero_le_one u)) *
          boundaryFunc
            (translationInvariantField x₀ f
              (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix))
            ⟨y.1, treeSuccessors_ne_root y.2⟩ (Set.projIcc 0 1 zero_le_one u)) /
      (∫ u in (0 : ℝ)..1,
        Real.exp (J * β * ξ (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u)) *
          boundaryFunc
            (translationInvariantField x₀ f
              (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix))
            ⟨y.1, treeSuccessors_ne_root y.2⟩ (Set.projIcc 0 1 zero_le_one u)) =
      (∫ u in (0 : ℝ)..1,
        interactionKernel J β ξ (t, Set.projIcc 0 1 zero_le_one u) *
          f (Set.projIcc 0 1 zero_le_one u)) /
      (∫ u in (0 : ℝ)..1,
        interactionKernel J β ξ (⟨0, by norm_num⟩, Set.projIcc 0 1 zero_le_one u) *
          f (Set.projIcc 0 1 zero_le_one u)) := by
    intro y _
    congr 2 <;> congr 1 with u <;>
      simp [boundaryFunc_translationInvariantField x₀ J β ξ k hf hfix]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_attach,
    card_treeSuccessors_of_ne_root hG hReg x.2, ← renormOperator_apply,
    DFunLike.congr_fun hfix t]

/-- **Translation-invariant splitting Gibbs measure correspondence**: every nontrivial positive
fixed point $f \in C_0^+[0,1]$ of $R_k$ yields a unique splitting Gibbs measure $\mu$ on
$\Omega = [0,1]^V$ corresponding to $h_{t, x} = \log f(t)$. -/
theorem existsUnique_translationInvariant_splittingGibbsMeasure_of_fixedPoint {k : ℕ}
    (hReg : G.IsRegularOfDegree (k + 1)) (J β : ℝ) (ξ : C(UnitInterval × UnitInterval, ℝ))
    {f : C(UnitInterval, ℝ)} (hf : f ∈ NonzeroPositiveCone)
    (hfix : renormOperator (interactionKernel J β ξ) k f = f) :
    ∃! μ : Measure (ConfigSpace V),
      IsSplittingGibbsMeasure hG x₀ J β ξ
        (translationInvariantField x₀ f
          (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hf hfix)) μ :=
  existsUnique_splittingGibbsMeasure_of_compatible hG x₀ J β ξ _
    (compatible_translationInvariantField_of_fixedPoint hG x₀ hReg J β ξ hf hfix)

/-- Distinct nontrivial positive fixed points of $R_k$ on a locally finite $(k+1)$-regular tree
induce distinct translation-invariant splitting Gibbs measures on $\Omega = [0,1]^V$. -/
theorem splittingGibbsMeasure_ne_of_renormFixedPoint_ne
    {k : ℕ} (hReg : G.IsRegularOfDegree (k + 1)) (J β : ℝ)
    (ξ : C(UnitInterval × UnitInterval, ℝ))
    {g₁ g₂ : C(UnitInterval, ℝ)} (hg₁ : g₁ ∈ NonzeroPositiveCone)
    (hfix₁ : renormOperator (interactionKernel J β ξ) k g₁ = g₁)
    (hg₂ : g₂ ∈ NonzeroPositiveCone)
    (hfix₂ : renormOperator (interactionKernel J β ξ) k g₂ = g₂)
    (hne : g₁ ≠ g₂)
    {μ₁ μ₂ : Measure (ConfigSpace V)}
    (hμ₁ : IsSplittingGibbsMeasure hG x₀ J β ξ
      (translationInvariantField x₀ g₁
        (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₁ hfix₁)) μ₁)
    (hμ₂ : IsSplittingGibbsMeasure hG x₀ J β ξ
      (translationInvariantField x₀ g₂
        (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₂ hfix₂)) μ₂) :
    μ₁ ≠ μ₂ := by
  classical
  intro heq_μ
  have hmeas_eq :
      gibbsFiniteMeasure hG x₀ J β ξ
        (translationInvariantField x₀ g₁
          (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₁ hfix₁)) 1
          (le_refl 1) =
      gibbsFiniteMeasure hG x₀ J β ξ
        (translationInvariantField x₀ g₂
          (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₂ hfix₂)) 1
          (le_refl 1) := by
    rw [← hμ₁.2 1 (le_refl 1), ← hμ₂.2 1 (le_refl 1), heq_μ]
  let h₁ := translationInvariantField x₀ g₁
    (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₁ hfix₁)
  let h₂ := translationInvariantField x₀ g₂
    (renormOperator_pos_of_fixedPoint (interactionKernel_pos J β ξ) hg₂ hfix₂)
  have hcard_succ : 0 < (treeSuccessors hG x₀ x₀).card := by
    rw [card_treeSuccessors_root hG hReg x₀]
    omega
  obtain ⟨y, hy_succ⟩ := Finset.card_pos.mp hcard_succ
  have hy_ne : y ≠ x₀ := treeSuccessors_ne_root hy_succ
  have hy_dist : G.dist x₀ y = 1 := by
    have hd := (mem_treeSuccessors_iff.mp hy_succ).2
    rw [SimpleGraph.dist_self, zero_add] at hd
    exact hd
  have hy_sphere : y ∈ treeSphere hG x₀ 1 := mem_treeSphere_iff.mpr hy_dist
  have hdens_ae :
      (fun σ : FiniteConfig (treeBall hG x₀ 1) ↦
        ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ /
          partitionFun hG x₀ J β ξ h₁ 1 (le_refl 1))) =ᵐ[finiteSpinMeasure (treeBall hG x₀ 1)]
      (fun σ : FiniteConfig (treeBall hG x₀ 1) ↦
        ENNReal.ofReal (boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ /
          partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1))) := by
    refine (MeasureTheory.withDensity_eq_iff_of_sigmaFinite ?_ ?_).mp ?_
    · exact (ENNReal.measurable_ofReal.comp
        ((continuous_boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1)).div_const
          _).measurable).aemeasurable
    · exact (ENNReal.measurable_ofReal.comp
        ((continuous_boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1)).div_const
          _).measurable).aemeasurable
    · ext S hS
      rw [MeasureTheory.withDensity_apply _ hS, MeasureTheory.withDensity_apply _ hS,
        ← gibbsFiniteMeasure_apply, ← gibbsFiniteMeasure_apply]
      exact congrArg (fun ν ↦ ν S) hmeas_eq
  have hdens_eq :
      (fun σ : FiniteConfig (treeBall hG x₀ 1) ↦
        boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ /
          partitionFun hG x₀ J β ξ h₁ 1 (le_refl 1)) =
      (fun σ : FiniteConfig (treeBall hG x₀ 1) ↦
        boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ /
          partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1)) := by
    refine (Continuous.ae_eq_iff_eq (μ := finiteSpinMeasure (treeBall hG x₀ 1))
      ((continuous_boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1)).div_const _)
      ((continuous_boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1)).div_const _)).mp ?_
    filter_upwards [hdens_ae] with σ hσ
    exact (ENNReal.ofReal_eq_ofReal_iff
      (div_pos (Real.exp_pos _) (partitionFun_pos hG x₀ J β ξ h₁ 1 (le_refl 1))).le
      (div_pos (Real.exp_pos _) (partitionFun_pos hG x₀ J β ξ h₂ 1 (le_refl 1))).le).mp hσ
  apply hne
  ext t
  let σt : FiniteConfig (treeBall hG x₀ 1) := fun z ↦ if z.1 = y then t else ⟨0, by norm_num⟩
  let σ0 : FiniteConfig (treeBall hG x₀ 1) := fun _ ↦ ⟨0, by norm_num⟩
  have h_at_t := congrFun hdens_eq σt
  have h_at_0 := congrFun hdens_eq σ0
  have hZ1 := (partitionFun_pos hG x₀ J β ξ h₁ 1 (le_refl 1)).ne'
  have hZ2 := (partitionFun_pos hG x₀ J β ξ h₂ 1 (le_refl 1)).ne'
  have hB10 : boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ0 ≠ 0 := (Real.exp_pos _).ne'
  have hB20 : boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0 ≠ 0 := (Real.exp_pos _).ne'
  rw [div_eq_div_iff hZ1 hZ2] at h_at_t h_at_0
  have h_ratio :
      boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σt /
        boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ0 =
      boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt /
        boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0 := by
    rw [div_eq_div_iff hB10 hB20]
    have hmul :
        (boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σt *
          boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0) *
          partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1) =
        (boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt *
          boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ0) *
          partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1) := by
      calc
        (boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σt *
            boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0) *
            partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1)
          = (boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σt *
              partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1)) *
              boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0 := by ring
        _ = (boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt *
              partitionFun hG x₀ J β ξ h₁ 1 (le_refl 1)) *
              boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0 := by rw [h_at_t]
        _ = boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt *
              (boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σ0 *
                partitionFun hG x₀ J β ξ h₁ 1 (le_refl 1)) := by ring
        _ = boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt *
              (boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ0 *
                partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1)) := by rw [← h_at_0]
        _ = (boltzmannWeight hG x₀ J β ξ h₂ (le_refl 1) σt *
              boltzmannWeight hG x₀ J β ξ h₁ (le_refl 1) σ0) *
              partitionFun hG x₀ J β ξ h₂ 1 (le_refl 1) := by ring
    exact mul_right_cancel₀ hZ2 hmul
  have h_eval : ∀ (h : {z : V // z ≠ x₀} → C(UnitInterval, ℝ)),
      boltzmannWeight hG x₀ J β ξ h (le_refl 1) σt /
        boltzmannWeight hG x₀ J β ξ h (le_refl 1) σ0 =
      (Real.exp (-β * finiteHamiltonian hG x₀ J ξ 1 σt) /
        Real.exp (-β * finiteHamiltonian hG x₀ J ξ 1 σ0)) *
      boundaryFunc h ⟨y, hy_ne⟩ t := by
    intro h
    simp only [boltzmannWeight, gibbsExponent, Real.exp_add, mul_div_mul_comm]
    congr 1
    unfold boundarySum
    rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_div_distrib]
    rw [Finset.prod_eq_single ⟨y, hy_sphere⟩
      (fun z _ hz ↦ by
        have hzne : z.1 ≠ y := fun hval ↦ hz (Subtype.ext hval)
        simp [σt, σ0, hzne])
      (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
    simp [σt, σ0, boundaryFunc, Real.exp_sub]
  rw [h_eval h₁, h_eval h₂] at h_ratio
  have h_bdry : boundaryFunc h₁ ⟨y, hy_ne⟩ t = boundaryFunc h₂ ⟨y, hy_ne⟩ t :=
    mul_left_cancel₀ (div_ne_zero (Real.exp_pos _).ne' (Real.exp_pos _).ne') h_ratio
  rw [boundaryFunc_translationInvariantField x₀ J β ξ k hg₁ hfix₁ ⟨y, hy_ne⟩ t,
    boundaryFunc_translationInvariantField x₀ J β ξ k hg₂ hfix₂ ⟨y, hy_ne⟩ t] at h_bdry
  exact h_bdry

end PropositionP1

end Papers.arxiv_2306_08496
