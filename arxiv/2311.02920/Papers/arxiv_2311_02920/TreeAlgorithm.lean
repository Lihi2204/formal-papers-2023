module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Cúth, Tomáš Raunig, "Canonical
   embedding of Lipschitz-free $p$-spaces", arXiv:2311.02920, https://arxiv.org/abs/2311.02920,
   DOI: https://doi.org/10.1007/s43037-024-00339-9. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.LipschitzFreeP.FreeSpace
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.LabeledTree.RootedForest

import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Rooted-Tree Algorithm for the Lipschitz-Free `p`-Norm (Section 2)

Formalization of Section 1 (`fact:wlogFinite`) and Section 2 (`def:trees`, `thm:algorithm`,
and Subsection 2.1) of Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free
$p$-spaces", `arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working
over standard Lean axioms.

## Source correspondence

* `fact:wlogFinite` (L142–146): `deltaSum`, `wlogFinite_finset`, `wlogFinite`,
  `wlogFinite_deltaSum`.
* `def:trees` (L152–170): `rootedTrees`, `RootedTree`, `starRootedTree`, `treeDesc`, `treePred`,
  `predEdge`, `predEdgeEquivNonRoot`, `treeRank`, `maxTreeRank`, `treeLeaves`,
  `subtreeVertices`, `edgeDist`, `sym2Dist`.
* Notation (L183–188): `subtreeCoeff`, `treeFunctionalRpow`, `treeFunctional`.
* `lem:pConvexHullBall` (L194–198): `pConvexHullBall_basis_rpow_isLeast`,
  `pConvexHullBall_basis_isLeast`, `pConvexHullBall_basis_formula`,
  `pConvexHullBall_finsetBasis_isLeast`, `pConvexHullBall_finsetBasis_formula`.
* `lem:allBases` (L215–228): `diffSet`, `treeBasisFamily`, `treeBasis`, `orientedTreeBasis`,
  `existsUnique_tree_of_isBasis_subset_diffSet`, `allBases_eq_treeBases`,
  `not_linearIndependent_unorderedTreeDiffSet_real`.
* `lem:coefficients` (L232–237): `treeBasis_coefficients`, `treeBasis_coefficients_sum`,
  `treeBasis_coefficients_fin`.
* `thm:algorithm` (L174–179): `norm_rpow_le_treeFunctionalRpow`, `norm_le_treeFunctional`,
  `exists_rootedTree_norm_rpow_eq`, `exists_rootedTree_treeFunctional_eq_norm`,
  `isLeast_treeFunctionalRpow`, `isLeast_treeFunctional`, `norm_rpow_eq_sInf_treeFunctionalRpow`,
  `norm_eq_sInf_treeFunctional`.

## Formalization Notes

* In `eq:canonicalBasis` of `lem:allBases` (L222), the literal unordered-edge comprehension
  `{(e_i - e_j)/c_{i,j} : {e_i, e_j} ∈ E}` contains both opposite orientations `(x, y)` and
  `(y, x)` for each undirected edge `{x, y} ∈ E` (producing `2n` linearly dependent vectors when
  `c` is symmetric and `n ≥ 1`, witnessed by `not_linearIndependent_unorderedTreeDiffSet_real`).
  The intended characterization (as used at L258–260) takes one chosen orientation per edge of
  `T` (in particular `treeBasisFamily`), formalized in `treeBasis`, `orientedTreeBasis`, and
  `allBases_eq_treeBases`.
-/

public section

universe u v

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set

private lemma compl_singleton_eq_coe_erase {V : Type u} [Fintype V] [DecidableEq V] (o : V) :
    ({o}ᶜ : Set V) = ((Finset.univ.erase o : Finset V) : Set V) := by
  ext x; simp

/-! ### 1. Finite-Support Dirac Sums and Finite Exhaustion -/

section DeltaSum
variable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
/-- Finite-support linear combination `∑ᶠ x : M, a x • δ(x)` in `LipschitzFreeP p d o`. -/
noncomputable def deltaSum (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) (a : M → ℝ) :
    NormedSpace.LipschitzFreeP p d o :=
  ∑ᶠ x : M, a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)
theorem deltaSum_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) (a : M → ℝ) :
    deltaSum p d o a = ∑ᶠ x : M,
      a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by rfl
@[simp] theorem deltaSum_zero : deltaSum p d o 0 = 0 := by simp [deltaSum_def]
@[simp] theorem deltaSum_add [Finite M] (a b : M → ℝ) :
    deltaSum p d o (a + b) = deltaSum p d o a + deltaSum p d o b := by
  simp only [deltaSum_def, Pi.add_apply, add_smul]
  exact finsum_add_distrib (Set.toFinite _) (Set.toFinite _)
@[simp] theorem deltaSum_smul (c : ℝ) (a : M → ℝ) :
    deltaSum p d o (c • a) = c • deltaSum p d o a := by
  simp only [deltaSum_def, Pi.smul_apply, smul_eq_mul, mul_smul]; exact (smul_finsum c _).symm
@[simp] theorem deltaSum_neg (a : M → ℝ) : deltaSum p d o (-a) = -deltaSum p d o a := by
  simpa using deltaSum_smul (-1) a
@[simp] theorem deltaSum_sub [Finite M] (a b : M → ℝ) :
    deltaSum p d o (a - b) = deltaSum p d o a - deltaSum p d o b := by
  rw [sub_eq_add_neg, deltaSum_add, deltaSum_neg, sub_eq_add_neg]

/-- `deltaSum p d o a` depends only on the values of `a` at points `x ≠ o`. -/
theorem deltaSum_congr_of_ne {a b : M → ℝ} (h : ∀ x ≠ o, a x = b x) :
    deltaSum p d o a = deltaSum p d o b := by
  rw [deltaSum_def, deltaSum_def]; congr 1; ext x
  by_cases hx : x = o <;> simp [hx, h]

/-- Over a `Fintype`, `deltaSum` equals the full `Finset.univ` sum. -/
theorem deltaSum_eq_sum_univ [Fintype M] (a : M → ℝ) :
    deltaSum p d o a = ∑ x : M, a x • (NormedSpace.LipschitzFreeP.delta x :
      NormedSpace.LipschitzFreeP p d o) := by
  rw [deltaSum_def, finsum_eq_sum_of_fintype]

/-- Over a `Fintype` with decidable equality, `deltaSum` restricts to `{x | x ≠ o}`. -/
theorem deltaSum_eq_sum_filter_ne [Fintype M] [DecidableEq M] (a : M → ℝ) :
    deltaSum p d o a = ∑ x ∈ Finset.univ.filter (· ≠ o),
      a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by
  rw [deltaSum_eq_sum_univ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≠ o)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬x ≠ o),
      a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      have hxo : x = o := by simpa using (Finset.mem_filter.mp hx).2
      rw [hxo]; simp
  rw [hzero, add_zero]

/-- Over a `Fintype` with decidable equality, `deltaSum` equals the sum over `univ.erase o`. -/
theorem deltaSum_eq_sum_erase [Fintype M] [DecidableEq M] (a : M → ℝ) :
    deltaSum p d o a = ∑ x ∈ Finset.univ.erase o,
      a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by
  rw [deltaSum_eq_sum_filter_ne]; congr 1; ext x; simp [Finset.mem_erase, ne_comm]

/-- Over a finite space, `deltaSum` equals the sum indexed by `{x : M // x ≠ o}`. -/
theorem deltaSum_eq_sum_subtype [Finite M] [Fintype {x : M // x ≠ o}] (a : M → ℝ) :
    deltaSum p d o a = ∑ u : {x : M // x ≠ o},
      a u.1 • (NormedSpace.LipschitzFreeP.delta u.1 : NormedSpace.LipschitzFreeP p d o) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  rw [deltaSum_eq_sum_filter_ne]
  exact Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_filter.mp hx).2⟩ : {x : M // x ≠ o}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- `deltaSum` agrees with `LipschitzFreeP.ofMolecular` on finite spaces. -/
theorem deltaSum_eq_ofMolecular [Finite M] (a : M → ℝ) :
    deltaSum p d o a = NormedSpace.LipschitzFreeP.ofMolecular
      (∑ᶠ x : M, a x •
        (NormedSpace.MolecularSpace.delta x : NormedSpace.MolecularSpace p d o)) := by
  cases nonempty_fintype M
  rw [deltaSum_eq_sum_univ, finsum_eq_sum_of_fintype, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [map_smul, NormedSpace.LipschitzFreeP.ofMolecular_delta]

/-- Every molecular element on a finite space maps to `deltaSum` of its coefficients. -/
theorem ofMolecular_eq_deltaSum_coeff [Finite M] (μ : NormedSpace.MolecularSpace p d o) :
    NormedSpace.LipschitzFreeP.ofMolecular μ = deltaSum p d o μ.coeff := by
  classical
  let _ : Fintype {x : M // x ≠ o} := Fintype.ofFinite _
  have hsum : (∑ u : {x : M // x ≠ o}, μ.toFinsupp u •
      (NormedSpace.MolecularSpace.delta u.1 : NormedSpace.MolecularSpace p d o)) = μ := by
    rw [← Finset.sum_subset (Finset.subset_univ μ.toFinsupp.support) fun u _ hu ↦ by
      rw [Finsupp.notMem_support_iff.mp hu, zero_smul]]
    exact μ.sum_toFinsupp_support_delta
  rw [deltaSum_eq_sum_subtype]
  conv_lhs => rw [← hsum, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [map_smul, NormedSpace.LipschitzFreeP.ofMolecular_delta,
      NormedSpace.MolecularSpace.coeff_of_ne _ u.2]

/-- Finite-subspace exhaustion of the free `p`-norm (`Finset` formulation). -/
theorem wlogFinite_finset (hd : Metric.IsPMetric p d) {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ =
      sInf {r : ℝ | ∃ (N : Finset M) (hFN : F ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.1 •
          (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
            NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)‖} :=
  NormedSpace.LipschitzFreeP.norm_sum_delta_eq_sInf_finset hd hoF a

/-- Finite-subspace exhaustion of the free `p`-norm (`Set.Finite` formulation). -/
theorem wlogFinite (hd : Metric.IsPMetric p d) {F : Finset M} (hoF : o ∈ F) (a : M → ℝ) :
    ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ =
      sInf {r : ℝ | ∃ (N : Set M) (_ : N.Finite) (hFN : (F : Set M) ⊆ N),
        r = ‖∑ x ∈ F.attach, a x.1 •
          (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
            NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩)‖} :=
  NormedSpace.LipschitzFreeP.norm_sum_delta_eq_sInf_finite_set hd hoF a

/-- `deltaSum` version of finite-subspace exhaustion for any function supported in `F`. -/
theorem wlogFinite_deltaSum (hd : Metric.IsPMetric p d) {F : Finset M} (hoF : o ∈ F) {a : M → ℝ}
    (ha : ∀ x ∉ F, a x = 0) :
    ‖deltaSum p d o a‖ =
      sInf {r : ℝ | ∃ (N : Set M) (_ : N.Finite) (hFN : (F : Set M) ⊆ N),
        r = ‖deltaSum p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩ (fun u ↦ a u.1)‖} := by
  classical
  have hLHS : deltaSum p d o a =
      ∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) := by
    rw [deltaSum_def, finsum_eq_sum_of_support_subset]
    exact fun x hx ↦ by_contra fun hmem ↦ hx (by simp [ha x hmem])
  rw [hLHS, wlogFinite hd hoF a]
  have hNsum_eq : ∀ (N : Set M) (hNfin : N.Finite) (hFN : (F : Set M) ⊆ N),
      deltaSum p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩ (fun u ↦ a u.1) =
        ∑ x ∈ F.attach, a x.1 • (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF⟩) := by
    intro N hNfin hFN; let _ : Fintype N := hNfin.fintype
    rw [deltaSum_eq_sum_univ, ← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.filter fun u : N ↦ u.1 ∈ F))
      (fun u _ hu ↦ by
        rw [ha u.1 (fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)), zero_smul])]
    symm
    exact Finset.sum_bij (fun x _ ↦ (⟨x.1, hFN x.2⟩ : N))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : N → M) h))
      (fun u hu ↦ ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  congr 1; ext r
  exact ⟨fun ⟨N, hN, hFN, hr⟩ ↦ ⟨N, hN, hFN, hr.trans (congrArg norm (hNsum_eq N hN hFN)).symm⟩,
    fun ⟨N, hN, hFN, hr⟩ ↦ ⟨N, hN, hFN, hr.trans (congrArg norm (hNsum_eq N hN hFN))⟩⟩
end DeltaSum

/-! ### 2. Rooted Trees, Subtree Coefficients, and Tree Functionals -/

section RootedTrees
/-- The set of all rooted trees on `V` with root `_o`. -/
def rootedTrees (V : Type u) (_o : V) : Set (SimpleGraph V) := {T : SimpleGraph V | T.IsTree}
theorem rootedTrees_def (V : Type u) (o : V) :
    rootedTrees V o = {T : SimpleGraph V | T.IsTree} := by rfl
@[simp] theorem mem_rootedTrees_iff {V : Type u} {o : V} {T : SimpleGraph V} :
    T ∈ rootedTrees V o ↔ T.IsTree := by rw [rootedTrees_def, Set.mem_ofPred_eq]

/-- The subtype of trees on `V` rooted at `_o`. -/
abbrev RootedTree (V : Type u) (_o : V) : Type u := {T : SimpleGraph V // T.IsTree}

/-- The canonical star tree on `V` centered at `o` (every `x ≠ o` is adjacent to `o`). -/
def starRootedTree (V : Type u) (o : V) : RootedTree V o :=
  ⟨SimpleGraph.graphOfParentMap (fun _ ↦ o),
    SimpleGraph.isTree_graphOfParentMap rfl fun _ ↦ ⟨1, rfl⟩⟩
theorem starRootedTree_adj (V : Type u) (o u v : V) :
    (starRootedTree V o).1.Adj u v ↔ u ≠ v ∧ (o = v ∨ o = u) :=
  SimpleGraph.graphOfParentMap_adj (fun _ ↦ o) u v
@[simp] theorem starRootedTree_treeParent (V : Type u) (o x : V) :
    (starRootedTree V o).2.treeParent o x = o := by
  by_cases hx : x = o
  · rw [hx, (starRootedTree V o).2.treeParent_root o]
  · rw [(starRootedTree V o).2.treeParent_eq_iff hx, (starRootedTree V o).2.isChild_def]
    exact ⟨(starRootedTree_adj V o o x).mpr ⟨Ne.symm hx, Or.inr rfl⟩,
      (starRootedTree V o).2.isAncestor_root o x⟩

section TreeOps
variable {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
/-- Immediate descendants (children) of `x` in a tree `T` rooted at `o`. -/
def treeDesc (o x : V) : Set V := hT.children o x
theorem treeDesc_def (o x : V) : treeDesc hT o x = hT.children o x := by rfl
@[simp] theorem mem_treeDesc_iff {o x y : V} :
    y ∈ treeDesc hT o x ↔ hT.IsChild o x y := by rw [treeDesc_def, hT.mem_children_iff]

/-- Distinct vertices have disjoint sets of immediate descendants. -/
theorem disjoint_treeDesc_of_ne {o x y : V} (hxy : x ≠ y) :
    Disjoint (treeDesc hT o x) (treeDesc hT o y) :=
  Set.disjoint_left.mpr fun _ hzx hzy ↦
    hxy (((mem_treeDesc_iff hT).mp hzx).unique_parent ((mem_treeDesc_iff hT).mp hzy))

/-- Every non-root vertex is an immediate descendant of a vertex in `T`, and the root is not. -/
theorem iUnion_treeDesc_eq_compl_singleton (o : V) : (⋃ x : V, treeDesc hT o x) = {o}ᶜ := by
  ext z; simp only [Set.mem_iUnion, mem_treeDesc_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hxz⟩ ↦ hxz.ne_root, fun hzo ↦ ⟨hT.treeParent o z, hT.isChild_treeParent hzo⟩⟩

/-- Predecessor (parent) of `x` in a tree `T` rooted at `o`, returning `o` at `o`. -/
noncomputable def treePred (o x : V) : V := hT.treeParent o x
theorem treePred_def (o x : V) : treePred hT o x = hT.treeParent o x := by rfl
@[simp] theorem treePred_root (o : V) : treePred hT o o = o := by
  rw [treePred_def, hT.treeParent_root]
theorem treePred_eq_iff {o x w : V} (hx : x ≠ o) : treePred hT o x = w ↔ hT.IsChild o w x := by
  rw [treePred_def, hT.treeParent_eq_iff hx]
theorem isChild_treePred {o x : V} (hx : x ≠ o) : hT.IsChild o (treePred hT o x) x :=
  (treePred_eq_iff hT hx).mp rfl
theorem adj_treePred {o x : V} (hx : x ≠ o) : T.Adj (treePred hT o x) x :=
  (isChild_treePred hT hx).adj
theorem treePred_ne_self {o x : V} (hx : x ≠ o) : treePred hT o x ≠ x := (adj_treePred hT hx).ne
theorem mem_treeDesc_treePred {o x : V} (hx : x ≠ o) : x ∈ treeDesc hT o (treePred hT o x) :=
  (mem_treeDesc_iff hT).mpr (isChild_treePred hT hx)
theorem treePred_eq_of_mem_treeDesc {o x v : V} (hv : v ∈ treeDesc hT o x) :
    treePred hT o v = x := by
  rw [mem_treeDesc_iff] at hv; exact (treePred_eq_iff hT hv.ne_root).mpr hv
theorem adj_iff_treePred (o u v : V) :
    T.Adj u v ↔ u ≠ v ∧ (treePred hT o u = v ∨ treePred hT o v = u) := by
  rw [hT.adj_iff_isChild_or_isChild (o := o)]; refine ⟨?_, ?_⟩
  · rintro (h | h)
    · exact ⟨h.ne, Or.inr (treePred_eq_of_mem_treeDesc hT ((mem_treeDesc_iff hT).mpr h))⟩
    · exact ⟨h.ne.symm, Or.inl (treePred_eq_of_mem_treeDesc hT ((mem_treeDesc_iff hT).mpr h))⟩
  · rintro ⟨hne, huv | hvu⟩
    · exact Or.inr ((treePred_eq_iff hT (fun h ↦ hne (by simpa [h] using huv))).mp huv)
    · exact Or.inl ((treePred_eq_iff hT (fun h ↦ hne (by simpa [h] using hvu.symm))).mp hvu)

/-- The undirected edge `e_x^T = {pred_T(x), x}` connecting a vertex `x` to its predecessor. -/
noncomputable def predEdge (o x : V) : Sym2 V := s(hT.treeParent o x, x)
theorem predEdge_def (o x : V) : predEdge hT o x = s(treePred hT o x, x) := by rfl
theorem predEdge_mem_edgeSet {o x : V} (hx : x ≠ o) : predEdge hT o x ∈ T.edgeSet := by
  rw [predEdge_def, SimpleGraph.mem_edgeSet]; exact adj_treePred hT hx
theorem predEdge_injective (o : V) : Set.InjOn (predEdge hT o) {x : V | x ≠ o} := by
  intro x hx y hy hxy; rw [predEdge_def, predEdge_def, Sym2.eq_iff] at hxy
  rcases hxy with ⟨_, hxy⟩ | ⟨hxp, hyp⟩
  · exact hxy
  · have hxlen := hT.vertexLength_treeParent_add_one hx
    have hylen := hT.vertexLength_treeParent_add_one hy
    rw [← treePred_def] at hxlen hylen; rw [hxp, hyp] at hxlen; omega
theorem predEdge_surjective (o : V) : ∀ e ∈ T.edgeSet, ∃ x ≠ o, predEdge hT o x = e := by
  intro e he; induction e using Sym2.inductionOn with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, hT.adj_iff_isChild_or_isChild (o := o)] at he
    rcases he with huv | hvu
    · exact ⟨v, huv.ne_root, by rw [predEdge_def, (treePred_eq_iff hT huv.ne_root).mpr huv]⟩
    · exact ⟨u, hvu.ne_root,
        by rw [predEdge_def, (treePred_eq_iff hT hvu.ne_root).mpr hvu, Sym2.eq_swap]⟩

/-- Canonical bijection between non-root vertices and edges of a rooted tree. -/
noncomputable def predEdgeEquivNonRoot (o : V) : {x : V // x ≠ o} ≃ T.edgeSet :=
  Equiv.ofBijective (fun u ↦ ⟨predEdge hT o u.1, predEdge_mem_edgeSet hT u.2⟩)
    ⟨fun u v h ↦ Subtype.ext (predEdge_injective hT o u.2 v.2 (congrArg Subtype.val h)),
      fun e ↦ let ⟨x, hx, hxe⟩ := predEdge_surjective hT o e.1 e.2; ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩
@[simp] theorem predEdgeEquivNonRoot_apply (o : V) (u : {x : V // x ≠ o}) :
    (predEdgeEquivNonRoot hT o u : Sym2 V) = predEdge hT o u.1 := by rfl
end TreeOps

/-- The depth (rank) `rank_T(x)` of `x` relative to the root `o`. -/
noncomputable def treeRank {V : Type u} (T : SimpleGraph V) (o x : V) : ℕ := T.dist o x
theorem treeRank_def {V : Type u} (T : SimpleGraph V) (o x : V) :
    treeRank T o x = T.dist o x := by rfl
@[simp] theorem treeRank_root {V : Type u} (T : SimpleGraph V) (o : V) : treeRank T o o = 0 := by
  rw [treeRank_def, SimpleGraph.dist_self]
theorem treeRank_eq_zero_iff {V : Type u} {T : SimpleGraph V} (hT : T.IsTree) {o x : V} :
    treeRank T o x = 0 ↔ x = o := by rw [treeRank_def]; exact hT.vertexLength_eq_zero_iff
theorem treeRank_pos_of_ne {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {o x : V} (hx : x ≠ o) : 0 < treeRank T o x := by
  rw [treeRank_def]; exact hT.vertexLength_pos_of_ne hx
theorem treeRank_treePred_add_one {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {o x : V} (hx : x ≠ o) : treeRank T o (treePred hT o x) + 1 = treeRank T o x := by
  rw [treeRank_def, treeRank_def, treePred_def]; exact hT.vertexLength_treeParent_add_one hx

/-- The height `rank(T) = sup_{x ∈ V} rank_T(x)` of a rooted tree `(T, o)`. -/
noncomputable def maxTreeRank {V : Type u} (T : SimpleGraph V) (o : V) : ℕ :=
  sSup (Set.range (T.dist o))
theorem maxTreeRank_def {V : Type u} (T : SimpleGraph V) (o : V) :
    maxTreeRank T o = sSup (Set.range (T.dist o)) := by rfl
theorem treeRank_le_maxTreeRank {V : Type u} [Finite V] (T : SimpleGraph V) (o x : V) :
    treeRank T o x ≤ maxTreeRank T o := by
  rw [treeRank_def, maxTreeRank_def]
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self x)
theorem exists_treeRank_eq_maxTreeRank {V : Type u} [Finite V] (T : SimpleGraph V) (o : V) :
    ∃ x : V, treeRank T o x = maxTreeRank T o := by
  obtain ⟨x, hx⟩ := Nat.sSup_mem ⟨T.dist o o, Set.mem_range_self o⟩ (Set.finite_range _).bddAbove
  exact ⟨x, by rw [treeRank_def, maxTreeRank_def, hx]⟩

section TreeSubtrees
variable {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
/-- The set `leaf(T)` of leaves of a rooted tree `(T, o)` (vertices with no children). -/
def treeLeaves (o : V) : Set V := {x : V | hT.children o x = ∅}
theorem treeLeaves_def (o : V) : treeLeaves hT o = {x : V | treeDesc hT o x = ∅} := by rfl
@[simp] theorem mem_treeLeaves_iff {o x : V} :
    x ∈ treeLeaves hT o ↔ treeDesc hT o x = ∅ := by rw [treeLeaves_def, Set.mem_ofPred_eq]

/-- On any nontrivial tree, the root `o` is never a leaf. -/
theorem root_notMem_treeLeaves [Nontrivial V] (o : V) : o ∉ treeLeaves hT o := by
  rw [mem_treeLeaves_iff]; obtain ⟨y, hy⟩ := exists_ne o
  refine Set.nonempty_iff_ne_empty.mp ⟨(hT.uniquePath o y).snd, ?_⟩
  rw [mem_treeDesc_iff, hT.isChild_def]
  exact ⟨(hT.uniquePath o y).adj_snd (SimpleGraph.Walk.not_nil_of_ne hy.symm),
    hT.isAncestor_root o _⟩

/-- Every finite tree has at least one leaf. -/
theorem exists_mem_treeLeaves [Finite V] (o : V) : (treeLeaves hT o).Nonempty := by
  obtain ⟨x, hx⟩ := exists_treeRank_eq_maxTreeRank T o
  refine ⟨x, (mem_treeLeaves_iff hT).mpr (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)⟩
  rw [mem_treeDesc_iff] at hy; have hle := treeRank_le_maxTreeRank T o y
  have hlt : treeRank T o x < treeRank T o y := by
    rw [treeRank_def, treeRank_def, ← SimpleGraph.vertexLength_def,
      ← SimpleGraph.vertexLength_def, hy.vertexLength_eq]; omega
  omega

/-- Every finite nontrivial tree has at least one non-root leaf. -/
theorem exists_mem_treeLeaves_ne [Finite V] [Nontrivial V] (o : V) :
    ∃ x ∈ treeLeaves hT o, x ≠ o :=
  let ⟨x, hx⟩ := exists_mem_treeLeaves hT o; ⟨x, hx, fun h ↦ root_notMem_treeLeaves hT o (h ▸ hx)⟩

/-- The vertex set `V_x^T` of the subtree rooted at `x`. -/
def subtreeVertices (o x : V) : Set V := hT.sector o x
theorem subtreeVertices_def (o x : V) : subtreeVertices hT o x = hT.sector o x := by rfl
@[simp] theorem mem_subtreeVertices_iff {o x y : V} :
    y ∈ subtreeVertices hT o x ↔ hT.IsAncestor o x y := by
  rw [subtreeVertices_def, hT.mem_sector_iff]
theorem self_mem_subtreeVertices (o x : V) : x ∈ subtreeVertices hT o x := by
  rw [subtreeVertices_def]; exact hT.self_mem_sector o x
@[simp] theorem subtreeVertices_root (o : V) : subtreeVertices hT o o = Set.univ := by
  rw [subtreeVertices_def, hT.sector_root]
theorem root_notMem_subtreeVertices_of_ne {o x : V} (hx : x ≠ o) :
    o ∉ subtreeVertices hT o x := by
  rw [mem_subtreeVertices_iff, hT.isAncestor_root_iff]; exact hx
theorem subtreeVertices_eq_insert_biUnion_treeDesc (o x : V) :
    subtreeVertices hT o x = insert x (⋃ y ∈ treeDesc hT o x, subtreeVertices hT o y) := by
  rw [subtreeVertices_def, treeDesc_def]
  simpa only [subtreeVertices_def] using hT.sector_eq_insert_biUnion_children o x
theorem disjoint_subtreeVertices_of_mem_treeDesc_ne {o x y₁ y₂ : V} (hy₁ : y₁ ∈ treeDesc hT o x)
    (hy₂ : y₂ ∈ treeDesc hT o x) (hne : y₁ ≠ y₂) :
    Disjoint (subtreeVertices hT o y₁) (subtreeVertices hT o y₂) := by
  rw [mem_treeDesc_iff] at hy₁ hy₂; rw [subtreeVertices_def, subtreeVertices_def]
  exact hT.disjoint_sector_of_isChild_ne hy₁ hy₂ hne
theorem subtreeVertices_eq_singleton_of_mem_treeLeaves {o x : V} (hx : x ∈ treeLeaves hT o) :
    subtreeVertices hT o x = {x} := by
  rw [mem_treeLeaves_iff] at hx; rw [subtreeVertices_eq_insert_biUnion_treeDesc, hx]; simp
theorem mem_treeLeaves_iff_subtreeVertices_eq_singleton {o x : V} :
    x ∈ treeLeaves hT o ↔ subtreeVertices hT o x = {x} := by
  refine ⟨subtreeVertices_eq_singleton_of_mem_treeLeaves hT, fun hsub ↦ ?_⟩
  rw [mem_treeLeaves_iff]; refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  rw [mem_treeDesc_iff] at hy
  have hy_mem : y ∈ subtreeVertices hT o x := (mem_subtreeVertices_iff hT).mpr hy.isAncestor
  rw [hsub, Set.mem_singleton_iff] at hy_mem; exact hy.ne hy_mem.symm

/-- Characterization of `subtreeVertices hT o x` (`x ≠ o`) as vertices reachable from `x` in
`T.deleteEdges {predEdge hT o x}`. -/
theorem mem_subtreeVertices_iff_reachable_deleteEdges {o x y : V} (hx : x ≠ o) :
    y ∈ subtreeVertices hT o x ↔ (T.deleteEdges {predEdge hT o x}).Reachable x y := by
  let p := treePred hT o x
  have hconcat : (hT.uniquePath o p).concat (adj_treePred hT hx) = hT.uniquePath o x :=
    (hT.isAcyclic.path_concat (hT.uniquePath_isPath o p) (hT.uniquePath_isPath o x)
      (adj_treePred hT hx)
      (by dsimp only [p]; rw [treePred_def]; exact hT.treeParent_isAncestor hx)).symm
  have hp_supp : p ∈ (hT.uniquePath o x).support := by
    rw [← hconcat, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ (hT.uniquePath o p).end_mem_support
  have hp_ne : p ≠ x := treePred_ne_self hT hx
  constructor
  · intro hy; rw [mem_subtreeVertices_iff, hT.isAncestor_def] at hy
    have happ := hT.uniquePath_append_of_mem_support hy
    have hnd := (hT.uniquePath_isPath o y).support_nodup
    have htail : ∀ {u v : V} (w : T.Walk u v), p ∈ w.support → p ≠ u → p ∈ w.support.tail := by
      intro u v w hw hpu; cases w with
      | nil => exact absurd (by simpa using hw) hpu
      | cons _ _ =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, List.tail_cons] at hw ⊢
        exact hw.resolve_left hpu
    have hp_not_q : p ∉ (hT.uniquePath x y).support := fun hmem ↦ by
      rw [← happ, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
      exact hnd.2.2 p hp_supp p (htail _ hmem hp_ne) rfl
    exact SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath x y, fun hedges ↦
      hp_not_q ((hT.uniquePath x y).fst_mem_support_of_mem_edges (predEdge_def hT o x ▸ hedges))⟩
  · intro hreach
    have hnot_px : ¬(T.deleteEdges {predEdge hT o x}).Reachable p x := by
      rw [predEdge_def, ← SimpleGraph.isBridge_iff]
      exact SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic (predEdge_mem_edgeSet hT hx)
    have hx_not_p : x ∉ (hT.uniquePath o p).support := fun hxmem ↦ by
      have hle := hT.vertexLength_le_of_isAncestor hxmem
      have hstep := treeRank_treePred_add_one hT hx
      rw [treeRank_def, treeRank_def, ← SimpleGraph.vertexLength_def,
        ← SimpleGraph.vertexLength_def] at hstep
      change T.vertexLength o p + 1 = T.vertexLength o x at hstep; omega
    have hreach_op : (T.deleteEdges {predEdge hT o x}).Reachable o p :=
      SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath o p, fun hed ↦
        hx_not_p ((hT.uniquePath o p).snd_mem_support_of_mem_edges (predEdge_def hT o x ▸ hed))⟩
    have hnot_oy : ¬(T.deleteEdges {predEdge hT o x}).Reachable o y := fun hoy ↦
      hnot_px (hreach_op.symm.trans (hoy.trans hreach.symm))
    have hed_oy : predEdge hT o x ∈ (hT.uniquePath o y).edges := by
      rw [predEdge_def]; exact (hT.uniquePath o y).mem_edges_of_not_reachable_deleteEdges hnot_oy
    rw [predEdge_def] at hed_oy
    exact (mem_subtreeVertices_iff hT).mpr
      ((hT.uniquePath o y).snd_mem_support_of_mem_edges hed_oy)

/-- Subtree vertices `V_x^T` (`x ≠ o`) equal the connected component of `x` after deleting
`predEdge hT o x`. -/
theorem subtreeVertices_eq_connectedComponent_deleteEdges {o x : V} (hx : x ≠ o) :
    subtreeVertices hT o x = ((T.deleteEdges {predEdge hT o x}).connectedComponentMk x).supp := by
  ext y; rw [mem_subtreeVertices_iff_reachable_deleteEdges hT hx,
    SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    SimpleGraph.reachable_comm]
end TreeSubtrees

/-- Directed distance `d (pred_T(x)) x` along the predecessor edge of `x`. -/
noncomputable def edgeDist {V : Type u} (d : V → V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (o x : V) : ℝ := d (hT.treeParent o x) x
theorem edgeDist_def {V : Type u} (d : V → V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (o x : V) : edgeDist d hT o x = d (treePred hT o x) x := by rfl

/-- Symmetric edge length on `Sym2 V`, coinciding with `d x y` whenever `d` is symmetric. -/
noncomputable def sym2Dist {V : Type u} (d : V → V → ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ (d x y + d y x) / 2, fun x y ↦ by dsimp only; rw [add_comm]⟩ e
theorem sym2Dist_def {V : Type u} (d : V → V → ℝ) (e : Sym2 V) :
    sym2Dist d e = Sym2.lift ⟨fun x y ↦ (d x y + d y x) / 2,
      fun x y ↦ by dsimp only; rw [add_comm]⟩ e := by rfl
theorem sym2Dist_mk {V : Type u} (d : V → V → ℝ) (x y : V) :
    sym2Dist d s(x, y) = (d x y + d y x) / 2 := by rw [sym2Dist_def, Sym2.lift_mk]
@[simp] theorem sym2Dist_mk_of_symm {V : Type u} {d : V → V → ℝ}
    (hd : ∀ x y, d x y = d y x) (x y : V) : sym2Dist d s(x, y) = d x y := by
  rw [sym2Dist_mk, hd y x]; ring
theorem sym2Dist_predEdge_of_symm {V : Type u} {d : V → V → ℝ}
    (hd : ∀ x y, d x y = d y x) {T : SimpleGraph V} (hT : T.IsTree) (o x : V) :
    sym2Dist d (predEdge hT o x) = edgeDist d hT o x := by
  rw [predEdge_def, edgeDist_def, sym2Dist_mk_of_symm hd]

/-- Subtree coefficient sum `c_T(x, a) = ∑_{y ∈ V_x^T} a_y`. -/
noncomputable def subtreeCoeff {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (o x : V) (a : V → ℝ) : ℝ := ∑ᶠ y ∈ subtreeVertices hT o x, a y
theorem subtreeCoeff_def {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (o x : V) (a : V → ℝ) : subtreeCoeff hT o x a = ∑ᶠ y ∈ subtreeVertices hT o x, a y := by rfl
theorem subtreeCoeff_congr_of_ne {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {o x : V} (hx : x ≠ o) {a b : V → ℝ} (h : ∀ y ≠ o, a y = b y) :
    subtreeCoeff hT o x a = subtreeCoeff hT o x b := by
  rw [subtreeCoeff_def, subtreeCoeff_def]
  exact finsum_mem_congr rfl fun y hy ↦
    h y (fun h0 ↦ root_notMem_subtreeVertices_of_ne hT hx (h0 ▸ hy))
@[simp] theorem subtreeCoeff_zero {V : Type u} {T : SimpleGraph V} (hT : T.IsTree) (o x : V) :
    subtreeCoeff hT o x 0 = 0 := by simp [subtreeCoeff_def]
theorem subtreeCoeff_add {V : Type u} [Finite V] {T : SimpleGraph V} (hT : T.IsTree)
    (o x : V) (a b : V → ℝ) :
    subtreeCoeff hT o x (a + b) = subtreeCoeff hT o x a + subtreeCoeff hT o x b := by
  simp only [subtreeCoeff_def, Pi.add_apply]; exact finsum_mem_add_distrib (Set.toFinite _)
theorem subtreeCoeff_smul {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    (o x : V) (c : ℝ) (a : V → ℝ) :
    subtreeCoeff hT o x (c • a) = c * subtreeCoeff hT o x a := by
  simp only [subtreeCoeff_def, Pi.smul_apply, smul_eq_mul]
  exact (mul_finsum_mem (s := subtreeVertices hT o x) a c).symm
theorem subtreeCoeff_of_mem_treeLeaves {V : Type u} {T : SimpleGraph V} (hT : T.IsTree)
    {o x : V} (hx : x ∈ treeLeaves hT o) (a : V → ℝ) : subtreeCoeff hT o x a = a x := by
  rw [subtreeCoeff_def, subtreeVertices_eq_singleton_of_mem_treeLeaves hT hx,
    finsum_mem_singleton]

/-- Recursive decomposition `c_T(x, a) = a x + ∑_{y ∈ desc_T(x)} c_T(y, a)`. -/
theorem subtreeCoeff_eq_add_finsum_treeDesc {V : Type u} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (o x : V) (a : V → ℝ) :
    subtreeCoeff hT o x a = a x + ∑ᶠ y ∈ treeDesc hT o x, subtreeCoeff hT o y a := by
  rw [subtreeCoeff_def, subtreeVertices_eq_insert_biUnion_treeDesc]
  have hx_not : x ∉ ⋃ y ∈ treeDesc hT o x, subtreeVertices hT o y := by
    simp only [Set.mem_iUnion, mem_treeDesc_iff, mem_subtreeVertices_iff, not_exists]
    exact fun y hy hanc ↦ hy.ne (hT.isAncestor_antisymm hy.isAncestor hanc)
  rw [finsum_mem_insert a hx_not (Set.toFinite _)]; congr 1
  exact finsum_mem_biUnion (fun _ hy₁ _ hy₂ hne ↦
    disjoint_subtreeVertices_of_mem_treeDesc_ne hT hy₁ hy₂ hne) (Set.toFinite _)
    (fun _ _ ↦ Set.toFinite _)

section TreeFunctionals
variable {p : ℝ} {V : Type u} {d : V → V → ℝ} {o : V} {T : SimpleGraph V}
/-- The `p`-th power tree objective `∑_{x ≠ o} |c_T(x, a) * d(pred_T(x), x)| ^ p`. -/
noncomputable def treeFunctionalRpow (p : ℝ) {V : Type u} (d : V → V → ℝ) (o : V)
    {T : SimpleGraph V} (hT : T.IsTree) (a : V → ℝ) : ℝ :=
  ∑ᶠ x ∈ ({o}ᶜ : Set V), |subtreeCoeff hT o x a * d (treePred hT o x) x| ^ p
theorem treeFunctionalRpow_def (p : ℝ) {V : Type u} (d : V → V → ℝ) (o : V)
    {T : SimpleGraph V} (hT : T.IsTree) (a : V → ℝ) :
    treeFunctionalRpow p d o hT a =
      ∑ᶠ x ∈ ({o}ᶜ : Set V), |subtreeCoeff hT o x a * d (treePred hT o x) x| ^ p := by rfl

/-- The tree norm functional `T_d(a) = (treeFunctionalRpow p d o hT a) ^ (1 / p)`. -/
noncomputable def treeFunctional (p : ℝ) {V : Type u} (d : V → V → ℝ) (o : V)
    {T : SimpleGraph V} (hT : T.IsTree) (a : V → ℝ) : ℝ :=
  (treeFunctionalRpow p d o hT a) ^ (1 / p)
theorem treeFunctional_def (p : ℝ) {V : Type u} (d : V → V → ℝ) (o : V)
    {T : SimpleGraph V} (hT : T.IsTree) (a : V → ℝ) :
    treeFunctional p d o hT a = (treeFunctionalRpow p d o hT a) ^ (1 / p) := by rfl
theorem treeFunctionalRpow_nonneg (p : ℝ) (d : V → V → ℝ) (o : V)
    (hT : T.IsTree) (a : V → ℝ) : 0 ≤ treeFunctionalRpow p d o hT a := by
  rw [treeFunctionalRpow_def, finsum_mem_def]
  exact finsum_induction (fun y : ℝ ↦ 0 ≤ y) le_rfl (fun _ _ ↦ add_nonneg)
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) x
theorem treeFunctional_nonneg (p : ℝ) (d : V → V → ℝ) (o : V)
    (hT : T.IsTree) (a : V → ℝ) : 0 ≤ treeFunctional p d o hT a := by
  rw [treeFunctional_def]; exact Real.rpow_nonneg (treeFunctionalRpow_nonneg p d o hT a) (1 / p)
theorem treeFunctional_rpow (hp : 0 < p) (d : V → V → ℝ) (o : V) (hT : T.IsTree) (a : V → ℝ) :
    (treeFunctional p d o hT a) ^ p = treeFunctionalRpow p d o hT a := by
  rw [treeFunctional_def, ← Real.rpow_mul (treeFunctionalRpow_nonneg p d o hT a),
    one_div_mul_cancel hp.ne', Real.rpow_one]
theorem treeFunctionalRpow_congr_of_ne (hT : T.IsTree) {a b : V → ℝ} (h : ∀ x ≠ o, a x = b x) :
    treeFunctionalRpow p d o hT a = treeFunctionalRpow p d o hT b := by
  rw [treeFunctionalRpow_def, treeFunctionalRpow_def]
  exact finsum_mem_congr rfl fun x hx ↦ by
    rw [subtreeCoeff_congr_of_ne hT (Set.mem_compl_singleton_iff.mp hx) h]
theorem treeFunctional_congr_of_ne (hT : T.IsTree) {a b : V → ℝ} (h : ∀ x ≠ o, a x = b x) :
    treeFunctional p d o hT a = treeFunctional p d o hT b := by
  rw [treeFunctional_def, treeFunctional_def, treeFunctionalRpow_congr_of_ne hT h]
@[simp] theorem treeFunctionalRpow_zero (hp : 0 < p) (d : V → V → ℝ) (o : V) (hT : T.IsTree) :
    treeFunctionalRpow p d o hT 0 = 0 := by
  rw [treeFunctionalRpow_def]; simp [Real.zero_rpow hp.ne']
@[simp] theorem treeFunctional_zero (hp : 0 < p) (d : V → V → ℝ) (o : V) (hT : T.IsTree) :
    treeFunctional p d o hT 0 = 0 := by
  rw [treeFunctional_def, treeFunctionalRpow_zero hp, Real.zero_rpow (one_div_ne_zero hp.ne')]
theorem treeFunctionalRpow_smul (hp : 0 < p) (d : V → V → ℝ) (o : V) (hT : T.IsTree)
    (c : ℝ) (a : V → ℝ) :
    treeFunctionalRpow p d o hT (c • a) = |c| ^ p * treeFunctionalRpow p d o hT a := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, treeFunctionalRpow_zero hp, abs_zero, Real.zero_rpow hp.ne', zero_mul]
  · rw [treeFunctionalRpow_def, treeFunctionalRpow_def, mul_finsum_mem]
    exact finsum_mem_congr rfl fun x _ ↦ by
      rw [subtreeCoeff_smul, mul_assoc, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
theorem treeFunctional_smul (hp : 0 < p) (d : V → V → ℝ) (o : V) (hT : T.IsTree)
    (c : ℝ) (a : V → ℝ) : treeFunctional p d o hT (c • a) = |c| * treeFunctional p d o hT a := by
  rw [treeFunctional_def, treeFunctional_def, treeFunctionalRpow_smul hp,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) (treeFunctionalRpow_nonneg p d o hT a),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]
theorem treeFunctionalRpow_eq_sum_erase [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (o : V) (hT : T.IsTree) (a : V → ℝ) :
    treeFunctionalRpow p d o hT a =
      ∑ x ∈ Finset.univ.erase o, |subtreeCoeff hT o x a * d (treePred hT o x) x| ^ p := by
  rw [treeFunctionalRpow_def, compl_singleton_eq_coe_erase, finsum_mem_coe_finset]
theorem treeFunctionalRpow_eq_sum_subtype [Finite V]
    (d : V → V → ℝ) (o : V) [Fintype {x : V // x ≠ o}] (hT : T.IsTree) (a : V → ℝ) :
    treeFunctionalRpow p d o hT a =
      ∑ u : {x : V // x ≠ o}, |subtreeCoeff hT o u.1 a * d (treePred hT o u.1) u.1| ^ p := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  rw [treeFunctionalRpow_eq_sum_erase]
  exact Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ : {x : V // x ≠ o}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)
theorem treeFunctional_eq_sum_erase_rpow [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (o : V) (hT : T.IsTree) (a : V → ℝ) :
    treeFunctional p d o hT a =
      (∑ x ∈ Finset.univ.erase o, |subtreeCoeff hT o x a * d (treePred hT o x) x| ^ p) ^
        (1 / p) := by
  rw [treeFunctional_def, treeFunctionalRpow_eq_sum_erase]
end TreeFunctionals
end RootedTrees

/-! ### 3. Carathéodory Ball Lemma, Tree Bases, Coefficients, and Norm Algorithm -/

section AlgorithmProof
/-! #### 3.1 Carathéodory Basis Formula -/

section PConvexHullBall
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [Norm X] [FiniteDimensional ℝ X]
  {p : ℝ} {Z : Set X}

/-- `p`-th power `IsLeast` basis formula on a finite-dimensional `p`-Banach space whose closed
unit ball equals `Convex.pConvexHull p Z`. -/
theorem pConvexHullBall_basis_rpow_isLeast (hX : NormedSpace.IsPBanachSpace X p)
    (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) (hZball : Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    IsLeast {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = ∑ i, |a i| ^ p} (‖x‖ ^ p) :=
  Convex.isLeast_basis_norm_rpow hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hZsub hZball x

/-- `IsLeast` basis formula on a finite-dimensional `p`-Banach space whose closed unit ball
equals `Convex.pConvexHull p Z`. -/
theorem pConvexHullBall_basis_isLeast (hX : NormedSpace.IsPBanachSpace X p)
    (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) (hZball : Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    IsLeast {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = (∑ i, |a i| ^ p) ^ (1 / p)} ‖x‖ :=
  Convex.isLeast_basis_norm hX.isPSubadditiveNorm hX.norm_eq_zero hX.norm_smul hZsub hZball x

/-- `sInf` basis formula on a finite-dimensional `p`-Banach space whose closed unit ball equals
`Convex.pConvexHull p Z`. -/
theorem pConvexHullBall_basis_formula (hX : NormedSpace.IsPBanachSpace X p)
    (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) (hZball : Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    ‖x‖ = sInf {r : ℝ | ∃ (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
        (a : Fin (Module.finrank ℝ X) → ℝ),
        (∀ i, b i ∈ Z) ∧ x = ∑ i, a i • b i ∧ r = (∑ i, |a i| ^ p) ^ (1 / p)} :=
  hX.norm_eq_sInf_basis hZsub hZball x

/-- Unordered `Finset X` basis `IsLeast` formulation on a finite-dimensional `p`-Banach space. -/
theorem pConvexHullBall_finsetBasis_isLeast (hX : NormedSpace.IsPBanachSpace X p)
    (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) (hZball : Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    IsLeast {r : ℝ | ∃ (B : Finset X) (a : X → ℝ),
        (B : Set X) ⊆ Z ∧ LinearIndependent ℝ (Subtype.val : B → X) ∧
          Submodule.span ℝ (B : Set X) = ⊤ ∧ x = ∑ v ∈ B, a v • v ∧
          r = (∑ v ∈ B, |a v| ^ p) ^ (1 / p)} ‖x‖ := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨b, c, hbZ, hx_eq, hrpow⟩ := hX.exists_basis_norm_rpow_eq_sum hZsub hZball x
    let B : Finset X := Finset.univ.map ⟨b, b.injective⟩
    let a : X → ℝ := fun v ↦ ∑ i, if b i = v then c i else 0
    have ha : ∀ i, a (b i) = c i := fun i ↦ by
      dsimp only [a]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [b.injective.ne hj])
        (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hBZ : (B : Set X) ⊆ Z := fun v hv ↦ by
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨i, _, rfl⟩; exact hbZ i
    have hrange : (B : Set X) = Set.range b := by ext v; simp [B]
    have hsum_x : x = ∑ v ∈ B, a v • v := by
      rw [hx_eq, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ha i]
    have hsum_p : (∑ v ∈ B, |a v| ^ p) ^ (1 / p) = ‖x‖ := by
      have hse : ∑ v ∈ B, |a v| ^ p = ∑ i, |c i| ^ p := by
        rw [Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ha i]
      rw [hse, ← hrpow, ← Real.rpow_mul (hX.norm_nonneg x), mul_one_div_cancel hX.pos.ne',
        Real.rpow_one]
    exact ⟨B, a, hBZ, b.linearIndependent.linearIndepOn_id' hrange.symm, hrange ▸ b.span_eq,
      hsum_x, hsum_p.symm⟩
  · rintro r ⟨B, a, hBZ, _, _, hx_eq, rfl⟩
    have hrpow : ‖x‖ ^ p ≤ ∑ v ∈ B, |a v| ^ p := hx_eq ▸
      Convex.norm_rpow_le_sum_of_subset_closedUnitBall
        hX.isPSubadditiveNorm hX.norm_smul B (fun v hv ↦ hZsub (hBZ hv)) a
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg x) p) hrpow
      (one_div_pos.mpr hX.pos).le
    rwa [← Real.rpow_mul (hX.norm_nonneg x), mul_one_div_cancel hX.pos.ne', Real.rpow_one] at hpow

/-- Unordered `Finset X` basis `sInf` formulation on a finite-dimensional `p`-Banach space. -/
theorem pConvexHullBall_finsetBasis_formula (hX : NormedSpace.IsPBanachSpace X p)
    (hZsub : Z ⊆ {y : X | ‖y‖ ≤ 1}) (hZball : Convex.pConvexHull p Z = {y : X | ‖y‖ ≤ 1})
    (x : X) :
    ‖x‖ = sInf {r : ℝ | ∃ (B : Finset X) (a : X → ℝ),
        (B : Set X) ⊆ Z ∧ LinearIndependent ℝ (Subtype.val : B → X) ∧
          Submodule.span ℝ (B : Set X) = ⊤ ∧ x = ∑ v ∈ B, a v • v ∧
          r = (∑ v ∈ B, |a v| ^ p) ^ (1 / p)} :=
  (pConvexHullBall_finsetBasis_isLeast hX hZsub hZball x).csInf_eq.symm
end PConvexHullBall

/-! #### 3.2 Tree Bases and Characterization of All Bases -/

section AllBases
section DiffDefs
variable {V : Type u} {X : Type v} [AddCommGroup X] [Module ℝ X]
/-- The scaled difference set `{(e x - e y) / c x y | x ≠ y}`. -/
def diffSet (e : V → X) (c : V → V → ℝ) : Set X :=
  {z : X | ∃ x y : V, x ≠ y ∧ (c x y)⁻¹ • (e x - e y) = z}
theorem diffSet_def (e : V → X) (c : V → V → ℝ) :
    diffSet e c = {z : X | ∃ x y : V, x ≠ y ∧ (c x y)⁻¹ • (e x - e y) = z} := by rfl
@[simp] theorem mem_diffSet_iff {e : V → X} {c : V → V → ℝ} {z : X} :
    z ∈ diffSet e c ↔ ∃ x y : V, x ≠ y ∧ (c x y)⁻¹ • (e x - e y) = z := by exact Iff.rfl

/-- Canonical root-oriented tree family `{(e x - e (pred_T x)) / c x (pred_T x) | x ≠ o}`. -/
noncomputable def treeBasisFamily (e : V → X) (c : V → V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (u : {x : V // x ≠ o}) : X :=
  (c u.1 (treePred hT o u.1))⁻¹ • (e u.1 - e (treePred hT o u.1))
theorem treeBasisFamily_def (e : V → X) (c : V → V → ℝ) {T : SimpleGraph V} (hT : T.IsTree)
    (o : V) (u : {x : V // x ≠ o}) :
    treeBasisFamily e c hT o u =
      (c u.1 (treePred hT o u.1))⁻¹ • (e u.1 - e (treePred hT o u.1)) := by rfl
theorem treeBasisFamily_mem_diffSet (e : V → X) (c : V → V → ℝ) {T : SimpleGraph V}
    (hT : T.IsTree) (o : V) (u : {x : V // x ≠ o}) : treeBasisFamily e c hT o u ∈ diffSet e c :=
  ⟨u.1, treePred hT o u.1, (treePred_ne_self hT u.2).symm, rfl⟩
end DiffDefs

section BasisProps
variable {V : Type u} {X : Type v} [Finite V] [AddCommGroup X] [Module ℝ X] {o : V}
omit [Finite V] in
private lemma treeBasis_span_top (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u)
    {T : SimpleGraph V} (hT : T.IsTree) :
    ⊤ ≤ Submodule.span ℝ
      (Set.range (fun u : {x : V // x ≠ o} ↦ e u.1 - e (treePred hT o u.1))) := by
  let v : {x : V // x ≠ o} → X := fun u ↦ e u.1 - e (treePred hT o u.1)
  have he_mem : ∀ n : ℕ, ∀ x : V, treeRank T o x = n → e x ∈ Submodule.span ℝ (Set.range v) := by
    intro n; induction n with
    | zero => intro x hx; rw [(treeRank_eq_zero_iff hT).mp hx, heo]; exact Submodule.zero_mem _
    | succ n ih =>
      intro x hx
      have hxo : x ≠ o := fun h ↦ by rw [h, treeRank_root] at hx; omega
      have hpred := ih (treePred hT o x) (by have hst := treeRank_treePred_add_one hT hxo; omega)
      simpa [v] using
        Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self ⟨x, hxo⟩)) hpred
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨u, rfl⟩; rw [← heb u]; exact he_mem (treeRank T o u.1) u.1 rfl

/-- The canonical root-oriented tree basis `treeBasis` associated to any rooted tree `T`. -/
noncomputable def treeBasis (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X) (heo : e o = 0)
    (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {T : SimpleGraph V} (hT : T.IsTree) :
    Module.Basis {x : V // x ≠ o} ℝ X :=
  let _ : Fintype {x : V // x ≠ o} := Fintype.ofFinite _
  have _ : Module.Finite ℝ X := Module.Finite.of_basis b
  let b₁ := basisOfTopLeSpanOfCardEqFinrank
    (fun u : {x : V // x ≠ o} ↦ e u.1 - e (treePred hT o u.1))
    (treeBasis_span_top b e heo heb hT) (Module.finrank_eq_card_basis b).symm
  b₁.unitsSMul fun u ↦ Units.mk0 (c u.1 (treePred hT o u.1))⁻¹
    (inv_ne_zero (hc _ _ (treePred_ne_self hT u.2).symm))
@[simp] theorem treeBasis_apply (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {T : SimpleGraph V} (hT : T.IsTree)
    (u : {x : V // x ≠ o}) : treeBasis b e heo heb c hc hT u = treeBasisFamily e c hT o u := by
  let _ : Fintype {x : V // x ≠ o} := Fintype.ofFinite _
  have _ : Module.Finite ℝ X := Module.Finite.of_basis b
  dsimp only [treeBasis]
  rw [Module.Basis.unitsSMul_apply, Units.smul_mk0, treeBasisFamily_def]
  convert congrArg ((c u.1 (treePred hT o u.1))⁻¹ • ·)
    (congrFun (coe_basisOfTopLeSpanOfCardEqFinrank _ _ _) u)

omit [Finite V] [AddCommGroup X] [Module ℝ X] in
private lemma rep_ne_of_edgeSet {T : SimpleGraph V} (rep : T.edgeSet → V × V)
    (hrep : ∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1) (ed : T.edgeSet) :
    (rep ed).1 ≠ (rep ed).2 :=
  (show T.Adj (rep ed).1 (rep ed).2 by rw [← T.mem_edgeSet, hrep ed]; exact ed.2).ne

private noncomputable def treeOrientUnit (c : V → V → ℝ) (hc : ∀ x y : V, x ≠ y → c x y ≠ 0)
    {T : SimpleGraph V} (hT : T.IsTree) (o : V) (rep : T.edgeSet → V × V)
    (hrep : ∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1)
    (u : {x : V // x ≠ o}) : ℝˣ :=
  let ed := predEdgeEquivNonRoot hT o u
  by
    classical
    exact if (rep ed).1 = u.1 then 1
    else Units.mk0 (-(c (rep ed).1 (rep ed).2)⁻¹ * c u.1 (treePred hT o u.1))
      (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hc _ _ (rep_ne_of_edgeSet rep hrep ed))))
        (hc _ _ (treePred_ne_self hT u.2).symm))

/-- Algebraic basis of `X` induced by any choice of one orientation `rep ed` per edge of `T`. -/
noncomputable def orientedTreeBasis (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {T : SimpleGraph V} (hT : T.IsTree)
    (rep : T.edgeSet → V × V) (hrep : ∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1) :
    Module.Basis T.edgeSet ℝ X :=
  ((treeBasis b e heo heb c hc hT).unitsSMul
    (treeOrientUnit c hc hT o rep hrep)).reindex (predEdgeEquivNonRoot hT o)
@[simp] theorem orientedTreeBasis_apply (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {T : SimpleGraph V} (hT : T.IsTree)
    (rep : T.edgeSet → V × V) (hrep : ∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1)
    (ed : T.edgeSet) :
    orientedTreeBasis b e heo heb c hc hT rep hrep ed =
      (c (rep ed).1 (rep ed).2)⁻¹ • (e (rep ed).1 - e (rep ed).2) := by
  classical
  let u := (predEdgeEquivNonRoot hT o).symm ed
  have hu_ed : predEdgeEquivNonRoot hT o u = ed := (predEdgeEquivNonRoot hT o).apply_symm_apply ed
  have hsym : s((rep ed).1, (rep ed).2) = s(treePred hT o u.1, u.1) := by
    rw [hrep ed, ← hu_ed, predEdgeEquivNonRoot_apply, predEdge_def]
  dsimp only [orientedTreeBasis]
  rw [Module.Basis.reindex_apply, Module.Basis.unitsSMul_apply, treeBasis_apply,
    treeBasisFamily_def]
  change ((treeOrientUnit c hc hT o rep hrep u : ℝ)) •
    ((c u.1 (treePred hT o u.1))⁻¹ • (e u.1 - e (treePred hT o u.1))) = _
  dsimp only [treeOrientUnit]; split_ifs with hcond
  · rw [Units.val_one, one_smul]; rw [hu_ed] at hcond
    rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans hcond) (treePred_ne_self hT u.2)
    · rw [h1, h2]
  · simp only [Units.val_mk0, smul_smul]; rw [hu_ed] at hcond ⊢
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
    · rw [h1, h2, mul_assoc, mul_inv_cancel₀ (hc _ _ (treePred_ne_self hT u.2).symm),
        mul_one, neg_smul, ← smul_neg, neg_sub]
    · exact absurd h1 hcond
theorem orientedTreeBasis_mem_diffSet (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {T : SimpleGraph V} (hT : T.IsTree)
    (rep : T.edgeSet → V × V) (hrep : ∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1)
    (ed : T.edgeSet) :
    orientedTreeBasis b e heo heb c hc hT rep hrep ed ∈ diffSet e c := by
  rw [orientedTreeBasis_apply]; exact ⟨(rep ed).1, (rep ed).2, rep_ne_of_edgeSet rep hrep ed, rfl⟩

omit [Finite V] in
private lemma edge_eq_of_smul_sub_eq (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u)
    {u₁ v₁ u₂ v₂ : V} (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (heq : α₁ • (e u₁ - e v₁) = α₂ • (e u₂ - e v₂)) : s(u₁, v₁) = s(u₂, v₂) := by
  classical
  let _ : DecidableEq V := Classical.decEq V
  have hrepr : ∀ (x : V) (w : {w : V // w ≠ o}), b.repr (e x) w = if x = w.1 then 1 else 0 := by
    intro x w; by_cases hx : x = o
    · rw [hx, heo, map_zero, Finsupp.zero_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm w.2)]
    · rw [heb ⟨x, hx⟩, b.repr_self, Finsupp.single_apply]
      split_ifs with hs ht <;> simp_all [Subtype.ext_iff]
  have hsupp : ∀ z ≠ o, (z = u₁ ∨ z = v₁) ↔ (z = u₂ ∨ z = v₂) := by
    intro z hz; have hzw := congrArg (fun v ↦ b.repr v ⟨z, hz⟩) heq
    simp only [map_smul, map_sub, Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, hrepr] at hzw
    have hne_iff : ∀ u v : V, u ≠ v →
        ((if u = z then (1 : ℝ) else 0) - (if v = z then 1 else 0) ≠ 0 ↔ z = u ∨ z = v) := by
      intro u v huv; split_ifs <;> simp_all [eq_comm]
    rw [← hne_iff u₁ v₁ h1, ← hne_iff u₂ v₂ h2]
    constructor <;> intro hne h0
    · exact hne ((mul_eq_zero.mp (show α₁ * ((if u₁ = z then (1 : ℝ) else 0) -
        if v₁ = z then 1 else 0) = 0 by rw [hzw, h0, mul_zero])).resolve_left hα₁)
    · exact hne ((mul_eq_zero.mp (show α₂ * ((if u₂ = z then (1 : ℝ) else 0) -
        if v₂ = z then 1 else 0) = 0 by rw [← hzw, h0, mul_zero])).resolve_left hα₂)
  rw [Sym2.eq_iff]
  have hone : ∀ {a₁ b₁ a₂ b₂ : V}, a₁ = o → a₁ ≠ b₁ → a₂ ≠ b₂ →
      (∀ z ≠ o, (z = a₁ ∨ z = b₁) ↔ (z = a₂ ∨ z = b₂)) →
      (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := fun {a₁ b₁ a₂ b₂} ha₁ hne1 hne2 hs ↦ by
    rcases (hs b₁ (ha₁ ▸ hne1.symm)).mp (Or.inr rfl) with rfl | rfl
    · refine Or.inr ⟨by_contra fun hne ↦ ?_, rfl⟩
      rcases (hs b₂ (ha₁ ▸ Ne.symm hne)).mpr (Or.inr rfl) with h | h
      · exact hne h.symm
      · exact hne2 h.symm
    · refine Or.inl ⟨by_contra fun hne ↦ ?_, rfl⟩
      rcases (hs a₂ (ha₁ ▸ Ne.symm hne)).mpr (Or.inl rfl) with h | h
      · exact hne h.symm
      · exact hne2 h
  rcases eq_or_ne u₁ o with hu₁ | hu₁
  · exact hone hu₁ h1 h2 hsupp
  · rcases eq_or_ne v₁ o with hv₁ | hv₁
    · exact (hone hv₁ h1.symm h2 fun z hz ↦ by
        simpa only [or_comm] using hsupp z hz).symm.imp
        (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩) (fun ⟨ha, hb⟩ ↦ ⟨hb, ha⟩)
    · rcases (hsupp u₁ hu₁).mp (Or.inl rfl) with rfl | rfl <;>
        rcases (hsupp v₁ hv₁).mp (Or.inr rfl) with h | h
      · exact absurd h.symm h1
      · exact Or.inl ⟨rfl, h⟩
      · exact Or.inr ⟨rfl, h⟩
      · exact absurd h.symm h1

/-- Every basis `B ⊆ diffSet e c` of `X` arises from a unique rooted tree `T` (`T.IsTree`) by
choosing one orientation per edge of `T`. -/
theorem existsUnique_tree_of_isBasis_subset_diffSet (b : Module.Basis {x : V // x ≠ o} ℝ X)
    (e : V → X) (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) {B : Set X} (hBsub : B ⊆ diffSet e c)
    (hBli : LinearIndependent ℝ (Subtype.val : B → X)) (hBsp : Submodule.span ℝ B = ⊤) :
    ∃! T : SimpleGraph V, T.IsTree ∧ ∃ rep : T.edgeSet → V × V,
      (∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1) ∧
      B = Set.range (fun ed : T.edgeSet ↦
        (c (rep ed).1 (rep ed).2)⁻¹ • (e (rep ed).1 - e (rep ed).2)) := by
  classical
  let _ : Fintype {x : V // x ≠ o} := Fintype.ofFinite _
  have _ : Module.Finite ℝ X := Module.Finite.of_basis b
  have _ : Finite B := hBli.finite
  let _ : Fintype B := Fintype.ofFinite B
  let G : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧
        ((∃ z ∈ B, (c u v)⁻¹ • (e u - e v) = z) ∨ (∃ z ∈ B, (c v u)⁻¹ • (e v - e u) = z))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hex_pair : ∀ z : B, ∃ x y : V, x ≠ y ∧ (c x y)⁻¹ • (e x - e y) = z.1 := fun z ↦ hBsub z.2
  let px : B → V := fun z ↦ (hex_pair z).choose
  let py : B → V := fun z ↦ (hex_pair z).choose_spec.choose
  have hpxy : ∀ z : B, px z ≠ py z ∧ (c (px z) (py z))⁻¹ • (e (px z) - e (py z)) = z.1 :=
    fun z ↦ (hex_pair z).choose_spec.choose_spec
  let φ : B → G.edgeSet := fun z ↦
    ⟨s(px z, py z), G.mem_edgeSet.mpr ⟨(hpxy z).1, Or.inl ⟨z.1, z.2, (hpxy z).2⟩⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro z₁ z₂ hφ
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hφ) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Subtype.ext (by rw [← (hpxy z₁).2, ← (hpxy z₂).2, hx, hy])
    · by_contra hne
      let α : ℝ := -(c (px z₂) (py z₂))⁻¹ * c (px z₁) (py z₁)
      let g : B → ℝ := fun w ↦ if w = z₂ then 1 else if w = z₁ then -α else 0
      have hz2_eq : (z₂ : X) = α • (z₁ : X) := by
        rw [← (hpxy z₁).2, ← (hpxy z₂).2]; dsimp only [α]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hc _ _ (hpxy z₁).1), mul_one,
          neg_smul, ← smul_neg, neg_sub, hx, hy]
      have hsum : ∑ w : B, g w • (w : X) = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₂),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z₁⟩),
          Finset.sum_eq_zero (fun w hw ↦ by
            simp [g, (Finset.mem_erase.mp hw).1,
              (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1]), add_zero]
        simp [g, hne, hz2_eq]
      have h0 := Fintype.linearIndependent_iff.mp hBli g hsum z₂; simp [g] at h0
  have hφ_surj : Function.Surjective φ := by
    have haux : ∀ {u v : V} (huv : u ≠ v) (z : X) (hzB : z ∈ B),
        (c u v)⁻¹ • (e u - e v) = z → s(px ⟨z, hzB⟩, py ⟨z, hzB⟩) = s(u, v) := fun huv z hzB hz ↦
      edge_eq_of_smul_sub_eq b e heo heb (hpxy ⟨z, hzB⟩).1 huv
        (inv_ne_zero (hc _ _ (hpxy ⟨z, hzB⟩).1)) (inv_ne_zero (hc _ _ huv))
        (by rw [(hpxy ⟨z, hzB⟩).2, hz])
    rintro ⟨ed, hed⟩; induction ed using Sym2.inductionOn with
    | _ u v =>
      rw [G.mem_edgeSet] at hed
      rcases hed with ⟨huv, ⟨z, hzB, hz⟩ | ⟨z, hzB, hz⟩⟩
      · exact ⟨⟨z, hzB⟩, Subtype.ext (haux huv z hzB hz)⟩
      · exact ⟨⟨z, hzB⟩, Subtype.ext ((haux huv.symm z hzB hz).trans (Sym2.eq_swap))⟩
  let φEquiv : B ≃ G.edgeSet := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hwalk_sum : ∀ {u w : V} (p : G.Walk u w),
      (p.darts.map fun d ↦ e d.fst - e d.snd).sum = e u - e w := by
    intro u w p; induction p with
    | nil => simp
    | @cons a m _ _ _ ih =>
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, ih]
      exact sub_add_sub_cancel (e a) (e m) (e _)
  have hG_acyc : G.IsAcyclic := by
    intro v p hp
    let ψ : G.Dart → B := fun d ↦ φEquiv.symm ⟨d.edge, G.mem_edgeSet.mpr d.adj⟩
    let coeffD : G.Dart → ℝ := fun d ↦
      if px (ψ d) = d.fst then c d.fst d.snd else -(c d.snd d.fst)
    have hcoeff_ne : ∀ d : G.Dart, coeffD d ≠ 0 := fun d ↦ by
      dsimp only [coeffD]; split_ifs
      · exact hc _ _ d.adj.ne
      · exact neg_ne_zero.mpr (hc _ _ d.adj.ne.symm)
    have hdart_eq : ∀ d : G.Dart, e d.fst - e d.snd = coeffD d • ((ψ d : B) : X) := fun d ↦ by
      have hed : s(px (ψ d), py (ψ d)) = s(d.fst, d.snd) :=
        congrArg Subtype.val (φEquiv.apply_symm_apply ⟨d.edge, G.mem_edgeSet.mpr d.adj⟩)
      dsimp only [coeffD]
      rcases Sym2.eq_iff.mp hed with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [h1, ↓reduceIte]
        rw [← (hpxy (ψ d)).2, h1, h2, smul_smul, mul_inv_cancel₀ (hc _ _ d.adj.ne), one_smul]
      · have hne : px (ψ d) ≠ d.fst := h1 ▸ d.adj.ne.symm
        simp only [hne, ↓reduceIte]
        rw [← (hpxy (ψ d)).2, h1, h2, smul_smul, neg_mul,
          mul_inv_cancel₀ (hc _ _ d.adj.ne.symm), neg_one_smul, neg_sub]
    have hnodup_d : p.darts.Nodup :=
      List.Nodup.of_map SimpleGraph.Dart.edge hp.isTrail.edges_nodup
    have hinj_d := (List.nodup_map_iff_inj_on hnodup_d).mp hp.isTrail.edges_nodup
    have hinj_ψ : Set.InjOn ψ (p.darts.toFinset : Set G.Dart) := fun d₁ hd₁ d₂ hd₂ hψ ↦
      hinj_d d₁ (List.mem_toFinset.mp hd₁) d₂ (List.mem_toFinset.mp hd₂) <| by
        simpa [ψ, φEquiv] using congrArg (fun x : B ↦ (φEquiv x).1) hψ
    let g : B → ℝ := fun z ↦ if hz : ∃ d ∈ p.darts.toFinset, ψ d = z then coeffD hz.choose else 0
    have hsum0 : ∑ z : B, g z • (z : X) = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (p.darts.toFinset.image ψ)) fun z _ hz ↦ by
        have hnot : ¬∃ d ∈ p.darts.toFinset, ψ d = z :=
          fun ⟨d, hd, hdz⟩ ↦ hz (Finset.mem_image.mpr ⟨d, hd, hdz⟩)
        dsimp only [g]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_smul],
        Finset.sum_image hinj_ψ]
      have hcongr : ∑ d ∈ p.darts.toFinset, g (ψ d) • ((ψ d : B) : X) =
          ∑ d ∈ p.darts.toFinset, (e d.fst - e d.snd) := Finset.sum_congr rfl fun d hd ↦ by
        have hex : ∃ d' ∈ p.darts.toFinset, ψ d' = ψ d := ⟨d, hd, rfl⟩
        simp only [g, hex, ↓reduceDIte]
        rw [hinj_ψ hex.choose_spec.1 hd hex.choose_spec.2, ← hdart_eq d]
      rw [hcongr, List.sum_toFinset _ hnodup_d]; simpa using hwalk_sum p
    obtain ⟨d₀, hd₀⟩ := List.exists_mem_of_ne_nil p.darts (fun hemp ↦ by
      have h0 : p.length = 0 := by
        simpa [SimpleGraph.Walk.length_darts] using congrArg List.length hemp
      have h3 := hp.three_le_length; omega)
    have hzero := Fintype.linearIndependent_iff.mp hBli g hsum0 (ψ d₀)
    have hex : ∃ d ∈ p.darts.toFinset, ψ d = ψ d₀ := ⟨d₀, List.mem_toFinset.mpr hd₀, rfl⟩
    simp only [g, hex, ↓reduceDIte] at hzero; exact hcoeff_ne hex.choose hzero
  have hG_tree : G.IsTree := by
    let bB := Module.Basis.mk hBli (by simpa using hBsp.ge)
    have hcard_B : Fintype.card B = Fintype.card {x : V // x ≠ o} := by
      rw [← Module.finrank_eq_card_basis bB, Module.finrank_eq_card_basis b]
    have hcard_E : G.edgeSet.ncard = Fintype.card {x : V // x ≠ o} := by
      rw [← Nat.card_coe_set_eq, Nat.card_congr φEquiv.symm, Nat.card_eq_fintype_card, hcard_B]
    have hV_equiv : V ≃ Option {x : V // x ≠ o} :=
      { toFun := fun x ↦ if hx : x = o then none else some ⟨x, hx⟩
        invFun := fun | none => o | some u => u.1
        left_inv := fun x ↦ by by_cases hx : x = o <;> simp [hx]
        right_inv := fun x ↦ by cases x with | none => simp | some u => simp [u.2] }
    have hcard_V : Nat.card V = Fintype.card {x : V // x ≠ o} + 1 := by
      rw [Nat.card_congr hV_equiv, Nat.card_eq_fintype_card, Fintype.card_option]
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    exact ⟨hG_acyc, by omega⟩
  let rep : G.edgeSet → V × V := fun ed ↦ (px (φEquiv.symm ed), py (φEquiv.symm ed))
  have hrep : ∀ ed : G.edgeSet, s((rep ed).1, (rep ed).2) = ed.1 :=
    fun ed ↦ congrArg Subtype.val (φEquiv.apply_symm_apply ed)
  have hB_range : B = Set.range (fun ed : G.edgeSet ↦
      (c (rep ed).1 (rep ed).2)⁻¹ • (e (rep ed).1 - e (rep ed).2)) := by
    ext z; constructor
    · intro hz; refine ⟨φEquiv ⟨z, hz⟩, ?_⟩
      change (c (px (φEquiv.symm (φEquiv ⟨z, hz⟩))) (py (φEquiv.symm (φEquiv ⟨z, hz⟩))))⁻¹ •
        (e (px (φEquiv.symm (φEquiv ⟨z, hz⟩))) - e (py (φEquiv.symm (φEquiv ⟨z, hz⟩)))) = z
      rw [φEquiv.symm_apply_apply]; exact (hpxy ⟨z, hz⟩).2
    · rintro ⟨ed, rfl⟩; dsimp only [rep]; rw [(hpxy (φEquiv.symm ed)).2]; exact (φEquiv.symm ed).2
  refine ⟨G, ⟨hG_tree, rep, hrep, hB_range⟩, fun T' ⟨_, rep', hrep', hB'⟩ ↦ ?_⟩
  apply SimpleGraph.edgeSet_inj.mp; ext ed
  induction ed using Sym2.inductionOn with
  | _ u v =>
    rw [T'.mem_edgeSet, G.mem_edgeSet]; constructor
    · intro huv
      let ed' : T'.edgeSet := ⟨s(u, v), huv⟩
      have hz_mem : (c (rep' ed').1 (rep' ed').2)⁻¹ • (e (rep' ed').1 - e (rep' ed').2) ∈ B := by
        rw [hB']; exact ⟨ed', rfl⟩
      rcases Sym2.eq_iff.mp (hrep' ed') with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨huv.ne, Or.inl ⟨_, hz_mem, by rw [← hx, ← hy]⟩⟩
      · exact ⟨huv.ne, Or.inr ⟨_, hz_mem, by rw [← hx, ← hy]⟩⟩
    · have hmpr : ∀ {u v : V} (hne : u ≠ v) (z : X),
          z ∈ B → (c u v)⁻¹ • (e u - e v) = z → T'.Adj u v := fun {u v} hne z hzB hz ↦ by
        rw [hB'] at hzB; rcases hzB with ⟨ed', hed'⟩
        have hsym := edge_eq_of_smul_sub_eq b e heo heb
          (rep_ne_of_edgeSet rep' hrep' ed') hne
          (inv_ne_zero (hc _ _ (rep_ne_of_edgeSet rep' hrep' ed')))
          (inv_ne_zero (hc _ _ hne)) (hed'.trans hz.symm)
        rw [hrep' ed'] at hsym; rw [← T'.mem_edgeSet, ← hsym]; exact ed'.2
      rintro ⟨hne, ⟨z, hzB, hz⟩ | ⟨z, hzB, hz⟩⟩
      · exact hmpr hne z hzB hz
      · exact (hmpr hne.symm z hzB hz).symm

/-- Exact characterization of all bases of `X` drawn from `diffSet e c`: they are precisely
the single-orientation edge-difference families of rooted trees `T`. -/
theorem allBases_eq_treeBases (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X)
    (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) (c : V → V → ℝ)
    (hc : ∀ x y : V, x ≠ y → c x y ≠ 0) :
    {B : Set X | B ⊆ diffSet e c ∧ LinearIndependent ℝ (Subtype.val : B → X) ∧
      Submodule.span ℝ B = ⊤} =
    {B : Set X | ∃ (T : SimpleGraph V) (_ : T.IsTree) (rep : T.edgeSet → V × V),
      (∀ ed : T.edgeSet, s((rep ed).1, (rep ed).2) = ed.1) ∧
      B = Set.range (fun ed : T.edgeSet ↦
        (c (rep ed).1 (rep ed).2)⁻¹ • (e (rep ed).1 - e (rep ed).2))} := by
  ext B; constructor
  · rintro ⟨hsub, hli, hsp⟩
    obtain ⟨T, ⟨hT, rep, hrep, hB⟩, -⟩ :=
      existsUnique_tree_of_isBasis_subset_diffSet b e heo heb c hc hsub hli hsp
    exact ⟨T, hT, rep, hrep, hB⟩
  · rintro ⟨T, hT, rep, hrep, rfl⟩
    let bT := orientedTreeBasis b e heo heb c hc hT rep hrep
    have hrange : Set.range (fun ed : T.edgeSet ↦
        (c (rep ed).1 (rep ed).2)⁻¹ • (e (rep ed).1 - e (rep ed).2)) = Set.range bT := by
      ext z; simp [bT]
    refine ⟨?_, bT.linearIndependent.linearIndepOn_id' hrange.symm, hrange ▸ bT.span_eq⟩
    rintro _ ⟨ed, rfl⟩
    simpa [bT] using orientedTreeBasis_mem_diffSet b e heo heb c hc hT rep hrep ed
end BasisProps

/-- Counterexample showing that taking all unordered-edge orientations
`{ (e_x - e_y) / c | Adj x y }` on `Bool` yields `{1, -1} ⊆ ℝ`, which is not linearly independent.
-/
theorem not_linearIndependent_unorderedTreeDiffSet_real :
    (⊤ : SimpleGraph Bool).IsTree ∧
    {z : ℝ | ∃ x y : Bool, (⊤ : SimpleGraph Bool).Adj x y ∧
      ((1 : ℝ)⁻¹ • ((if x then (1 : ℝ) else 0) - (if y then 1 else 0))) = z} =
        ({1, -1} : Set ℝ) ∧
    ¬ LinearIndependent ℝ (Subtype.val :
      {z : ℝ | ∃ x y : Bool, (⊤ : SimpleGraph Bool).Adj x y ∧
        ((1 : ℝ)⁻¹ • ((if x then (1 : ℝ) else 0) - (if y then 1 else 0))) = z} → ℝ) := by
  let S : Set ℝ := {z : ℝ | ∃ x y : Bool, (⊤ : SimpleGraph Bool).Adj x y ∧
    ((1 : ℝ)⁻¹ • ((if x then (1 : ℝ) else 0) - (if y then 1 else 0))) = z}
  have htree : (⊤ : SimpleGraph Bool).IsTree :=
    ⟨⟨fun u v ↦ (eq_or_ne u v).elim (fun h ↦ h ▸ SimpleGraph.Reachable.refl u)
      (fun h ↦ SimpleGraph.Adj.reachable h)⟩, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  have hS : S = ({1, -1} : Set ℝ) := by
    ext z; simp only [S, Set.mem_ofPred_eq, SimpleGraph.top_adj, inv_one, one_smul,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hne, rfl⟩; cases x <;> cases y <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨true, false, by decide, by norm_num⟩
      · exact ⟨false, true, by decide, by norm_num⟩
  refine ⟨htree, hS, fun hli ↦ ?_⟩
  let u₁ : S := ⟨1, hS ▸ Set.mem_insert _ _⟩
  let u₂ : S := ⟨-1, hS ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  have hne : u₁ ≠ u₂ := fun h ↦ by have := congrArg Subtype.val h; norm_num [u₁, u₂] at this
  have _ : Finite S := by rw [hS]; infer_instance
  let _ : Fintype S := Fintype.ofFinite S
  let g : S → ℝ := fun u ↦ if u = u₁ ∨ u = u₂ then 1 else 0
  have hsum : ∑ u : S, g u • (u : ℝ) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩),
      Finset.sum_eq_zero (fun u hu ↦ by
        simp [g, (Finset.mem_erase.mp hu).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]),
      add_zero]
    simp [g, u₁, u₂]
  have h0 := Fintype.linearIndependent_iff.mp hli g hsum u₁; simp [g] at h0
end AllBases

/-! #### 3.3 Telescoping and Coefficient Formula -/

section Coefficients
variable {V : Type u} {X : Type v} [AddCommGroup X] [Module ℝ X]
omit [Module ℝ X] in
/-- Telescoping along root-to-vertex paths: `e y = ∑_{x ∈ anc_T(y) \ {o}} (e x - e (pred_T x))`.
-/
theorem eq_sum_ancestor_sub_treePred [Finite V] [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {o : V} (e : V → X) (heo : e o = 0) (y : V) :
    e y = ∑ x ∈ (hT.ancestorFinset o y).erase o, (e x - e (treePred hT o x)) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hgen : ∀ n : ℕ, ∀ y : V, treeRank T o y = n →
      e y = ∑ x ∈ (hT.ancestorFinset o y).erase o, (e x - e (treePred hT o x)) := by
    intro n; induction n with
    | zero =>
      intro y hy; rw [(treeRank_eq_zero_iff hT).mp hy, heo, hT.ancestorFinset_root,
        Finset.erase_singleton, Finset.sum_empty]
    | succ n ih =>
      intro y hy
      have hyo : y ≠ o := fun h ↦ by rw [h, treeRank_root] at hy; omega
      have herase : (hT.ancestorFinset o y).erase o =
          insert y ((hT.ancestorFinset o (treePred hT o y)).erase o) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, hT.mem_ancestorFinset_iff, ne_eq]
        rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hyo, ← treePred_def]; aesop
      have hy_not : y ∉ (hT.ancestorFinset o (treePred hT o y)).erase o := fun hmem ↦ by
        have hle := hT.vertexLength_le_of_isAncestor
          (hT.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hmem).2)
        have hstep := treeRank_treePred_add_one hT hyo
        rw [treeRank_def, treeRank_def, ← SimpleGraph.vertexLength_def,
          ← SimpleGraph.vertexLength_def] at hstep; omega
      rw [herase, Finset.sum_insert hy_not,
        ← ih (treePred hT o y) (by have hst := treeRank_treePred_add_one hT hyo; omega),
        sub_add_cancel]
  exact hgen (treeRank T o y) y rfl

/-- Telescoping double-sum identity rewriting `∑ x ≠ o, a x • e x` in terms of `subtreeCoeff`. -/
theorem finsum_smul_eq_finsum_subtreeCoeff [Finite V] {o : V} (e : V → X) (heo : e o = 0)
    {T : SimpleGraph V} (hT : T.IsTree) (c : V → ℝ) (hc : ∀ x ≠ o, c x ≠ 0) (a : V → ℝ) :
    ∑ᶠ x ∈ ({o}ᶜ : Set V), a x • e x =
      ∑ᶠ x ∈ ({o}ᶜ : Set V), (c x * subtreeCoeff hT o x a) •
        ((c x)⁻¹ • (e x - e (treePred hT o x))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  rw [compl_singleton_eq_coe_erase, finsum_mem_coe_finset, finsum_mem_coe_finset]
  have hLHS : ∑ y ∈ Finset.univ.erase o, a y • e y =
      ∑ y ∈ Finset.univ.erase o, ∑ x ∈ Finset.univ.erase o,
        (if hT.IsAncestor o x y then a y • (e x - e (treePred hT o x)) else 0) :=
    Finset.sum_congr rfl fun y _ ↦ by
      rw [eq_sum_ancestor_sub_treePred hT e heo y, Finset.smul_sum,
        ← Finset.sum_subset (fun x hx ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩)
          (fun x hx_univ hx ↦ by
            have hnot : ¬hT.IsAncestor o x y := fun hanc ↦ hx (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hx_univ).1, hT.mem_ancestorFinset_iff.mpr hanc⟩)
            simp [hnot])]
      exact Finset.sum_congr rfl fun x hx ↦ by
        simp [hT.mem_ancestorFinset_iff.mp (Finset.mem_erase.mp hx).2]
  rw [hLHS, Finset.sum_comm]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxo : x ≠ o := (Finset.mem_erase.mp hx).1
  have hcoeff : ∑ y ∈ Finset.univ.erase o, (if hT.IsAncestor o x y then a y else 0) =
      subtreeCoeff hT o x a := by
    rw [subtreeCoeff_def, ← Finset.sum_filter]
    have hset : subtreeVertices hT o x =
        ((Finset.univ.erase o).filter (fun y ↦ hT.IsAncestor o x y) : Set V) := by
      ext y; simp only [mem_subtreeVertices_iff, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, iff_and_self]
      intro hanc rfl
      exact root_notMem_subtreeVertices_of_ne hT hxo ((mem_subtreeVertices_iff hT).mpr hanc)
    rw [hset, finsum_mem_coe_finset]
  calc ∑ y ∈ Finset.univ.erase o,
        (if hT.IsAncestor o x y then a y • (e x - e (treePred hT o x)) else 0)
      = (∑ y ∈ Finset.univ.erase o, if hT.IsAncestor o x y then a y else 0) •
          (e x - e (treePred hT o x)) := by
        rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    _ = (c x * subtreeCoeff hT o x a) • ((c x)⁻¹ • (e x - e (treePred hT o x))) := by
        rw [hcoeff, smul_smul, mul_assoc, mul_comm (subtreeCoeff hT o x a), ← mul_assoc,
          mul_inv_cancel₀ (hc x hxo), one_mul]

/-- Coefficient extraction formula on an arbitrary finite pointed index type `(V, o)`. -/
theorem treeBasis_coefficients [Finite V] {o : V} (b : Module.Basis {x : V // x ≠ o} ℝ X)
    (e : V → X) (heo : e o = 0) (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u)
    {T : SimpleGraph V} (hT : T.IsTree) (c : V → ℝ) (hc : ∀ x ≠ o, c x ≠ 0) {a β : V → ℝ}
    (heq : ∑ᶠ x ∈ ({o}ᶜ : Set V), a x • e x =
      ∑ᶠ x ∈ ({o}ᶜ : Set V), β x • ((c x)⁻¹ • (e x - e (treePred hT o x)))) :
    ∀ x ≠ o, β x = c x * subtreeCoeff hT o x a := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidableEq V := Classical.decEq V
  let _ : Fintype {x : V // x ≠ o} := Fintype.ofFinite _
  rw [finsum_smul_eq_finsum_subtreeCoeff e heo hT c hc a, compl_singleton_eq_coe_erase,
    finsum_mem_coe_finset, finsum_mem_coe_finset] at heq
  let c' : V → V → ℝ := fun x _ ↦ if x = o then 1 else c x
  have hc' : ∀ x y : V, x ≠ y → c' x y ≠ 0 := fun x _ _ ↦ by
    dsimp only [c']; split_ifs with h
    · exact one_ne_zero
    · exact hc x h
  let bT := treeBasis b e heo heb c' hc' hT
  have hconv : ∀ f : V → ℝ,
      ∑ x ∈ Finset.univ.erase o, f x • ((c x)⁻¹ • (e x - e (treePred hT o x))) =
      ∑ u : {x : V // x ≠ o}, f u.1 • bT u := fun f ↦
    Finset.sum_bij (fun x hx ↦ (⟨x, (Finset.mem_erase.mp hx).1⟩ : {x : V // x ≠ o}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun x hx ↦ by
        rw [treeBasis_apply, treeBasisFamily_def]; simp [c', (Finset.mem_erase.mp hx).1])
  rw [hconv _, hconv _] at heq
  have hzero : ∑ u : {x : V // x ≠ o}, (β u.1 - c u.1 * subtreeCoeff hT o u.1 a) • bT u = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← heq, sub_self]
  exact fun x hx ↦ sub_eq_zero.mp (Fintype.linearIndependent_iff.mp bT.linearIndependent _ hzero
    ⟨x, hx⟩)

/-- `Finset.sum` version of `treeBasis_coefficients` over `Finset.univ.erase o`. -/
theorem treeBasis_coefficients_sum [Fintype V] [DecidableEq V] {o : V}
    (b : Module.Basis {x : V // x ≠ o} ℝ X) (e : V → X) (heo : e o = 0)
    (heb : ∀ u : {x : V // x ≠ o}, e u.1 = b u) {T : SimpleGraph V} (hT : T.IsTree)
    (c : V → ℝ) (hc : ∀ x ≠ o, c x ≠ 0) {a β : V → ℝ}
    (heq : ∑ x ∈ Finset.univ.erase o, a x • e x =
      ∑ x ∈ Finset.univ.erase o, β x • ((c x)⁻¹ • (e x - e (treePred hT o x)))) :
    ∀ x ≠ o, β x = c x * subtreeCoeff hT o x a := by
  refine treeBasis_coefficients b e heo heb hT c hc ?_
  rwa [compl_singleton_eq_coe_erase, finsum_mem_coe_finset, finsum_mem_coe_finset]

/-- `Fin n` coefficient extraction formula on `Option (Fin n)` with root `none`. -/
theorem treeBasis_coefficients_fin {n : ℕ} (b : Module.Basis (Fin n) ℝ X)
    (T : SimpleGraph (Option (Fin n))) (hT : T.IsTree) (c : Fin n → ℝ) (hc : ∀ i : Fin n, c i ≠ 0)
    {a β : Fin n → ℝ} (heq : ∑ i : Fin n, a i • b i = ∑ i : Fin n,
      β i • ((c i)⁻¹ • (b i - Option.elim (treePred hT none (some i)) 0 b))) :
    ∀ i : Fin n, β i =
      c i * ∑ᶠ j ∈ {j : Fin n | some j ∈ subtreeVertices hT none (some i)}, a j := by
  classical
  let eqv : {x : Option (Fin n) // x ≠ none} ≃ Fin n :=
    { toFun := fun | ⟨some i, _⟩ => i | ⟨none, h⟩ => (h rfl).elim
      invFun := fun i ↦ ⟨some i, Option.some_ne_none i⟩
      left_inv := fun | ⟨some _, _⟩ => rfl | ⟨none, h⟩ => (h rfl).elim
      right_inv := fun _ ↦ rfl }
  let e : Option (Fin n) → X := fun x ↦ Option.elim x 0 b
  let c' : Option (Fin n) → ℝ := fun x ↦ Option.elim x 1 c
  let a' : Option (Fin n) → ℝ := fun x ↦ Option.elim x 0 a
  let β' : Option (Fin n) → ℝ := fun x ↦ Option.elim x 0 β
  have heb' : ∀ u : {x : Option (Fin n) // x ≠ none}, e u.1 = b.reindex eqv.symm u := by
    rintro ⟨_ | i, hi⟩
    · exact absurd rfl hi
    · simp [e, eqv]
  have hc' : ∀ x ≠ none, c' x ≠ 0 := by
    rintro (_ | i) hx
    · exact absurd rfl hx
    · exact hc i
  have hsum_eqv : ∀ f : Option (Fin n) → X,
      ∑ x ∈ Finset.univ.erase none, f x = ∑ i : Fin n, f (some i) := fun f ↦
    Finset.sum_bij (fun x hx ↦ match x with
      | some i => i | none => absurd rfl (Finset.mem_erase.mp hx).1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        rcases x₁ with _ | i₁
        · exact absurd rfl (Finset.mem_erase.mp hx₁).1
        · rcases x₂ with _ | i₂
          · exact absurd rfl (Finset.mem_erase.mp hx₂).1
          · simpa using h)
      (fun i _ ↦ ⟨some i, Finset.mem_erase.mpr ⟨Option.some_ne_none i, Finset.mem_univ _⟩, rfl⟩)
      (fun x hx ↦ by
        rcases x with _ | i
        · exact absurd rfl (Finset.mem_erase.mp hx).1
        · rfl)
  have hcoeff := treeBasis_coefficients_sum (b.reindex eqv.symm) e rfl heb' hT c' hc'
    (a := a') (β := β') (by rw [hsum_eqv, hsum_eqv]; simpa [e, c', a', β'] using heq)
  intro i
  have hsub : subtreeCoeff hT none (some i) a' =
      ∑ᶠ j ∈ {j : Fin n | some j ∈ subtreeVertices hT none (some i)}, a j := by
    rw [subtreeCoeff_def]
    let S : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ some j ∈ subtreeVertices hT none (some i))
    have hS1 : {j : Fin n | some j ∈ subtreeVertices hT none (some i)} = (S : Set (Fin n)) := by
      ext j; simp [S]
    have hS2 : subtreeVertices hT none (some i) =
        ((S.map ⟨some, Option.some_injective _⟩ : Finset (Option (Fin n))) :
          Set (Option (Fin n))) := by
      ext (_ | j)
      · simp [root_notMem_subtreeVertices_of_ne hT (Option.some_ne_none i)]
      · simp [S]
    rw [hS1, hS2, finsum_mem_coe_finset, finsum_mem_coe_finset, Finset.sum_map]; rfl
  simpa [c', β', hsub] using hcoeff (some i) (Option.some_ne_none i)
end Coefficients

/-! #### 3.4 Rooted-Tree Algorithm for the Free `p`-Norm -/

section MainTheorem
variable {p : ℝ} {M : Type u} [Finite M] {d : M → M → ℝ} {o : M}
/-- Upper bound: for every rooted tree `T`,
`‖deltaSum p d o a‖ ^ p ≤ treeFunctionalRpow p d o hT a`. -/
theorem norm_rpow_le_treeFunctionalRpow (hd : Metric.IsPMetric p d) {T : SimpleGraph M}
    (hT : T.IsTree) (a : M → ℝ) :
    ‖deltaSum p d o a‖ ^ p ≤ treeFunctionalRpow p d o hT a := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let c : M → ℝ := fun x ↦ d x (treePred hT o x)
  have hc : ∀ x ≠ o, c x ≠ 0 := fun x hx ↦ (hd.pos_of_ne (treePred_ne_self hT hx).symm).ne'
  have hdelta : deltaSum p d o a =
      ∑ x ∈ Finset.univ.erase o, (subtreeCoeff hT o x a * d (treePred hT o x) x) •
        (NormedSpace.LipschitzFreeP.atom x (treePred hT o x) :
          NormedSpace.LipschitzFreeP p d o) := by
    rw [deltaSum_eq_sum_erase, ← finsum_mem_coe_finset, ← compl_singleton_eq_coe_erase,
      finsum_smul_eq_finsum_subtreeCoeff NormedSpace.LipschitzFreeP.delta
        NormedSpace.LipschitzFreeP.delta_root hT c hc a,
      compl_singleton_eq_coe_erase, finsum_mem_coe_finset]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [← NormedSpace.LipschitzFreeP.atom_of_ne
      (treePred_ne_self hT (Finset.mem_erase.mp hx).1).symm]; simp [c, hd.symm, mul_comm]
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  rw [hdelta, treeFunctionalRpow_eq_sum_erase]
  exact Convex.norm_rpow_le_sum_of_subset_closedUnitBall hpb.isPSubadditiveNorm hpb.norm_smul
    (Finset.univ.erase o) (fun x hx ↦ by
      rw [NormedSpace.LipschitzFreeP.norm_atom hd
        (treePred_ne_self hT (Finset.mem_erase.mp hx).1).symm]) _

/-- Upper bound: for every rooted tree `T`, `‖deltaSum p d o a‖ ≤ treeFunctional p d o hT a`. -/
theorem norm_le_treeFunctional (hd : Metric.IsPMetric p d) {T : SimpleGraph M} (hT : T.IsTree)
    (a : M → ℝ) : ‖deltaSum p d o a‖ ≤ treeFunctional p d o hT a := by
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hpb.norm_nonneg _) p)
    (norm_rpow_le_treeFunctionalRpow hd hT a) (one_div_pos.mpr hd.pos).le
  rwa [← Real.rpow_mul (hpb.norm_nonneg _), mul_one_div_cancel hd.pos.ne', Real.rpow_one,
    ← treeFunctional_def] at hpow

/-- Attainment: on any finite nontrivial `p`-metric space, there exists a rooted tree `T`
attaining `‖deltaSum p d o a‖ ^ p = treeFunctionalRpow p d o T.2 a`. -/
theorem exists_rootedTree_norm_rpow_eq [Nontrivial M] (hd : Metric.IsPMetric p d) (a : M → ℝ) :
    ∃ T : RootedTree M o, ‖deltaSum p d o a‖ ^ p = treeFunctionalRpow p d o T.2 a := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let _ : Fintype {x : M // x ≠ o} := Fintype.ofFinite _
  obtain ⟨b₀, α, hb₀_mol, hμ_eq, hrpow⟩ :=
    NormedSpace.LipschitzFreeP.exists_basis_moleculeSet_norm_rpow_eq_sum hd (deltaSum p d o a)
  let B : Set (NormedSpace.LipschitzFreeP p d o) := Set.range b₀
  let e₀ : Fin (Module.finrank ℝ (NormedSpace.LipschitzFreeP p d o)) ≃ B := Equiv.ofBijective
    (fun i ↦ ⟨b₀ i, Set.mem_range_self i⟩) ⟨fun _ _ h ↦ b₀.injective (Subtype.ext_iff.mp h),
      fun u ↦ let ⟨i, hi⟩ := u.2; ⟨i, Subtype.ext hi⟩⟩
  have hBsub : B ⊆ diffSet (NormedSpace.LipschitzFreeP.delta :
      M → NormedSpace.LipschitzFreeP p d o) d := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, y, hxy, hxy_eq⟩ := NormedSpace.LipschitzFreeP.mem_moleculeSet_iff.mp (hb₀_mol i)
    exact ⟨x, y, hxy, by rw [← NormedSpace.LipschitzFreeP.atom_of_ne hxy, hxy_eq]⟩
  have hc_ne : ∀ x y : M, x ≠ y → d x y ≠ 0 := fun _ _ hxy ↦ (hd.pos_of_ne hxy).ne'
  have hBli : LinearIndependent ℝ (Subtype.val : B → NormedSpace.LipschitzFreeP p d o) :=
    b₀.linearIndependent.linearIndepOn_id' rfl
  have hBsp : Submodule.span ℝ B = ⊤ := b₀.span_eq
  obtain ⟨T, ⟨hT, rep, hrep, hB_range⟩, -⟩ := existsUnique_tree_of_isBasis_subset_diffSet
    (NormedSpace.LipschitzFreeP.basisOfNe hd) NormedSpace.LipschitzFreeP.delta
    NormedSpace.LipschitzFreeP.delta_root
    (fun u ↦ (NormedSpace.LipschitzFreeP.basisOfNe_apply hd u).symm) d hc_ne hBsub hBli hBsp
  let bT := orientedTreeBasis (o := o) (NormedSpace.LipschitzFreeP.basisOfNe hd)
    NormedSpace.LipschitzFreeP.delta NormedSpace.LipschitzFreeP.delta_root
    (fun u ↦ (NormedSpace.LipschitzFreeP.basisOfNe_apply hd u).symm) d hc_ne hT rep hrep
  have hrange_bT : Set.range bT = B := by rw [hB_range]; ext z; simp [bT]
  let eT : T.edgeSet ≃ B := Equiv.ofBijective
    (fun ed ↦ ⟨bT ed, hrange_bT ▸ Set.mem_range_self ed⟩)
    ⟨fun _ _ h ↦ bT.injective (Subtype.ext_iff.mp h), fun u ↦ by
      obtain ⟨ed, hed⟩ := Set.ext_iff.mp hrange_bT.symm u.1 |>.mp u.2
      exact ⟨ed, Subtype.ext hed⟩⟩
  let σ : {x : M // x ≠ o} ≃ Fin (Module.finrank ℝ (NormedSpace.LipschitzFreeP p d o)) :=
    (predEdgeEquivNonRoot hT o).trans (eT.trans e₀.symm)
  let β : M → ℝ := fun x ↦ if hx : x = o then 0
    else if (rep (predEdgeEquivNonRoot hT o ⟨x, hx⟩)).1 = x then α (σ ⟨x, hx⟩) else -α (σ ⟨x, hx⟩)
  have hσ_eq : ∀ u : {x : M // x ≠ o},
      α (σ u) • b₀ (σ u) = β u.1 • ((d u.1 (treePred hT o u.1))⁻¹ •
        (NormedSpace.LipschitzFreeP.delta u.1 -
          NormedSpace.LipschitzFreeP.delta (treePred hT o u.1) :
          NormedSpace.LipschitzFreeP p d o)) ∧ |β u.1| = |α (σ u)| := by
    intro u; let ed := predEdgeEquivNonRoot hT o u
    have hb_ed : b₀ (σ u) = bT ed := congrArg Subtype.val (e₀.apply_symm_apply (eT ed))
    rw [hb_ed, orientedTreeBasis_apply]
    have hsym : s((rep ed).1, (rep ed).2) = s(treePred hT o u.1, u.1) := by
      rw [hrep ed, ← predEdge_def, ← predEdgeEquivNonRoot_apply hT o u]
    have hβu : β u.1 = if (rep ed).1 = u.1 then α (σ u) else -α (σ u) := by
      dsimp only [β, ed]; split_ifs with h0 <;> first | exact absurd h0 u.2 | rfl
    rw [hβu]; split_ifs with hcond
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact absurd (h1.symm.trans hcond) (treePred_ne_self hT u.2)
      · rw [h1, h2]; exact ⟨rfl, rfl⟩
    · rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact ⟨by rw [h1, h2, hd.symm, neg_smul, ← smul_neg, ← smul_neg, neg_sub], abs_neg _⟩
      · exact absurd h1 hcond
  have hsum_eq : deltaSum p d o a = ∑ x ∈ Finset.univ.erase o, β x •
      ((d x (treePred hT o x))⁻¹ • (NormedSpace.LipschitzFreeP.delta x -
        NormedSpace.LipschitzFreeP.delta (treePred hT o x) :
        NormedSpace.LipschitzFreeP p d o)) := by
    rw [hμ_eq, ← Equiv.sum_comp σ]
    exact Finset.sum_bij (fun u _ ↦ u.1) (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ (hσ_eq u).1)
  rw [deltaSum_eq_sum_erase] at hsum_eq
  have hcoeff := treeBasis_coefficients_sum (NormedSpace.LipschitzFreeP.basisOfNe hd)
    NormedSpace.LipschitzFreeP.delta NormedSpace.LipschitzFreeP.delta_root
    (fun u ↦ (NormedSpace.LipschitzFreeP.basisOfNe_apply hd u).symm) hT
    (fun x ↦ d x (treePred hT o x))
    (fun x hx ↦ (hd.pos_of_ne (treePred_ne_self hT hx).symm).ne') hsum_eq
  refine ⟨⟨T, hT⟩, ?_⟩
  rw [hrpow, ← Equiv.sum_comp σ, treeFunctionalRpow_eq_sum_subtype]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← (hσ_eq u).2, hcoeff u.1 u.2, mul_comm, hd.symm]

/-- Attainment for `treeFunctional`: there exists a rooted tree `T` attaining
`treeFunctional p d o T.2 a = ‖deltaSum p d o a‖`. -/
theorem exists_rootedTree_treeFunctional_eq_norm [Nontrivial M] (hd : Metric.IsPMetric p d)
    (a : M → ℝ) :
    ∃ T : RootedTree M o, treeFunctional p d o T.2 a = ‖deltaSum p d o a‖ := by
  obtain ⟨T, hT⟩ := exists_rootedTree_norm_rpow_eq hd a
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  exact ⟨T, by rw [treeFunctional_def, ← hT, ← Real.rpow_mul (hpb.norm_nonneg _),
    mul_one_div_cancel hd.pos.ne', Real.rpow_one]⟩

/-- `IsLeast` characterization of `‖deltaSum p d o a‖ ^ p` over `RootedTree M o`. -/
theorem isLeast_treeFunctionalRpow [Nontrivial M] (hd : Metric.IsPMetric p d) (a : M → ℝ) :
    IsLeast {r : ℝ | ∃ T : RootedTree M o, r = treeFunctionalRpow p d o T.2 a}
      (‖deltaSum p d o a‖ ^ p) :=
  ⟨let ⟨T, hT⟩ := exists_rootedTree_norm_rpow_eq hd a; ⟨T, hT⟩,
    fun _ ⟨T, hT⟩ ↦ hT ▸ norm_rpow_le_treeFunctionalRpow hd T.2 a⟩

/-- `IsLeast` characterization of `‖deltaSum p d o a‖` over `RootedTree M o`. -/
theorem isLeast_treeFunctional [Nontrivial M] (hd : Metric.IsPMetric p d) (a : M → ℝ) :
    IsLeast {r : ℝ | ∃ T : RootedTree M o, r = treeFunctional p d o T.2 a}
      ‖deltaSum p d o a‖ :=
  ⟨let ⟨T, hT⟩ := exists_rootedTree_treeFunctional_eq_norm hd a; ⟨T, hT.symm⟩,
    fun _ ⟨T, hT⟩ ↦ hT ▸ norm_le_treeFunctional hd T.2 a⟩

/-- Minimum formula for `‖deltaSum p d o a‖ ^ p` over `RootedTree M o`. -/
theorem norm_rpow_eq_sInf_treeFunctionalRpow [Nontrivial M] (hd : Metric.IsPMetric p d)
    (a : M → ℝ) :
    ‖deltaSum p d o a‖ ^ p =
      sInf {r : ℝ | ∃ T : RootedTree M o, r = treeFunctionalRpow p d o T.2 a} :=
  (isLeast_treeFunctionalRpow hd a).csInf_eq.symm

/-- Minimum formula for `‖deltaSum p d o a‖` over `RootedTree M o`. -/
theorem norm_eq_sInf_treeFunctional [Nontrivial M] (hd : Metric.IsPMetric p d) (a : M → ℝ) :
    ‖deltaSum p d o a‖ =
      sInf {r : ℝ | ∃ T : RootedTree M o, r = treeFunctional p d o T.2 a} :=
  (isLeast_treeFunctional hd a).csInf_eq.symm
end MainTheorem
end AlgorithmProof
end Papers.arxiv_2311_02920
