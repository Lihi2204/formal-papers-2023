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

public import Papers.arxiv_2311_02920.TreeAlgorithm
public import Mathlib.Data.List.TFAE
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Applications of the Rooted-Tree Algorithm (Subsection 2.2)

Formalization of Subsection 2.2 (`cor:twoPointsFormula`, `thm:positiveCoef`, `rem:amenability`)
of Marek Cúth and Tomáš Raunig, "Canonical embedding of Lipschitz-free $p$-spaces",
`arXiv:2311.02920v1` (`pNorm_arxiv.tex`), working over standard
Lean axioms.

## Main declarations

* `twoPointsFormula_of_eq`, `twoPointsFormula_of_eq_mul`, `twoPointsFormula_of_eq_root_left`,
  `twoPointsFormula_of_univ_eq`, `twoPointsFormula_finset`, `twoPointsFormula_finset_mul`,
  `norm_two_delta_rpow_le_min`: exact closed-form three-tree minimum formula for
  `‖a • delta x + b • delta y‖ ^ p` on three-point `p`-metric spaces and subspaces.
* `HasQuasiSum`, `existsUnique_hasQuasiSum_of_summable`, `existsUnique_limit_of_summable`,
  `positiveCoef_finset`: unconditional quasi-norm series convergence in `LipschitzFreeP p d o`
  and finite-sum characterization under root-minimality.
* `PositiveCoefSeriesProp`, `TwoPositiveCoefProp`, `DistRootMinimalProp`,
  `dist_eq_sInf_compl_iff`, `tendsto_one_add_rpow_sub_rpow_atTop`, `positiveCoef_a_iff_b`,
  `positiveCoef_b_iff_c`, `positiveCoef_c_iff_a`, `positiveCoef_tfae`: equivalence between
  positive-coefficient `ℓ^p`-isometry, two-point positive-coefficient additivity, and root
  distance minimality `d(x, o) = inf {d(x, y) | y ≠ x}` for `0 < p < 1`.
* `discreteDist`, `isPMetric_discreteDist`, `discreteDist_minimal`,
  `discreteMetric_positiveCoef_norm`, `discreteMetric_deltaSum_eq`,
  `discreteMetric_positiveCoef_fin`, `discreteMetric_fin_positiveCoef_properties`: discrete `0/1`
  metric specialization.

## Source correspondence

* `cor:twoPointsFormula` (L278–284): `threePointBranchTree`, `rootedTree_threePoint_cases`,
  `twoPointsFormula_of_eq`, `twoPointsFormula_of_eq_mul`, `twoPointsFormula_of_eq_root_left`,
  `twoPointsFormula_of_univ_eq`, `twoPointsFormula_finset`, `twoPointsFormula_finset_mul`.
* `thm:positiveCoef` (L290–320): `nontrivial_ne_iff_three_le_ncard`,
  `nontrivial_ne_iff_infinite_or_three_le_card`, `HasQuasiSum`,
  `existsUnique_hasQuasiSum_of_summable`, `existsUnique_limit_of_summable`,
  `positiveCoef_finset`, `dist_eq_sInf_compl_iff`, `tendsto_one_add_rpow_sub_rpow_atTop`,
  `PositiveCoefSeriesProp`, `TwoPositiveCoefProp`, `DistRootMinimalProp`,
  `positiveCoef_c_imp_a`, `positiveCoef_a_imp_b`, `positiveCoef_b_imp_c`, `positiveCoef_tfae`.
* `rem:amenability` (`[AACD, Prop 4.15]`, L322–324): `discreteDist`, `isPMetric_discreteDist`,
  `discreteDist_minimal`, `discreteMetric_positiveCoef_norm`, `discreteMetric_deltaSum_eq`,
  `nontrivial_ne_fin_succ`, `three_le_card_fin_succ`, `discreteMetric_positiveCoef_fin`,
  `discreteMetric_twoPositiveCoef_fin`, `discreteMetric_fin_positiveCoef_properties` (where
  the source writes `∑_{i=1}^n a_i δ(x_i)` for `d` summands).
-/

public section

universe u

namespace Papers.arxiv_2311_02920

open PaperLib
open Filter Finset Function Set
open scoped Topology

/-! ### 1. Three-Point Norm Formula (`cor:twoPointsFormula`) -/

section TwoPointsFormula

private lemma finite_of_three_eq {M : Type u} (o x y : M)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) : Finite M := by
  let f : Fin 3 → M := fun i ↦ match i with | 0 => o | 1 => x | 2 => y
  refine Finite.of_surjective f fun w ↦ ?_
  rcases hM w with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The rooted tree on `{o, x, y}` whose edges are `{o, x}` and `{x, y}` (`x` is the parent of
`y` and `o` is the parent of `x`). -/
noncomputable def threePointBranchTree {M : Type u} (o x y : M) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) : RootedTree M o := by
  classical
  let p : M → M := fun w ↦ if w = y then x else o
  refine ⟨SimpleGraph.graphOfParentMap p,
    SimpleGraph.isTree_graphOfParentMap (ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy)
      fun w ↦ ?_⟩
  rcases hM w with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, by dsimp [p]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy⟩
  · exact ⟨2, by simp [p, ite_eq_right_iff.mpr fun h ↦ absurd h hxy]⟩

theorem threePointBranchTree_def {M : Type u} (o x y : M) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) :
    (threePointBranchTree o x y hy hxy hM).1 =
      SimpleGraph.graphOfParentMap (fun w ↦ by classical exact if w = y then x else o) := by
  classical
  dsimp only [threePointBranchTree]

theorem threePointBranchTree_adj {M : Type u} (o x y : M) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (u v : M) :
    (threePointBranchTree o x y hy hxy hM).1.Adj u v ↔
      u ≠ v ∧ ((u = y ∧ v = x ∨ u ≠ y ∧ v = o) ∨ (v = y ∧ u = x ∨ v ≠ y ∧ u = o)) := by
  classical
  rw [threePointBranchTree_def, SimpleGraph.graphOfParentMap_adj]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
  · split_ifs with h <;> simp [h, eq_comm]

private lemma threePointBranchTree_treePred_fst {M : Type u} (o x y : M) (hx : x ≠ o)
    (hy : y ≠ o) (hxy : x ≠ y) (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) :
    treePred (threePointBranchTree o x y hy hxy hM).2 o x = o := by
  let T := threePointBranchTree o x y hy hxy hM
  rw [treePred_eq_iff T.2 hx, T.2.isChild_def]
  refine ⟨(threePointBranchTree_adj o x y hy hxy hM o x).mpr
    ⟨hx.symm, Or.inr (Or.inr ⟨hxy, rfl⟩)⟩, T.2.isAncestor_root o x⟩

private lemma threePointBranchTree_treePred_snd {M : Type u} (o x y : M) (hx : x ≠ o)
    (hy : y ≠ o) (hxy : x ≠ y) (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) :
    treePred (threePointBranchTree o x y hy hxy hM).2 o y = x := by
  let T := threePointBranchTree o x y hy hxy hM
  have hadj : T.1.Adj x y :=
    (threePointBranchTree_adj o x y hy hxy hM x y).mpr ⟨hxy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  rw [treePred_eq_iff T.2 hy]
  rcases T.2.adj_iff_isChild_or_isChild (o := o) |>.mp hadj with hxy_c | hyx_c
  · exact hxy_c
  · exfalso
    have hanc : T.2.IsAncestor o y x := hyx_c.isAncestor
    rw [T.2.isAncestor_iff_eq_or_isAncestor_treeParent hx, ← treePred_def,
      threePointBranchTree_treePred_fst o x y hx hy hxy hM, T.2.isAncestor_root_iff] at hanc
    exact hanc.elim hxy.symm hy

/-- Every rooted tree on a three-element pointed set `{o, x, y}` is either the star at `o`,
the branch `o - x - y`, or the branch `o - y - x`. -/
theorem rootedTree_threePoint_cases {M : Type u} {o x y : M} (hx : x ≠ o) (hy : y ≠ o)
    (hxy : x ≠ y) (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (T : RootedTree M o) :
    T = starRootedTree M o ∨
      T = threePointBranchTree o x y hy hxy hM ∨
      T = threePointBranchTree o y x hx hxy.symm (fun w ↦ by
        rcases hM w with rfl | rfl | rfl <;> tauto) := by
  have hpx_cases : treePred T.2 o x = o ∨ treePred T.2 o x = y := by
    rcases hM (treePred T.2 o x) with h | h | h
    · exact Or.inl h
    · exact absurd h (treePred_ne_self T.2 hx)
    · exact Or.inr h
  have hpy_cases : treePred T.2 o y = o ∨ treePred T.2 o y = x := by
    rcases hM (treePred T.2 o y) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (treePred_ne_self T.2 hy)
  have hnot_both : ¬(treePred T.2 o x = y ∧ treePred T.2 o y = x) := by
    rintro ⟨h1, h2⟩
    have rx := treeRank_treePred_add_one T.2 hx
    have ry := treeRank_treePred_add_one T.2 hy
    rw [h1] at rx; rw [h2] at ry; omega
  have hpred_eq : ∀ {T' : RootedTree M o},
      treePred T.2 o x = treePred T'.2 o x → treePred T.2 o y = treePred T'.2 o y → T = T' := by
    intro T' hpx hpy
    apply Subtype.ext; apply SimpleGraph.ext; ext u v
    rw [adj_iff_treePred T.2 o, adj_iff_treePred T'.2 o]
    have hall : ∀ w : M, treePred T.2 o w = treePred T'.2 o w := fun w ↦ by
      rcases hM w with rfl | rfl | rfl
      · rw [treePred_root, treePred_root]
      · exact hpx
      · exact hpy
    rw [hall u, hall v]
  rcases hpx_cases with hpx | hpx <;> rcases hpy_cases with hpy | hpy
  · refine Or.inl (hpred_eq ?_ ?_)
    · rw [hpx, treePred_def, starRootedTree_treeParent]
    · rw [hpy, treePred_def, starRootedTree_treeParent]
  · refine Or.inr (Or.inl (hpred_eq ?_ ?_))
    · rw [hpx, threePointBranchTree_treePred_fst o x y hx hy hxy hM]
    · rw [hpy, threePointBranchTree_treePred_snd o x y hx hy hxy hM]
  · refine Or.inr (Or.inr (hpred_eq ?_ ?_))
    · rw [hpx, threePointBranchTree_treePred_snd o y x hy hx hxy.symm]
    · rw [hpy, threePointBranchTree_treePred_fst o y x hy hx hxy.symm]
  · exact absurd ⟨hpx, hpy⟩ hnot_both

private lemma treeFunctionalRpow_star_threePoint {p : ℝ} {M : Type u} (d : M → M → ℝ)
    {o x y : M} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (hd_symm : ∀ u v, d u v = d v u) (coeff : M → ℝ) :
    treeFunctionalRpow p d o (starRootedTree M o).2 coeff =
      |coeff x * d x o| ^ p + |coeff y * d y o| ^ p := by
  classical
  have : Finite M := finite_of_three_eq o x y hM
  let _ : Fintype M := Fintype.ofFinite M
  let T := starRootedTree M o
  have herase : Finset.univ.erase o = {x, y} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hwo; rcases hM w with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl) <;> assumption
  have hsub_x : subtreeVertices T.2 o x = {x} := by
    ext w; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      rcases hM w with hwo | hwx | hwy
      · exact absurd (hwo ▸ T.2.isAncestor_root_iff.mp (hwo ▸ hw)) hx
      · exact hwx
      · exfalso
        rw [hwy, T.2.isAncestor_iff_eq_or_isAncestor_treeParent hy, ← treePred_def,
          treePred_def, starRootedTree_treeParent, T.2.isAncestor_root_iff] at hw
        exact hw.elim hxy hx
    · intro hwx; rw [hwx]; exact T.2.isAncestor_refl o x
  have hsub_y : subtreeVertices T.2 o y = {y} := by
    ext w; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      rcases hM w with hwo | hwx | hwy
      · exact absurd (hwo ▸ T.2.isAncestor_root_iff.mp (hwo ▸ hw)) hy
      · exfalso
        rw [hwx, T.2.isAncestor_iff_eq_or_isAncestor_treeParent hx, ← treePred_def,
          treePred_def, starRootedTree_treeParent, T.2.isAncestor_root_iff] at hw
        exact hw.elim hxy.symm hy
      · exact hwy
    · intro hwy; rw [hwy]; exact T.2.isAncestor_refl o y
  change treeFunctionalRpow p d o T.2 coeff = _
  rw [treeFunctionalRpow_eq_sum_erase, herase, Finset.sum_pair hxy]
  simp only [treePred_def, starRootedTree_treeParent, subtreeCoeff_def]
  rw [hsub_x, hsub_y, finsum_mem_singleton, finsum_mem_singleton, hd_symm o x, hd_symm o y]

private lemma treeFunctionalRpow_branch_threePoint {p : ℝ} {M : Type u} (d : M → M → ℝ)
    {o x y : M} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (hd_symm : ∀ u v, d u v = d v u) (coeff : M → ℝ) :
    treeFunctionalRpow p d o (threePointBranchTree o x y hy hxy hM).2 coeff =
      |(coeff x + coeff y) * d x o| ^ p + |coeff y * d x y| ^ p := by
  classical
  have : Finite M := finite_of_three_eq o x y hM
  let _ : Fintype M := Fintype.ofFinite M
  let T := threePointBranchTree o x y hy hxy hM
  have herase : Finset.univ.erase o = {x, y} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hwo; rcases hM w with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl) <;> assumption
  have hpx := threePointBranchTree_treePred_fst o x y hx hy hxy hM
  have hpy := threePointBranchTree_treePred_snd o x y hx hy hxy hM
  have hsub_x : subtreeVertices T.2 o x = ({x, y} : Finset M) := by
    ext w; simp only [mem_subtreeVertices_iff, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      rcases hM w with hwo | hwx | hwy
      · exact absurd (hwo ▸ T.2.isAncestor_root_iff.mp (hwo ▸ hw)) hx
      · exact Or.inl hwx
      · exact Or.inr hwy
    · rintro (hwx | hwy)
      · rw [hwx]; exact T.2.isAncestor_refl o x
      · rw [hwy, ← hpy, treePred_def]; exact T.2.treeParent_isAncestor hy
  have hsub_y : subtreeVertices T.2 o y = {y} := by
    ext w; simp only [mem_subtreeVertices_iff, Set.mem_singleton_iff]
    constructor
    · intro hw
      rcases hM w with hwo | hwx | hwy
      · exact absurd (hwo ▸ T.2.isAncestor_root_iff.mp (hwo ▸ hw)) hy
      · exfalso
        rw [hwx, T.2.isAncestor_iff_eq_or_isAncestor_treeParent hx, ← treePred_def, hpx,
          T.2.isAncestor_root_iff] at hw
        exact hw.elim hxy.symm hy
      · exact hwy
    · intro hwy; rw [hwy]; exact T.2.isAncestor_refl o y
  change treeFunctionalRpow p d o T.2 coeff = _
  rw [treeFunctionalRpow_eq_sum_erase, herase, Finset.sum_pair hxy]
  rw [hpx, hpy, subtreeCoeff_def, hsub_x, finsum_mem_coe_finset, Finset.sum_pair hxy,
    subtreeCoeff_def, hsub_y, finsum_mem_singleton, hd_symm o x]

private lemma rpow_abs_add_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u v : ℝ) :
    |u + v| ^ p ≤ |u| ^ p + |v| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) hp0).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg u) (abs_nonneg v) hp0 hp1)

/-- General upper bound in any `p`-metric space: `‖a • δ(x) + b • δ(y)‖ ^ p` never exceeds the
minimum of the three two-point tree combinations. -/
theorem norm_two_delta_rpow_le_min {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p ≤
      min (|a * d x o| ^ p + |b * d y o| ^ p)
        (min (|(a + b) * d x o| ^ p + |b * d x y| ^ p)
          (|(a + b) * d y o| ^ p + |a * d x y| ^ p)) := by
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  refine le_min ?_ (le_min ?_ ?_)
  · calc ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
          b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p
        ≤ ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ ^ p +
            ‖b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p :=
          hpb.norm_add_rpow_le _ _
      _ = |a * d x o| ^ p + |b * d y o| ^ p := by
          rw [hpb.norm_smul, hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd,
            NormedSpace.LipschitzFreeP.norm_delta hd, abs_mul, abs_mul,
            abs_of_nonneg (hd.nonneg x o), abs_of_nonneg (hd.nonneg y o)]
  · have heq : a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
        b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) =
        (a + b) • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
        b • ((NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) -
          NormedSpace.LipschitzFreeP.delta x) := by module
    rw [heq]
    calc ‖(a + b) • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
            b • ((NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) -
              NormedSpace.LipschitzFreeP.delta x)‖ ^ p
        ≤ ‖(a + b) • (NormedSpace.LipschitzFreeP.delta x :
              NormedSpace.LipschitzFreeP p d o)‖ ^ p +
            ‖b • ((NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) -
              NormedSpace.LipschitzFreeP.delta x)‖ ^ p := hpb.norm_add_rpow_le _ _
      _ = |(a + b) * d x o| ^ p + |b * d x y| ^ p := by
          rw [hpb.norm_smul, hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd,
            NormedSpace.LipschitzFreeP.norm_delta_sub hd, hd.symm y x, abs_mul, abs_mul,
            abs_of_nonneg (hd.nonneg x o), abs_of_nonneg (hd.nonneg x y)]
  · have heq : a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
        b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) =
        (a + b) • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) +
        a • ((NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) -
          NormedSpace.LipschitzFreeP.delta y) := by module
    rw [heq]
    calc ‖(a + b) • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) +
            a • ((NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) -
              NormedSpace.LipschitzFreeP.delta y)‖ ^ p
        ≤ ‖(a + b) • (NormedSpace.LipschitzFreeP.delta y :
              NormedSpace.LipschitzFreeP p d o)‖ ^ p +
            ‖a • ((NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) -
              NormedSpace.LipschitzFreeP.delta y)‖ ^ p := hpb.norm_add_rpow_le _ _
      _ = |(a + b) * d y o| ^ p + |a * d x y| ^ p := by
          rw [hpb.norm_smul, hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd,
            NormedSpace.LipschitzFreeP.norm_delta_sub hd, abs_mul, abs_mul,
            abs_of_nonneg (hd.nonneg y o), abs_of_nonneg (hd.nonneg x y)]

private lemma twoPointsFormula_of_distinct {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (hx : x ≠ o) (hy : y ≠ o) (hxy : x ≠ y)
    (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      min (|a * d x o| ^ p + |b * d y o| ^ p)
        (min (|(a + b) * d x o| ^ p + |b * d x y| ^ p)
          (|(a + b) * d y o| ^ p + |a * d x y| ^ p)) := by
  classical
  have : Finite M := finite_of_three_eq o x y hM
  let _ : Fintype M := Fintype.ofFinite M
  have : Nontrivial M := ⟨⟨o, x, hx.symm⟩⟩
  let coeff : M → ℝ := fun w ↦ by classical exact if w = x then a else if w = y then b else 0
  have herase : Finset.univ.erase o = {x, y} := by
    ext w; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hwo; rcases hM w with rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl) <;> assumption
  have hdelta : deltaSum p d o coeff =
      a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o) := by
    rw [deltaSum_eq_sum_erase, herase, Finset.sum_pair hxy]
    simp [coeff, hxy.symm]
  refine le_antisymm (norm_two_delta_rpow_le_min hd o x y a b) ?_
  obtain ⟨T, hT⟩ := exists_rootedTree_norm_rpow_eq (o := o) hd coeff
  rw [hdelta] at hT
  rw [hT]
  rcases rootedTree_threePoint_cases hx hy hxy hM T with hT1 | hT2 | hT3
  · rw [hT1, treeFunctionalRpow_star_threePoint d hx hy hxy hM hd.symm coeff]
    simp only [coeff, ite_true, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.symm)]
    exact min_le_left _ _
  · rw [hT2, treeFunctionalRpow_branch_threePoint d hx hy hxy hM hd.symm coeff]
    simp only [coeff, ite_true, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.symm)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  · have hM' : ∀ w : M, w = o ∨ w = y ∨ w = x := fun w ↦ by
      rcases hM w with rfl | rfl | rfl <;> tauto
    have hval := treeFunctionalRpow_branch_threePoint d (p := p) hy hx hxy.symm hM' hd.symm coeff
    have hT_eq : threePointBranchTree o y x hx hxy.symm hM' =
        threePointBranchTree o y x hx hxy.symm (fun w ↦ by
          rcases hM w with rfl | rfl | rfl <;> tauto) := rfl
    rw [hT3, ← hT_eq, hval, add_comm (coeff y) (coeff x), hd.symm y x]
    simp only [coeff, ite_true, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy.symm)]
    exact (min_le_right _ _).trans (min_le_right _ _)

/-- Exact closed-form norm formula on a pointed `p`-metric space `M = {o, x, y}`. -/
theorem twoPointsFormula_of_eq {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      min (|a * d x o| ^ p + |b * d y o| ^ p)
        (min (|(a + b) * d x o| ^ p + |b * d x y| ^ p)
          (|(a + b) * d y o| ^ p + |a * d x y| ^ p)) := by
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  by_cases hx : x = o
  · rw [hx] at hM ⊢
    simp only [NormedSpace.LipschitzFreeP.delta_root, smul_zero, zero_add, hd.self, mul_zero,
      abs_zero, Real.zero_rpow hd.pos.ne', hd.symm o y]
    rw [hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd]
    simp only [abs_mul, abs_of_nonneg (hd.nonneg y o)]
    refine le_antisymm (le_min le_rfl (le_min le_rfl ?_)) (min_le_left _ _)
    have htri : |b * d y o| ^ p ≤ |(a + b) * d y o| ^ p + |a * d y o| ^ p := by
      rw [show b * d y o = (a + b) * d y o + (-a * d y o) by ring]
      simpa only [neg_mul, abs_neg] using
        rpow_abs_add_le hd.pos.le hd.le_one ((a + b) * d y o) (-a * d y o)
    simpa only [abs_mul, abs_of_nonneg (hd.nonneg y o)] using htri
  · by_cases hy : y = o
    · rw [hy] at hM ⊢
      simp only [NormedSpace.LipschitzFreeP.delta_root, smul_zero, add_zero, hd.self, mul_zero,
        abs_zero, Real.zero_rpow hd.pos.ne']
      rw [hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd]
      simp only [abs_mul, abs_of_nonneg (hd.nonneg x o), zero_add]
      refine le_antisymm (le_min le_rfl (le_min ?_ le_rfl)) (min_le_left _ _)
      have htri : |a * d x o| ^ p ≤ |(a + b) * d x o| ^ p + |b * d x o| ^ p := by
        rw [show a * d x o = (a + b) * d x o + (-b * d x o) by ring]
        simpa only [neg_mul, abs_neg] using
          rpow_abs_add_le hd.pos.le hd.le_one ((a + b) * d x o) (-b * d x o)
      simpa only [abs_mul, abs_of_nonneg (hd.nonneg x o)] using htri
    · by_cases hxy : x = y
      · rw [hxy] at hM ⊢
        simp only [hd.self, mul_zero, abs_zero, Real.zero_rpow hd.pos.ne', add_zero]
        rw [← add_smul, hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd]
        simp only [abs_mul, abs_of_nonneg (hd.nonneg y o)]
        refine le_antisymm (le_min ?_ (le_min le_rfl le_rfl))
          ((min_le_right _ _).trans (min_le_left _ _))
        have htri : |(a + b) * d y o| ^ p ≤ |a * d y o| ^ p + |b * d y o| ^ p := by
          rw [add_mul]
          exact rpow_abs_add_le hd.pos.le hd.le_one (a * d y o) (b * d y o)
        simpa only [abs_mul, abs_of_nonneg (hd.nonneg y o)] using htri
      · exact twoPointsFormula_of_distinct hd hx hy hxy hM a b

/-- Product-power variant of `twoPointsFormula_of_eq`, writing `|c| ^ p * d u v ^ p`. -/
theorem twoPointsFormula_of_eq_mul {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      min (|a| ^ p * d x o ^ p + |b| ^ p * d y o ^ p)
        (min (|a + b| ^ p * d x o ^ p + |b| ^ p * d x y ^ p)
          (|a + b| ^ p * d y o ^ p + |a| ^ p * d x y ^ p)) := by
  rw [twoPointsFormula_of_eq hd hM a b]
  simp only [abs_mul, abs_of_nonneg (hd.nonneg x o), abs_of_nonneg (hd.nonneg y o),
    abs_of_nonneg (hd.nonneg x y), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _)]

/-- Symmetric-root variant of `twoPointsFormula_of_eq` with `d o x` and `d o y`. -/
theorem twoPointsFormula_of_eq_root_left {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (hM : ∀ w : M, w = o ∨ w = x ∨ w = y) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      min (|a * d o x| ^ p + |b * d o y| ^ p)
        (min (|(a + b) * d o x| ^ p + |b * d x y| ^ p)
          (|(a + b) * d o y| ^ p + |a * d x y| ^ p)) := by
  rw [twoPointsFormula_of_eq hd hM a b, hd.symm x o, hd.symm y o]

/-- Exact closed-form norm formula when `(Set.univ : Set M) = {o, x, y}`. -/
theorem twoPointsFormula_of_univ_eq {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x y : M} (hM : (Set.univ : Set M) = {o, x, y}) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      b • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      min (|a * d x o| ^ p + |b * d y o| ^ p)
        (min (|(a + b) * d x o| ^ p + |b * d x y| ^ p)
          (|(a + b) * d y o| ^ p + |a * d x y| ^ p)) :=
  twoPointsFormula_of_eq hd (fun w ↦ by
    have hw : w ∈ ({o, x, y} : Set M) := hM ▸ Set.mem_univ w
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hw) a b

/-- Exact closed-form norm formula on the three-point subspace `{o, x, y}` inside any ambient
`p`-metric space `(M, d)`. -/
theorem twoPointsFormula_finset {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta (⟨x, Set.mem_insert_of_mem o (Set.mem_insert x {y})⟩ :
        ({o, x, y} : Set M)) :
        NormedSpace.LipschitzFreeP p (fun u v : ({o, x, y} : Set M) ↦ d u.1 v.1)
          ⟨o, Set.mem_insert o {x, y}⟩) +
      b • (NormedSpace.LipschitzFreeP.delta (⟨y, Set.mem_insert_of_mem o
          (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩ : ({o, x, y} : Set M)) :
        NormedSpace.LipschitzFreeP p (fun u v : ({o, x, y} : Set M) ↦ d u.1 v.1)
          ⟨o, Set.mem_insert o {x, y}⟩)‖ ^ p =
      min (|a * d x o| ^ p + |b * d y o| ^ p)
        (min (|(a + b) * d x o| ^ p + |b * d x y| ^ p)
          (|(a + b) * d y o| ^ p + |a * d x y| ^ p)) := by
  let N : Set M := {o, x, y}
  let oN : N := ⟨o, Set.mem_insert o {x, y}⟩
  let xN : N := ⟨x, Set.mem_insert_of_mem o (Set.mem_insert x {y})⟩
  let yN : N := ⟨y, Set.mem_insert_of_mem o (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  have hN : ∀ w : N, w = oN ∨ w = xN ∨ w = yN := fun ⟨w, hw⟩ ↦ by
    simp only [N, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact twoPointsFormula_of_eq (hd.restrict N) hN a b

/-- Product-power variant of `twoPointsFormula_finset` on the three-point subspace `{o, x, y}`.
-/
theorem twoPointsFormula_finset_mul {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) (o x y : M) (a b : ℝ) :
    ‖a • (NormedSpace.LipschitzFreeP.delta (⟨x, Set.mem_insert_of_mem o (Set.mem_insert x {y})⟩ :
        ({o, x, y} : Set M)) :
        NormedSpace.LipschitzFreeP p (fun u v : ({o, x, y} : Set M) ↦ d u.1 v.1)
          ⟨o, Set.mem_insert o {x, y}⟩) +
      b • (NormedSpace.LipschitzFreeP.delta (⟨y, Set.mem_insert_of_mem o
          (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩ : ({o, x, y} : Set M)) :
        NormedSpace.LipschitzFreeP p (fun u v : ({o, x, y} : Set M) ↦ d u.1 v.1)
          ⟨o, Set.mem_insert o {x, y}⟩)‖ ^ p =
      min (|a| ^ p * d x o ^ p + |b| ^ p * d y o ^ p)
        (min (|a + b| ^ p * d x o ^ p + |b| ^ p * d x y ^ p)
          (|a + b| ^ p * d y o ^ p + |a| ^ p * d x y ^ p)) := by
  rw [twoPointsFormula_finset hd o x y a b]
  simp only [abs_mul, abs_of_nonneg (hd.nonneg x o), abs_of_nonneg (hd.nonneg y o),
    abs_of_nonneg (hd.nonneg x y), Real.mul_rpow (abs_nonneg _) (hd.nonneg _ _)]

end TwoPointsFormula

/-! ### 2. Cardinality, Unconditional Quasi-Norm Series, and Positive Coefficients -/

section PositiveCoefficients

/-- Equivalence between `Nontrivial {x : M // x ≠ o}` and `Infinite M ∨ 3 ≤ Nat.card M`. -/
theorem nontrivial_ne_iff_infinite_or_three_le_card {M : Type u} (o : M) :
    Nontrivial {x : M // x ≠ o} ↔ Infinite M ∨ 3 ≤ Nat.card M := by
  classical
  let e : M ≃ Option {x : M // x ≠ o} :=
    { toFun := fun x ↦ if hx : x = o then none else some ⟨x, hx⟩
      invFun := fun | none => o | some u => u.1
      left_inv := fun x ↦ by by_cases hx : x = o <;> simp [hx]
      right_inv := fun x ↦ by cases x with | none => simp | some u => simp [u.2] }
  constructor
  · intro _
    by_cases hfin : Finite M
    · refine Or.inr ?_
      have : Finite {x : M // x ≠ o} := inferInstance
      let _ : Fintype {x : M // x ≠ o} := Fintype.ofFinite _
      have hcard : Nat.card M = Nat.card {x : M // x ≠ o} + 1 := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
          ← Nat.card_eq_fintype_card]
      have h2 : 1 < Nat.card {x : M // x ≠ o} := Finite.one_lt_card
      omega
    · exact Or.inl (not_finite_iff_infinite.mp hfin)
  · rintro (hinf | hcard)
    · have : Infinite {x : M // x ≠ o} := not_finite_iff_infinite.mp fun hfin ↦ by
        have : Finite (Option {x : M // x ≠ o}) := inferInstance
        have : Finite M := Finite.of_equiv _ e.symm
        exact not_finite_iff_infinite.mpr hinf ‹Finite M›
      exact inferInstance
    · have hne0 : Nat.card M ≠ 0 := by omega
      have : Finite M := Nat.finite_of_card_ne_zero hne0
      let _ : Fintype {x : M // x ≠ o} := Fintype.ofFinite _
      have hcard' : Nat.card M = Nat.card {x : M // x ≠ o} + 1 := by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option,
          ← Nat.card_eq_fintype_card]
      exact Finite.one_lt_card_iff_nontrivial.mp (by omega)

/-- On a finite type `M`, `Nontrivial {x : M // x ≠ o}` holds iff `3 ≤ Nat.card M`. -/
theorem nontrivial_ne_iff_three_le_card {M : Type u} [Finite M] (o : M) :
    Nontrivial {x : M // x ≠ o} ↔ 3 ≤ Nat.card M := by
  rw [nontrivial_ne_iff_infinite_or_three_le_card]
  exact ⟨fun h ↦ h.resolve_left fun hinf ↦ not_finite_iff_infinite.mpr hinf ‹Finite M›,
    fun h ↦ Or.inr h⟩

/-- On a finite type `M`, `Nontrivial {x : M // x ≠ o}` holds iff `3 ≤ (Set.univ : Set M).ncard`.
-/
theorem nontrivial_ne_iff_three_le_ncard {M : Type u} [Finite M] (o : M) :
    Nontrivial {x : M // x ≠ o} ↔ 3 ≤ (Set.univ : Set M).ncard := by
  rw [Set.ncard_univ, nontrivial_ne_iff_three_le_card]

/-- Unconditional convergence of a family `f : ι → Y` to `μ : Y` in quasi-norm:
`‖(∑ x ∈ F, f x) - μ‖ → 0` along the directed set `Filter.atTop : Filter (Finset ι)`. -/
def HasQuasiSum {ι : Type*} {Y : Type*} [AddCommGroup Y] [Norm Y]
    (f : ι → Y) (μ : Y) : Prop :=
  Filter.Tendsto (fun F : Finset ι ↦ ‖(∑ x ∈ F, f x) - μ‖) Filter.atTop (𝓝 0)

theorem hasQuasiSum_def {ι : Type*} {Y : Type*} [AddCommGroup Y] [Norm Y]
    (f : ι → Y) (μ : Y) :
    HasQuasiSum f μ =
      Filter.Tendsto (fun F : Finset ι ↦ ‖(∑ x ∈ F, f x) - μ‖) Filter.atTop (𝓝 0) := by rfl

@[simp]
theorem hasQuasiSum_iff {ι : Type*} {Y : Type*} [AddCommGroup Y] [Norm Y]
    (f : ι → Y) (μ : Y) :
    HasQuasiSum f μ ↔
      Filter.Tendsto (fun F : Finset ι ↦ ‖(∑ x ∈ F, f x) - μ‖) Filter.atTop (𝓝 0) := by
  exact Iff.rfl

/-- Uniqueness of unconditional quasi-norm sums in any `p`-Banach space. -/
theorem hasQuasiSum_unique {ι : Type*} {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [Norm Y]
    {p : ℝ} (hY : NormedSpace.IsPBanachSpace Y p) {f : ι → Y} {μ₁ μ₂ : Y}
    (h₁ : HasQuasiSum f μ₁) (h₂ : HasQuasiSum f μ₂) : μ₁ = μ₂ := by
  have hle : ∀ ε > 0, ‖μ₁ - μ₂‖ ^ p ≤ ε := fun ε hε ↦ by
    have hδ : 0 < (ε / 2) ^ (1 / p) := Real.rpow_pos_of_pos (half_pos hε) _
    have h1 := Metric.tendsto_nhds.mp h₁ ((ε / 2) ^ (1 / p)) hδ
    have h2 := Metric.tendsto_nhds.mp h₂ ((ε / 2) ^ (1 / p)) hδ
    obtain ⟨F, hF1, hF2⟩ := (h1.and h2).exists
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hY.norm_nonneg _)] at hF1 hF2
    have hr1 : ‖(∑ x ∈ F, f x) - μ₁‖ ^ p ≤ ε / 2 := by
      have hlt := Real.rpow_lt_rpow (hY.norm_nonneg _) hF1 hY.pos
      rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hY.pos.ne', Real.rpow_one] at hlt
      exact hlt.le
    have hr2 : ‖(∑ x ∈ F, f x) - μ₂‖ ^ p ≤ ε / 2 := by
      have hlt := Real.rpow_lt_rpow (hY.norm_nonneg _) hF2 hY.pos
      rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel hY.pos.ne', Real.rpow_one] at hlt
      exact hlt.le
    calc ‖μ₁ - μ₂‖ ^ p
        = ‖(μ₁ - ∑ x ∈ F, f x) + ((∑ x ∈ F, f x) - μ₂)‖ ^ p := by
            rw [sub_add_sub_cancel]
      _ ≤ ‖μ₁ - ∑ x ∈ F, f x‖ ^ p + ‖(∑ x ∈ F, f x) - μ₂‖ ^ p := hY.norm_add_rpow_le _ _
      _ = ‖(∑ x ∈ F, f x) - μ₁‖ ^ p + ‖(∑ x ∈ F, f x) - μ₂‖ ^ p := by rw [hY.norm_sub_rev]
      _ ≤ ε / 2 + ε / 2 := add_le_add hr1 hr2
      _ = ε := add_halves ε
  have h0 : ‖μ₁ - μ₂‖ ^ p = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hle ε hε)
      (Real.rpow_nonneg (hY.norm_nonneg _) _)
  rw [Real.rpow_eq_zero (hY.norm_nonneg _) hY.pos.ne', hY.norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Continuity of `‖·‖ ^ p` along `HasQuasiSum` in a `p`-Banach space. -/
theorem tendsto_norm_rpow_of_hasQuasiSum {ι : Type*} {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [Norm Y] {p : ℝ} (hY : NormedSpace.IsPBanachSpace Y p) {f : ι → Y} {μ : Y}
    (hf : HasQuasiSum f μ) :
    Filter.Tendsto (fun F : Finset ι ↦ ‖∑ x ∈ F, f x‖ ^ p) Filter.atTop (𝓝 (‖μ‖ ^ p)) := by
  have hrpow :
      Filter.Tendsto (fun F : Finset ι ↦ ‖(∑ x ∈ F, f x) - μ‖ ^ p) Filter.atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ p) 0 :=
      (Real.continuous_rpow_const hY.pos.le).continuousAt
    rw [hasQuasiSum_iff] at hf
    simpa only [Function.comp_def, Real.zero_rpow hY.pos.ne'] using hcont.tendsto.comp hf
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ _root_.norm_nonneg _) (fun F ↦ ?_) hrpow
  rw [Real.norm_eq_abs]
  exact hY.isPSubadditiveNorm.abs_norm_rpow_sub_le hY.norm_neg _ _

/-- Unconditional `p`-Banach series convergence in `LipschitzFreeP p d o` for any coefficient
family `a : M → ℝ` (without sign restriction) satisfying `Summable (fun x ↦ (|a x| * d x o) ^ p)`.
-/
theorem existsUnique_hasQuasiSum_of_summable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) {a : M → ℝ} (ha : Summable (fun x : M ↦ (|a x| * d x o) ^ p)) :
    ∃! μ : NormedSpace.LipschitzFreeP p d o,
      HasQuasiSum (fun x : M ↦ a x • (NormedSpace.LipschitzFreeP.delta x :
        NormedSpace.LipschitzFreeP p d o)) μ := by
  classical
  have hY := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  let _ : MetricSpace (NormedSpace.LipschitzFreeP p d o) := hY.metricSpaceRpow
  have hcomp : CompleteSpace (NormedSpace.LipschitzFreeP p d o) :=
    hY.completeSpace_metricSpaceRpow
  let S : Finset M → NormedSpace.LipschitzFreeP p d o :=
    fun F ↦ ∑ x ∈ F, a x • NormedSpace.LipschitzFreeP.delta x
  have hcauchy : Cauchy (Filter.map S Filter.atTop) := by
    refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.mp ha (ε / 2) (half_pos hε)
    refine ⟨S '' {F : Finset M | F₀ ⊆ F}, Filter.image_mem_map (Filter.mem_atTop F₀), ?_⟩
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    change ‖S F₁ - S F₂‖ ^ p < ε
    have hsplit1 : S F₁ - S F₀ = ∑ x ∈ F₁ \ F₀, a x • NormedSpace.LipschitzFreeP.delta x := by
      dsimp only [S]
      rw [← Finset.sum_sdiff hF₁, add_sub_cancel_right]
    have hsplit2 : S F₂ - S F₀ = ∑ x ∈ F₂ \ F₀, a x • NormedSpace.LipschitzFreeP.delta x := by
      dsimp only [S]
      rw [← Finset.sum_sdiff hF₂, add_sub_cancel_right]
    have hb1 : ‖S F₁ - S F₀‖ ^ p < ε / 2 := by
      rw [hsplit1]
      refine (hY.norm_sum_rpow_le _ _).trans_lt ?_
      have heq : ∑ x ∈ F₁ \ F₀, ‖a x • (NormedSpace.LipschitzFreeP.delta x :
          NormedSpace.LipschitzFreeP p d o)‖ ^ p = ∑ x ∈ F₁ \ F₀, (|a x| * d x o) ^ p :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hY.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd]
      rw [heq]
      have hnonneg : 0 ≤ ∑ x ∈ F₁ \ F₀, (|a x| * d x o) ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hd.nonneg _ _)) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
        hF₀ (F₁ \ F₀) Finset.sdiff_disjoint
    have hb2 : ‖S F₂ - S F₀‖ ^ p < ε / 2 := by
      rw [hsplit2]
      refine (hY.norm_sum_rpow_le _ _).trans_lt ?_
      have heq : ∑ x ∈ F₂ \ F₀, ‖a x • (NormedSpace.LipschitzFreeP.delta x :
          NormedSpace.LipschitzFreeP p d o)‖ ^ p = ∑ x ∈ F₂ \ F₀, (|a x| * d x o) ^ p :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [hY.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd]
      rw [heq]
      have hnonneg : 0 ≤ ∑ x ∈ F₂ \ F₀, (|a x| * d x o) ^ p :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (hd.nonneg _ _)) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using
        hF₀ (F₂ \ F₀) Finset.sdiff_disjoint
    calc ‖S F₁ - S F₂‖ ^ p
        = ‖(S F₁ - S F₀) + -(S F₂ - S F₀)‖ ^ p := by rw [neg_sub, sub_add_sub_cancel]
      _ ≤ ‖S F₁ - S F₀‖ ^ p + ‖-(S F₂ - S F₀)‖ ^ p := hY.norm_add_rpow_le _ _
      _ = ‖S F₁ - S F₀‖ ^ p + ‖S F₂ - S F₀‖ ^ p := by rw [hY.norm_neg]
      _ < ε / 2 + ε / 2 := add_lt_add hb1 hb2
      _ = ε := add_halves ε
  obtain ⟨μ, hμ⟩ := hcomp.complete hcauchy
  have hlim : HasQuasiSum (fun x : M ↦ a x • (NormedSpace.LipschitzFreeP.delta x :
      NormedSpace.LipschitzFreeP p d o)) μ := by
    rw [hasQuasiSum_iff, Metric.tendsto_nhds]
    intro ε hε
    have htend : Filter.Tendsto S Filter.atTop (𝓝 μ) := hμ
    filter_upwards [Metric.tendsto_nhds.mp htend (ε ^ p) (Real.rpow_pos_of_pos hε p)] with F hF
    change ‖S F - μ‖ ^ p < ε ^ p at hF
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (hY.norm_nonneg _) _) hF
      (one_div_pos.mpr hY.pos)
    rw [← Real.rpow_mul (hY.norm_nonneg _), ← Real.rpow_mul hε.le,
      mul_one_div_cancel hY.pos.ne', Real.rpow_one, Real.rpow_one] at hlt
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hY.norm_nonneg _)]
    exact hlt
  exact ⟨μ, hlim, fun ν hν ↦ hasQuasiSum_unique hY hν hlim⟩

/-- Explicit limit construction for nonnegative coefficient families with
`Summable (fun x ↦ (a x * d x o) ^ p)`. -/
theorem existsUnique_limit_of_summable {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) {a : M → ℝ} (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha : Summable (fun x : M ↦ (a x * d x o) ^ p)) :
    ∃! μ : NormedSpace.LipschitzFreeP p d o,
      Filter.Tendsto
        (fun F : Finset M ↦ ‖(∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
          NormedSpace.LipschitzFreeP p d o)) - μ‖) Filter.atTop (𝓝 0) := by
  have ha' : Summable (fun x : M ↦ (|a x| * d x o) ^ p) := by
    simpa only [abs_of_nonneg (ha_nonneg _)] using ha
  simpa only [hasQuasiSum_iff] using existsUnique_hasQuasiSum_of_summable hd ha'

/-- Limit of `((1 + α)^p - α^p)` as `α → ∞` vanishes for `0 < p < 1`. -/
theorem tendsto_one_add_rpow_sub_rpow_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun α : ℝ ↦ (1 + α) ^ p - α ^ p) Filter.atTop (𝓝 0) := by
  have hbound : ∀ᶠ α : ℝ in Filter.atTop, 0 ≤ (1 + α) ^ p - α ^ p ∧
      (1 + α) ^ p - α ^ p ≤ p * α ^ (p - 1) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    refine ⟨sub_nonneg.mpr (Real.rpow_le_rpow hα.le (by linarith) hp0.le), ?_⟩
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Set.Icc α (α + 1)) :=
      fun t ht ↦
        (Real.continuousAt_rpow_const t p (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo α (α + 1),
        HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) (by linarith : α < α + 1) hcont hderiv
    rw [show α + 1 - α = 1 by ring, div_one, add_comm α 1] at hslope
    rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hα hc.1.le (by linarith)) hp0.le
  have hneg : 0 < 1 - p := sub_pos.mpr hp1
  have htend0 : Filter.Tendsto (fun α : ℝ ↦ p * α ^ (p - 1)) Filter.atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_neg_atTop hneg).const_mul p
    simpa only [neg_sub, mul_zero] using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
    (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)

/-- Characterization of `d(x, o) = d(x, M \ {x})` in a `p`-metric space for `x ≠ o`. -/
theorem dist_eq_sInf_compl_iff {p : ℝ} {M : Type u} {d : M → M → ℝ}
    (hd : Metric.IsPMetric p d) {o x : M} (hx : x ≠ o) :
    d x o = sInf {d x y | y ≠ x} ↔ ∀ y : M, y ≠ x → d x o ≤ d x y := by
  let S : Set ℝ := {d x y | y ≠ x}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hd.nonneg x y⟩
  have hmem : d x o ∈ S := ⟨o, hx.symm, rfl⟩
  constructor
  · intro heq y hy
    rw [heq]
    exact csInf_le hbdd ⟨y, hy, rfl⟩
  · intro hmin
    have hleast : IsLeast S (d x o) := ⟨hmem, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩
    exact hleast.csInf_eq.symm

/-- Condition `(a)`: every nonnegative coefficient family with `∑ (a x * d x o) ^ p < ∞`
converges unconditionally to an element `μ` with `‖μ‖ ^ p = ∑' x, (a x * d x o) ^ p`. -/
def PositiveCoefSeriesProp (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Prop :=
  ∀ a : M → ℝ, (∀ x, 0 ≤ a x) → Summable (fun x : M ↦ (a x * d x o) ^ p) →
    ∃! μ : NormedSpace.LipschitzFreeP p d o,
      Filter.Tendsto
        (fun F : Finset M ↦ ‖(∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
          NormedSpace.LipschitzFreeP p d o)) - μ‖)
        Filter.atTop (𝓝 0) ∧
      ‖μ‖ ^ p = ∑' x : M, (a x * d x o) ^ p

theorem positiveCoefSeriesProp_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    PositiveCoefSeriesProp p d o =
      (∀ a : M → ℝ, (∀ x, 0 ≤ a x) → Summable (fun x : M ↦ (a x * d x o) ^ p) →
        ∃! μ : NormedSpace.LipschitzFreeP p d o,
          Filter.Tendsto
            (fun F : Finset M ↦ ‖(∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
              NormedSpace.LipschitzFreeP p d o)) - μ‖)
            Filter.atTop (𝓝 0) ∧
          ‖μ‖ ^ p = ∑' x : M, (a x * d x o) ^ p) := by rfl

@[simp]
theorem positiveCoefSeriesProp_iff (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    PositiveCoefSeriesProp p d o ↔
      ∀ a : M → ℝ, (∀ x, 0 ≤ a x) → Summable (fun x : M ↦ (a x * d x o) ^ p) →
        ∃! μ : NormedSpace.LipschitzFreeP p d o,
          Filter.Tendsto
            (fun F : Finset M ↦ ‖(∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
              NormedSpace.LipschitzFreeP p d o)) - μ‖)
            Filter.atTop (𝓝 0) ∧
          ‖μ‖ ^ p = ∑' x : M, (a x * d x o) ^ p := by exact Iff.rfl

/-- Condition `(b)`: `‖δ(x) + α δ(y)‖ ^ p = d(x, o)^p + α^p d(y, o)^p` for all `α ≥ 0` and
distinct non-root points `x, y`. -/
def TwoPositiveCoefProp (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) : Prop :=
  ∀ α : ℝ, 0 ≤ α → ∀ {x y : M}, x ≠ o → y ≠ o → x ≠ y →
    ‖(NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      α • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      d x o ^ p + α ^ p * d y o ^ p

theorem twoPositiveCoefProp_def (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    TwoPositiveCoefProp p d o =
      (∀ α : ℝ, 0 ≤ α → ∀ {x y : M}, x ≠ o → y ≠ o → x ≠ y →
        ‖(NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
          α • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
          d x o ^ p + α ^ p * d y o ^ p) := by rfl

@[simp]
theorem twoPositiveCoefProp_iff (p : ℝ) {M : Type u} (d : M → M → ℝ) (o : M) :
    TwoPositiveCoefProp p d o ↔
      ∀ α : ℝ, 0 ≤ α → ∀ {x y : M}, x ≠ o → y ≠ o → x ≠ y →
        ‖(NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
          α • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
          d x o ^ p + α ^ p * d y o ^ p := by exact Iff.rfl

/-- Condition `(c)`: every non-root point `x ≠ o` satisfies `d(x, o) ≤ d(x, y)` for all
`y ≠ x` (equivalently `d(x, o) = d(x, M \ {x})`). -/
def DistRootMinimalProp {M : Type u} (d : M → M → ℝ) (o : M) : Prop :=
  ∀ x : M, x ≠ o → ∀ y : M, y ≠ x → d x o ≤ d x y

theorem distRootMinimalProp_def {M : Type u} (d : M → M → ℝ) (o : M) :
    DistRootMinimalProp d o = (∀ x : M, x ≠ o → ∀ y : M, y ≠ x → d x o ≤ d x y) := by rfl

@[simp]
theorem distRootMinimalProp_iff {M : Type u} (d : M → M → ℝ) (o : M) :
    DistRootMinimalProp d o ↔ ∀ x : M, x ≠ o → ∀ y : M, y ≠ x → d x o ≤ d x y := by exact Iff.rfl

/-- Finite-sum specialization of `(c) → (a)`: under `DistRootMinimalProp d o`, any finite linear
combination with nonnegative coefficients satisfies
`‖∑ x ∈ F, a x • δ(x)‖ ^ p = ∑ x ∈ F, (a x * d x o) ^ p`. -/
theorem positiveCoef_finset {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hmin : DistRootMinimalProp d o)
    (F : Finset M) (a : M → ℝ) (ha : ∀ x ∈ F, 0 ≤ a x) :
    ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      ∑ x ∈ F, (a x * d x o) ^ p := by
  classical
  have hpb := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  have hle : ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
      NormedSpace.LipschitzFreeP p d o)‖ ^ p ≤ ∑ x ∈ F, (a x * d x o) ^ p := by
    refine (hpb.norm_sum_rpow_le F _).trans_eq ?_
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [hpb.norm_smul, NormedSpace.LipschitzFreeP.norm_delta hd, abs_of_nonneg (ha x hx)]
  refine le_antisymm hle ?_
  let a' : M → ℝ := fun x ↦ if x ∈ F ∧ x ≠ o then a x else 0
  have ha'_nn : ∀ x, 0 ≤ a' x := fun x ↦ by
    dsimp only [a']; split_ifs with h
    · exact ha x h.1
    · exact le_rfl
  let F₀ : Finset M := insert o F
  have hoF₀ : o ∈ F₀ := Finset.mem_insert_self o F
  have hsum_delta : ∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
      NormedSpace.LipschitzFreeP p d o) =
      ∑ x ∈ F₀, a' x • (NormedSpace.LipschitzFreeP.delta x :
        NormedSpace.LipschitzFreeP p d o) := by
    have ho_zero : a' o • (NormedSpace.LipschitzFreeP.delta o :
        NormedSpace.LipschitzFreeP p d o) = 0 := by simp
    rw [← Finset.sum_subset (Finset.subset_insert o F) fun x hx hxF ↦ by
      have hxo : x = o := (Finset.mem_insert.mp hx).resolve_right hxF
      rw [hxo, ho_zero]]
    exact Finset.sum_congr rfl fun x hx ↦ by
      by_cases hxo : x = o
      · subst hxo; simp [a']
      · simp [a', hx, hxo]
  have hsum_rhs : ∑ x ∈ F, (a x * d x o) ^ p = ∑ x ∈ F₀, (a' x * d x o) ^ p := by
    rw [← Finset.sum_subset (Finset.subset_insert o F) fun x hx hxF ↦ by
      have hxo : x = o := (Finset.mem_insert.mp hx).resolve_right hxF
      rw [hxo, hd.self, mul_zero, Real.zero_rpow hd.pos.ne']]
    exact Finset.sum_congr rfl fun x hx ↦ by
      by_cases hxo : x = o
      · subst hxo; simp [a', hd.self, Real.zero_rpow hd.pos.ne']
      · simp [a', hx, hxo]
  have hrhs_nn : 0 ≤ ∑ x ∈ F, (a x * d x o) ^ p :=
    Finset.sum_nonneg fun x hx ↦ Real.rpow_nonneg (mul_nonneg (ha x hx) (hd.nonneg x o)) _
  have hsub_ge : ∀ (N : Finset M) (hFN : F₀ ⊆ N),
      (∑ x ∈ F, (a x * d x o) ^ p) ^ (1 / p) ≤
        ‖∑ x ∈ F₀.attach, a' x.1 •
          (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
            NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF₀⟩)‖ := by
    intro N hFN
    let oN : N := ⟨o, hFN hoF₀⟩
    let dN : N → N → ℝ := fun u v ↦ d u.1 v.1
    have hdN : Metric.IsPMetric p dN := hd.restrict (N : Set M)
    have hpbN := NormedSpace.LipschitzFreeP.isPBanachSpace (o := oN) hdN
    have hpow_le : ∑ x ∈ F, (a x * d x o) ^ p ≤
        ‖∑ x ∈ F₀.attach, a' x.1 •
          (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
            NormedSpace.LipschitzFreeP p dN oN)‖ ^ p := by
      by_cases hnt : Nontrivial N
      · let aN : N → ℝ := fun u ↦ a' u.1
        let incl : {x : M // x ∈ F₀} → N := fun x ↦ ⟨x.1, hFN x.2⟩
        have hincl_inj : Function.Injective incl := fun x y h ↦
          Subtype.ext (congrArg (Subtype.val : N → M) h)
        have hdeltaN : deltaSum p dN oN aN = ∑ x ∈ F₀.attach, a' x.1 •
            (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
              NormedSpace.LipschitzFreeP p dN oN) := by
          rw [deltaSum_eq_sum_univ, ← Finset.sum_subset
            (Finset.subset_univ (F₀.attach.image incl))
            fun u _ hu ↦ by
              have hnot : u.1 ∉ F₀ := fun hmem ↦ hu (Finset.mem_image.mpr
                ⟨⟨u.1, hmem⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
              have ha0 : aN u = 0 := by
                dsimp only [aN, a']; split_ifs with h
                · exact absurd (Finset.mem_insert_of_mem h.1) hnot
                · rfl
              rw [ha0, zero_smul]]
          rw [Finset.sum_image (fun x _ y _ h ↦ hincl_inj h)]
        obtain ⟨T, hT⟩ := exists_rootedTree_norm_rpow_eq (o := oN) hdN aN
        rw [hdeltaN] at hT
        rw [hT, treeFunctionalRpow_eq_sum_erase]
        have hterm : ∀ u ∈ Finset.univ.erase oN, (a' u.1 * d u.1 o) ^ p ≤
            |subtreeCoeff T.2 oN u aN * dN (treePred T.2 oN u) u| ^ p := fun u hu ↦ by
          have huoN : u ≠ oN := (Finset.mem_erase.mp hu).1
          have huo : u.1 ≠ o := fun h ↦ huoN (Subtype.ext h)
          have hpred_ne : (treePred T.2 oN u).1 ≠ u.1 :=
            fun h ↦ treePred_ne_self T.2 huoN (Subtype.ext h)
          have hdist : d u.1 o ≤ dN (treePred T.2 oN u) u := by
            dsimp only [dN]; rw [hd.symm (treePred T.2 oN u).1 u.1]
            exact hmin u.1 huo (treePred T.2 oN u).1 hpred_ne
          have ha_le : a' u.1 ≤ subtreeCoeff T.2 oN u aN := by
            have hfin : (subtreeVertices T.2 oN u).Finite := Set.toFinite _
            rw [subtreeCoeff_def, finsum_mem_eq_finite_toFinset_sum aN hfin]
            exact Finset.single_le_sum (fun y _ ↦ ha'_nn y.1)
              (hfin.mem_toFinset.mpr (self_mem_subtreeVertices T.2 oN u))
          have hm : a' u.1 * d u.1 o ≤ subtreeCoeff T.2 oN u aN * dN (treePred T.2 oN u) u :=
            mul_le_mul ha_le hdist (hd.nonneg u.1 o) ((ha'_nn u.1).trans ha_le)
          have hm_nn : 0 ≤ a' u.1 * d u.1 o := mul_nonneg (ha'_nn u.1) (hd.nonneg u.1 o)
          rw [abs_of_nonneg (hm_nn.trans hm)]
          exact Real.rpow_le_rpow hm_nn hm hd.pos.le
        have hsum_F₀ : ∑ x ∈ F₀, (a' x * d x o) ^ p ≤
            ∑ u ∈ Finset.univ.erase oN, (a' u.1 * d u.1 o) ^ p := by
          let emb : {x : M // x ∈ F₀.erase o} → N :=
            fun x ↦ ⟨x.1, hFN (Finset.erase_subset o F₀ x.2)⟩
          have hemb_inj : Function.Injective emb := fun x y h ↦
            Subtype.ext (congrArg (Subtype.val : N → M) h)
          rw [← Finset.add_sum_erase F₀ _ hoF₀, hd.self, mul_zero,
            Real.zero_rpow hd.pos.ne', zero_add]
          have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun u : N ↦ (a' u.1 * d u.1 o) ^ p)
            (s := (F₀.erase o).attach.image emb) (t := Finset.univ.erase oN)
            (fun u hu ↦ by
              rcases Finset.mem_image.mp hu with ⟨⟨x, hx⟩, _, rfl⟩
              exact Finset.mem_erase.mpr
                ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (congrArg (Subtype.val : N → M) h),
                  Finset.mem_univ _⟩)
            (fun u _ _ ↦ Real.rpow_nonneg (mul_nonneg (ha'_nn u.1) (hd.nonneg u.1 o)) p)
          refine le_trans ?_ hsub_le
          rw [Finset.sum_image (fun x _ y _ h ↦ hemb_inj h),
            Finset.sum_attach (F₀.erase o) fun x ↦ (a' x * d x o) ^ p]
        exact (hsum_rhs ▸ hsum_F₀).trans (Finset.sum_le_sum hterm)
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have hzero : ∑ x ∈ F, (a x * d x o) ^ p = 0 := Finset.sum_eq_zero fun x hx ↦ by
          have hxN : (⟨x, hFN (Finset.mem_insert_of_mem hx)⟩ : N) = oN := Subsingleton.elim _ _
          have hxo : x = o := congrArg (Subtype.val : N → M) hxN
          rw [hxo, hd.self, mul_zero, Real.zero_rpow hd.pos.ne']
        rw [hzero]
        exact Real.rpow_nonneg (hpbN.norm_nonneg _) p
    have hpow := Real.rpow_le_rpow hrhs_nn hpow_le (one_div_pos.mpr hd.pos).le
    rwa [← Real.rpow_mul (hpbN.norm_nonneg _), mul_one_div_cancel hd.pos.ne',
      Real.rpow_one] at hpow
  have hnonempty : {r : ℝ | ∃ (N : Finset M) (hFN : F₀ ⊆ N),
      r = ‖∑ x ∈ F₀.attach, a' x.1 •
        (NormedSpace.LipschitzFreeP.delta (⟨x.1, hFN x.2⟩ : N) :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) ⟨o, hFN hoF₀⟩)‖}.Nonempty :=
    ⟨_, ⟨F₀, Finset.Subset.rfl, rfl⟩⟩
  have hnorm_le : (∑ x ∈ F, (a x * d x o) ^ p) ^ (1 / p) ≤
      ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
        NormedSpace.LipschitzFreeP p d o)‖ := by
    rw [hsum_delta, wlogFinite_finset hd hoF₀ a']
    exact le_csInf hnonempty fun r ⟨N, hFN, hr⟩ ↦ hr ▸ hsub_ge N hFN
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hrhs_nn (1 / p)) hnorm_le hd.pos.le
  rwa [← Real.rpow_mul hrhs_nn, one_div_mul_cancel hd.pos.ne', Real.rpow_one] at hrpow

/-- Root-distance minimality implies unconditional positive-coefficient series convergence
(valid for all `0 < p ≤ 1`). -/
theorem positiveCoef_c_imp_a {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hmin : DistRootMinimalProp d o) :
    PositiveCoefSeriesProp p d o := by
  intro a ha_nn ha_sum
  have hY := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  have ha_abs : Summable (fun x : M ↦ (|a x| * d x o) ^ p) := by
    simpa only [abs_of_nonneg (ha_nn _)] using ha_sum
  obtain ⟨μ, hμ_qsum, hμ_uniq⟩ := existsUnique_hasQuasiSum_of_summable hd ha_abs
  have htend_norm : Filter.Tendsto (fun F : Finset M ↦ ‖∑ x ∈ F, a x •
      (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ ^ p)
      Filter.atTop (𝓝 (‖μ‖ ^ p)) := tendsto_norm_rpow_of_hasQuasiSum hY hμ_qsum
  have htend_sum : Filter.Tendsto (fun F : Finset M ↦ ∑ x ∈ F, (a x * d x o) ^ p)
      Filter.atTop (𝓝 (∑' x : M, (a x * d x o) ^ p)) := ha_sum.hasSum
  have hnorm_eq_fin : ∀ F : Finset M, ‖∑ x ∈ F, a x •
      (NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o)‖ ^ p =
      ∑ x ∈ F, (a x * d x o) ^ p :=
    fun F ↦ positiveCoef_finset hd hmin F a fun x _ ↦ ha_nn x
  have hnorm_eq : ‖μ‖ ^ p = ∑' x : M, (a x * d x o) ^ p :=
    tendsto_nhds_unique (htend_norm.congr fun F ↦ hnorm_eq_fin F) htend_sum
  exact ⟨μ, ⟨hμ_qsum, hnorm_eq⟩, fun ν ⟨hν, _⟩ ↦ hμ_uniq ν hν⟩

/-- Unconditional positive-coefficient series convergence implies two-point positive-coefficient
additivity (valid for all `0 < p ≤ 1`). -/
theorem positiveCoef_a_imp_b {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (ha : PositiveCoefSeriesProp p d o) :
    TwoPositiveCoefProp p d o := by
  classical
  have hY := NormedSpace.LipschitzFreeP.isPBanachSpace (o := o) hd
  intro α hα x y hx hy hxy
  let a : M → ℝ := fun z ↦ if z = x then 1 else if z = y then α else 0
  have ha_nn : ∀ z, 0 ≤ a z := fun z ↦ by dsimp only [a]; split_ifs <;> linarith
  have hsupp : ∀ z ∉ ({x, y} : Finset M), (a z * d z o) ^ p = 0 := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    simp [a, hz.1, hz.2, Real.zero_rpow hd.pos.ne']
  have ha_sum : Summable (fun z : M ↦ (a z * d z o) ^ p) :=
    summable_of_ne_finset_zero hsupp
  have htsum : ∑' z : M, (a z * d z o) ^ p = d x o ^ p + α ^ p * d y o ^ p := by
    rw [tsum_eq_sum hsupp, Finset.sum_pair hxy]
    simp [a, hxy.symm, one_mul, Real.mul_rpow hα (hd.nonneg y o)]
  let μ₀ : NormedSpace.LipschitzFreeP p d o :=
    NormedSpace.LipschitzFreeP.delta x + α • NormedSpace.LipschitzFreeP.delta y
  have hqsum₀ : HasQuasiSum (fun z : M ↦ a z • (NormedSpace.LipschitzFreeP.delta z :
      NormedSpace.LipschitzFreeP p d o)) μ₀ := by
    rw [hasQuasiSum_iff, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.mem_atTop ({x, y} : Finset M)] with F hF
    have hFeq : ∑ z ∈ F, a z • (NormedSpace.LipschitzFreeP.delta z :
        NormedSpace.LipschitzFreeP p d o) = μ₀ := by
      rw [← Finset.sum_subset hF fun z _ hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [a, hz.1, hz.2], Finset.sum_pair hxy]
      simp [a, hxy.symm, μ₀]
    rw [hFeq, sub_self, hY.norm_zero, dist_self]
    exact hε
  obtain ⟨μ, ⟨hμ_qsum, hμ_norm⟩, _⟩ := ha a ha_nn ha_sum
  change ‖μ₀‖ ^ p = d x o ^ p + α ^ p * d y o ^ p
  rw [hasQuasiSum_unique hY hqsum₀ hμ_qsum, hμ_norm, htsum]

/-- Two-point positive-coefficient additivity implies root-distance minimality (`0 < p < 1`). -/
theorem positiveCoef_b_imp_c {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) (hb : TwoPositiveCoefProp p d o) :
    DistRootMinimalProp d o := by
  intro x hx y hyx
  by_contra hlt
  push Not at hlt
  have hyo : y ≠ o := fun h ↦ by subst h; exact lt_irrefl _ hlt
  have hdy_pos : 0 < d y o := hd.pos_of_ne hyo
  have hdyp_pos : 0 < d y o ^ p := Real.rpow_pos_of_pos hdy_pos p
  have hnum_pos : 0 < d x o ^ p - d x y ^ p :=
    sub_pos.mpr (Real.rpow_lt_rpow (hd.nonneg x y) hlt hd.pos)
  let δ : ℝ := (d x o ^ p - d x y ^ p) / d y o ^ p
  have hδ_pos : 0 < δ := div_pos hnum_pos hdyp_pos
  have htend := tendsto_one_add_rpow_sub_rpow_atTop hd.pos hp1
  obtain ⟨α, hα_pos, hα_lt⟩ :=
    ((Filter.eventually_gt_atTop (0 : ℝ)).and
      (Metric.tendsto_nhds.mp htend δ hδ_pos)).exists
  have hpow_diff : (1 + α) ^ p - α ^ p < δ := by
    have hdiff_nn : 0 ≤ (1 + α) ^ p - α ^ p :=
      sub_nonneg.mpr (Real.rpow_le_rpow hα_pos.le (by linarith) hd.pos.le)
    simpa only [Real.dist_0_eq_abs, abs_of_nonneg hdiff_nn] using hα_lt
  have hstrict : (1 + α) ^ p * d y o ^ p + d x y ^ p < d x o ^ p + α ^ p * d y o ^ p := by
    have hmul := (lt_div_iff₀ hdyp_pos).mp hpow_diff
    linarith
  let N : Set M := {o, x, y}
  let oN : N := ⟨o, Set.mem_insert o {x, y}⟩
  let xN : N := ⟨x, Set.mem_insert_of_mem o (Set.mem_insert x {y})⟩
  let yN : N := ⟨y, Set.mem_insert_of_mem o (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  let ι : NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN →ₗ[ℝ]
      NormedSpace.LipschitzFreeP p d o :=
    NormedSpace.LipschitzFreeP.inclusionLinearization hd N (Set.mem_insert o {x, y})
  have himg : ι (NormedSpace.LipschitzFreeP.delta xN + α • NormedSpace.LipschitzFreeP.delta yN) =
      NormedSpace.LipschitzFreeP.delta x + α • NormedSpace.LipschitzFreeP.delta y := by
    dsimp only [ι]
    rw [map_add, map_smul, NormedSpace.LipschitzFreeP.inclusionLinearization_delta,
      NormedSpace.LipschitzFreeP.inclusionLinearization_delta]
  have hnorm_sub : ‖(NormedSpace.LipschitzFreeP.delta x : NormedSpace.LipschitzFreeP p d o) +
      α • (NormedSpace.LipschitzFreeP.delta y : NormedSpace.LipschitzFreeP p d o)‖ ^ p ≤
      ‖(NormedSpace.LipschitzFreeP.delta xN :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN) +
        α • (NormedSpace.LipschitzFreeP.delta yN :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN)‖ ^ p := by
    rw [← himg]
    have hle := NormedSpace.LipschitzFreeP.norm_inclusionLinearization_le hd N
      (Set.mem_insert o {x, y})
      (NormedSpace.LipschitzFreeP.delta xN + α • NormedSpace.LipschitzFreeP.delta yN)
    exact Real.rpow_le_rpow ((NormedSpace.LipschitzFreeP.isPBanachSpace hd).norm_nonneg _)
      hle hd.pos.le
  have htwo := twoPointsFormula_finset hd o x y 1 α
  have hle_third :
      ‖(NormedSpace.LipschitzFreeP.delta xN :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN) +
        α • (NormedSpace.LipschitzFreeP.delta yN :
          NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN)‖ ^ p ≤
        (1 + α) ^ p * d y o ^ p + d x y ^ p := by
    rw [← one_smul ℝ (NormedSpace.LipschitzFreeP.delta xN :
        NormedSpace.LipschitzFreeP p (fun u v : N ↦ d u.1 v.1) oN), htwo]
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans_eq ?_
    simp only [one_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 + α),
      abs_of_nonneg (hd.nonneg y o), abs_of_nonneg (hd.nonneg x y),
      Real.mul_rpow (by linarith : 0 ≤ 1 + α) (hd.nonneg y o)]
  have hcontra := (hnorm_sub.trans hle_third).trans_lt hstrict
  rw [hb α hα_pos.le hx hyo hyx.symm] at hcontra
  exact lt_irrefl _ hcontra

/-- Equivalence between positive-coefficient series `ℓ^p`-isometry and two-point
positive-coefficient additivity (`0 < p < 1`). -/
theorem positiveCoef_a_iff_b {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) :
    PositiveCoefSeriesProp p d o ↔ TwoPositiveCoefProp p d o :=
  ⟨positiveCoef_a_imp_b hd, fun hb ↦ positiveCoef_c_imp_a hd (positiveCoef_b_imp_c hd hp1 hb)⟩

/-- Equivalence between two-point positive-coefficient additivity and root-distance minimality
(`0 < p < 1`). -/
theorem positiveCoef_b_iff_c {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) :
    TwoPositiveCoefProp p d o ↔ DistRootMinimalProp d o :=
  ⟨positiveCoef_b_imp_c hd hp1, fun hc ↦ positiveCoef_a_imp_b hd (positiveCoef_c_imp_a hd hc)⟩

/-- Equivalence between root-distance minimality and positive-coefficient series `ℓ^p`-isometry
(`0 < p < 1`). -/
theorem positiveCoef_c_iff_a {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) :
    DistRootMinimalProp d o ↔ PositiveCoefSeriesProp p d o :=
  ⟨positiveCoef_c_imp_a hd, fun ha ↦ positiveCoef_b_imp_c hd hp1 (positiveCoef_a_imp_b hd ha)⟩

/-- Three-way equivalence (`List.TFAE`) between positive-coefficient series `ℓ^p`-isometry,
two-point positive-coefficient additivity, and root-distance minimality (`0 < p < 1`). -/
theorem positiveCoef_tfae {p : ℝ} {M : Type u} {d : M → M → ℝ} {o : M}
    (hd : Metric.IsPMetric p d) (hp1 : p < 1) :
    List.TFAE
      [PositiveCoefSeriesProp p d o, TwoPositiveCoefProp p d o, DistRootMinimalProp d o] := by
  tfae_have 1 → 2 := positiveCoef_a_imp_b hd
  tfae_have 2 → 3 := positiveCoef_b_imp_c hd hp1
  tfae_have 3 → 1 := positiveCoef_c_imp_a hd
  tfae_finish

end PositiveCoefficients

/-! ### 3. Discrete `0/1` Metric Application (`rem:amenability`, `[AACD, Prop 4.15]`) -/

section DiscreteMetric

/-- The discrete `0/1` metric on a type `M`: `0` on the diagonal and `1` off the diagonal. -/
noncomputable def discreteDist {M : Type u} (x y : M) : ℝ := by
  classical exact if x = y then 0 else 1

theorem discreteDist_def {M : Type u} (x y : M) :
    discreteDist x y = by classical exact if x = y then 0 else 1 := by rfl

@[simp]
theorem discreteDist_self {M : Type u} (x : M) : discreteDist x x = 0 := by
  classical simp [discreteDist_def]

theorem discreteDist_of_ne {M : Type u} {x y : M} (h : x ≠ y) : discreteDist x y = 1 := by
  classical simp [discreteDist_def, h]

theorem discreteDist_eq_ite {M : Type u} [DecidableEq M] (x y : M) :
    discreteDist x y = if x = y then 0 else 1 := by
  by_cases h : x = y
  · simp [h, discreteDist_self]
  · simp [h, discreteDist_of_ne h]

/-- The discrete `0/1` distance is a `p`-metric for every `0 < p ≤ 1`. -/
theorem isPMetric_discreteDist {p : ℝ} {M : Type u} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Metric.IsPMetric p (discreteDist : M → M → ℝ) := by
  refine Metric.isPMetric_iff.mpr
    ⟨hp0, hp1, fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · by_cases h : x = y <;> simp [h, discreteDist_of_ne]
  · by_cases h : x = y
    · simp [h]
    · simp [h, discreteDist_of_ne]
  · by_cases h : x = y
    · subst h; rfl
    · rw [discreteDist_of_ne h, discreteDist_of_ne (Ne.symm h)]
  · by_cases hxz : x = z
    · subst hxz
      rw [discreteDist_self, Real.zero_rpow hp0.ne']
      refine add_nonneg (Real.rpow_nonneg ?_ _) (Real.rpow_nonneg ?_ _)
      · by_cases hxy : x = y <;> simp [hxy, discreteDist_of_ne]
      · by_cases hyx : y = x <;> simp [hyx, discreteDist_of_ne]
    · rw [discreteDist_of_ne hxz, Real.one_rpow]
      by_cases hxy : x = y
      · subst hxy
        rw [discreteDist_self, Real.zero_rpow hp0.ne', discreteDist_of_ne hxz,
          Real.one_rpow, zero_add]
      · have hyz_nn : 0 ≤ discreteDist y z ^ p := Real.rpow_nonneg (by
          by_cases hyz : y = z <;> simp [hyz, discreteDist_of_ne]) p
        rw [discreteDist_of_ne hxy, Real.one_rpow]
        linarith

/-- The discrete `0/1` metric satisfies condition `(c)` (`DistRootMinimalProp`) at any root
`o`. -/
theorem discreteDist_minimal (M : Type u) (o : M) :
    DistRootMinimalProp (discreteDist : M → M → ℝ) o := by
  intro x hx y hyx
  rw [discreteDist_of_ne hx, discreteDist_of_ne hyx.symm]

/-- Positive-coefficient norm formula on `(M, discreteDist, o)` for finite sums:
`‖∑ x ∈ F, a x • δ(x)‖ ^ p = ∑ x ∈ F.erase o, (a x) ^ p` whenever `∀ x ∈ F, 0 ≤ a x`. -/
theorem discreteMetric_positiveCoef_norm {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {M : Type u} [DecidableEq M] (o : M) (F : Finset M) {a : M → ℝ}
    (ha : ∀ x ∈ F, 0 ≤ a x) :
    ‖∑ x ∈ F, a x • (NormedSpace.LipschitzFreeP.delta x :
      NormedSpace.LipschitzFreeP p discreteDist o)‖ ^ p = ∑ x ∈ F.erase o, (a x) ^ p := by
  have hd := isPMetric_discreteDist (M := M) hp0 hp1
  rw [positiveCoef_finset hd (discreteDist_minimal M o) F a ha]
  by_cases ho : o ∈ F
  · rw [← Finset.add_sum_erase F _ ho, discreteDist_self, mul_zero,
      Real.zero_rpow hp0.ne', zero_add]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [discreteDist_of_ne (Finset.mem_erase.mp hx).1, mul_one]
  · rw [Finset.erase_eq_of_notMem ho]
    exact Finset.sum_congr rfl fun x hx ↦ by
      have hxo : x ≠ o := fun h ↦ ho (h ▸ hx)
      rw [discreteDist_of_ne hxo, mul_one]

/-- `deltaSum` norm formula on a finite space `(M, discreteDist, o)` for nonnegative
coefficients. -/
theorem discreteMetric_deltaSum_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {M : Type u} [Finite M] (o : M) {a : M → ℝ} (ha : ∀ x ≠ o, 0 ≤ a x) :
    ‖deltaSum p (discreteDist : M → M → ℝ) o a‖ ^ p = ∑ᶠ x ∈ ({o}ᶜ : Set M), (a x) ^ p := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  rw [deltaSum_eq_sum_erase,
    discreteMetric_positiveCoef_norm hp0 hp1 o _ (fun x hx ↦ ha x (Finset.mem_erase.mp hx).1),
    Finset.erase_idem, ← finsum_mem_coe_finset]
  congr 1; ext x; simp

/-- For `d ≥ 2`, `Fin (d + 1)` with basepoint `0` satisfies
`Nontrivial {x : Fin (d + 1) // x ≠ 0}`. -/
theorem nontrivial_ne_fin_succ {d : ℕ} (hd2 : 2 ≤ d) :
    Nontrivial {x : Fin (d + 1) // x ≠ 0} := by
  refine ⟨⟨⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩, ⟨⟨2, by omega⟩, by simp [Fin.ext_iff]⟩, ?_⟩⟩
  intro h
  have hv := congrArg (fun u : {x : Fin (d + 1) // x ≠ 0} ↦ u.1.val) h
  norm_num at hv

/-- For `d ≥ 2`, `3 ≤ Nat.card (Fin (d + 1))`. -/
theorem three_le_card_fin_succ {d : ℕ} (hd2 : 2 ≤ d) : 3 ≤ Nat.card (Fin (d + 1)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega

/-- Specialization on `Fin (d + 1)` with discrete `0/1` metric: for `a : Fin d → ℝ` with
`∀ i, 0 ≤ a i`, `‖∑ i : Fin d, a i • δ(i.succ)‖ ^ p = ∑ i : Fin d, a i ^ p`. -/
theorem discreteMetric_positiveCoef_fin {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i : Fin d, 0 ≤ a i) :
    ‖∑ i : Fin d, a i • (NormedSpace.LipschitzFreeP.delta i.succ :
      NormedSpace.LipschitzFreeP p discreteDist (0 : Fin (d + 1)))‖ ^ p =
      ∑ i : Fin d, (a i) ^ p := by
  let a' : Fin (d + 1) → ℝ := Fin.cons 0 a
  have hsum_delta : ∑ i : Fin d, a i • (NormedSpace.LipschitzFreeP.delta i.succ :
      NormedSpace.LipschitzFreeP p discreteDist (0 : Fin (d + 1))) =
      ∑ x : Fin (d + 1), a' x • (NormedSpace.LipschitzFreeP.delta x :
        NormedSpace.LipschitzFreeP p discreteDist (0 : Fin (d + 1))) := by
    rw [Fin.sum_univ_succ]; simp [a']
  have herase : (Finset.univ : Finset (Fin (d + 1))).erase 0 =
      Finset.univ.image (Fin.succ : Fin d → Fin (d + 1)) := by
    ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ Fin.cases (fun h ↦ absurd rfl h) (fun i _ ↦ ⟨i, rfl⟩) x hx,
      by rintro ⟨i, rfl⟩; exact Fin.succ_ne_zero i⟩
  have hsum_rhs : ∑ x ∈ (Finset.univ : Finset (Fin (d + 1))).erase 0, (a' x) ^ p =
      ∑ i : Fin d, (a i) ^ p := by
    rw [herase, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    simp [a']
  rw [hsum_delta, discreteMetric_positiveCoef_norm hp0 hp1 0 Finset.univ (fun x _ ↦
    Fin.cases le_rfl ha x), hsum_rhs]

/-- Two-point specialization on `Fin (d + 1)` with discrete `0/1` metric:
`‖δ(i.succ) + α δ(j.succ)‖ ^ p = 1 + α ^ p` for `α ≥ 0` and `i ≠ j`. -/
theorem discreteMetric_twoPositiveCoef_fin {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {d : ℕ} (α : ℝ) (hα : 0 ≤ α) {i j : Fin d} (hij : i ≠ j) :
    ‖(NormedSpace.LipschitzFreeP.delta i.succ :
        NormedSpace.LipschitzFreeP p discreteDist (0 : Fin (d + 1))) +
      α • (NormedSpace.LipschitzFreeP.delta j.succ :
        NormedSpace.LipschitzFreeP p discreteDist (0 : Fin (d + 1)))‖ ^ p = 1 + α ^ p := by
  have hd := isPMetric_discreteDist (M := Fin (d + 1)) hp0 hp1.le
  have hb := positiveCoef_a_imp_b (o := (0 : Fin (d + 1))) hd
    (positiveCoef_c_imp_a (o := (0 : Fin (d + 1))) hd (discreteDist_minimal (Fin (d + 1)) 0))
  have heq := hb α hα (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
    (fun h ↦ hij (Fin.succ_injective _ h))
  rwa [discreteDist_of_ne (Fin.succ_ne_zero i), discreteDist_of_ne (Fin.succ_ne_zero j),
    Real.one_rpow, mul_one] at heq

/-- Combined positive-coefficient properties on `(Fin (d + 1), discreteDist, 0)` for `0 < p < 1`.
-/
theorem discreteMetric_fin_positiveCoef_properties {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) :
    PositiveCoefSeriesProp p (discreteDist : Fin (d + 1) → Fin (d + 1) → ℝ) 0 ∧
    TwoPositiveCoefProp p (discreteDist : Fin (d + 1) → Fin (d + 1) → ℝ) 0 ∧
    DistRootMinimalProp (discreteDist : Fin (d + 1) → Fin (d + 1) → ℝ) 0 := by
  have hd := isPMetric_discreteDist (M := Fin (d + 1)) hp0 hp1.le
  have hmin := discreteDist_minimal (Fin (d + 1)) 0
  exact ⟨positiveCoef_c_imp_a hd hmin,
    positiveCoef_a_imp_b hd (positiveCoef_c_imp_a hd hmin), hmin⟩

end DiscreteMetric

end Papers.arxiv_2311_02920
