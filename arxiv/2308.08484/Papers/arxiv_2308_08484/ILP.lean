module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wetzels, Markus Anders, Christoph
   Garth, "Taming Horizontal Instability in Merge Trees: On the Computation of a Comprehensive
   Deformation-based Edit Distance", arXiv:2308.08484, https://arxiv.org/abs/2308.08484.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08484.RawMapping
public import Papers.arxiv_2308_08484.Reencoding
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Papers.arxiv_2308_08484.RawMappingNorm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Integer Linear Program and Symmetry Reductions

Formalizes the Section 2 binary integer linear programming (ILP) model and leaf/root symmetry
reductions of Wetzels, Anders, and Garth (`arXiv:2308.08484`, `main.tex:535-586, 619-636`).

Unlike semantic mapping formulations carrying `ValidSubset` preconditions, `DeformationILP` uses
pure `{0, 1}`-bounded integer (`ℤ`) variables and explicit linear inequality constraints
(`≤`, `=`, `≥`), extracting an unvalidated `RawMapping` (`DeformationILP.toRawMapping`) whose
normalization (`RawMapping.exists_deformationMapping_le`) establishes exact equivalence with
`mapDist` and `editDist`.

## Main definitions

* `DeformationILP`: feasible `{0, 1}` integer linear program assignment (`mapVar`, `delVar₁/₂`,
  `subDelVar₁/₂`, `activeGeOne₁/₂`, `activeGeTwo₁/₂`, `prunedVar₁/₂`, `parentVar₁/₂`,
  linearized conjunction `pmVar`) and its linear objective `DeformationILP.objective`
  (`main.tex:535-586`).
* `DeformationILP.ofRawMapping`, `DeformationILP.ofMapping`: canonical ILP embeddings.
* `DeformationILP.toRawMapping`: extraction of the underlying unvalidated `RawMapping`.

## Main results

* `mapDist_eq_sInf_ilpObjective`, `editDist_eq_sInf_ilpObjective`: the minimum ILP objective
  equals `mapDist T₁ T₂` and `editDist T₁ T₂`.
* `leaf_symmetry_of_mapping`, `leaf_extension_cost_le`, `root_symmetry_of_mapping`: soundness of
  the leaf and root symmetry reductions (`main.tex:619-636`).
-/

public section

namespace Papers.arxiv_2308_08484

open RootedTree EdgeMergeTree

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-! ### Binary `{0, 1}` linear integer program (`main.tex:535-586`) -/

/-- A feasible binary integer linear program (ILP) solution for the deformation-based edit distance
between `T₁` and `T₂` (`main.tex:535-586`), formulated solely with `{0, 1}`-bounded `ℤ` variables
and explicit linear equality/inequality constraints. -/
structure DeformationILP
    (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) where
  /-- Mapping indicator `m_{u,v} ∈ {0, 1}` (`main.tex:568`). -/
  mapVar : V → W → ℤ
  /-- Deletion indicator `d_u ∈ {0, 1}` on `T₁` (`main.tex:535`). -/
  delVar₁ : V → ℤ
  /-- Subtree-deletion indicator `D_u ∈ {0, 1}` on `T₁` (`main.tex:537`). -/
  subDelVar₁ : V → ℤ
  /-- Auxiliary indicator `a₁_u ∈ {0, 1}` for `∑ (1 - D_c) ≥ 1` on `T₁`. -/
  activeGeOne₁ : V → ℤ
  /-- Auxiliary indicator `a₂_u ∈ {0, 1}` for `∑ (1 - D_c) ≥ 2` on `T₁`. -/
  activeGeTwo₁ : V → ℤ
  /-- Pruning indicator `p_u ∈ {0, 1}` on `T₁` (`main.tex:549`). -/
  prunedVar₁ : V → ℤ
  /-- Imaginary-parent indicator `P_{u,v} ∈ {0, 1}` on `T₁` (`main.tex:554-555`). -/
  parentVar₁ : V → V → ℤ
  /-- Deletion indicator `d_v ∈ {0, 1}` on `T₂`. -/
  delVar₂ : W → ℤ
  /-- Subtree-deletion indicator `D_v ∈ {0, 1}` on `T₂`. -/
  subDelVar₂ : W → ℤ
  /-- Auxiliary indicator `a₁_v ∈ {0, 1}` for `∑ (1 - D_c) ≥ 1` on `T₂`. -/
  activeGeOne₂ : W → ℤ
  /-- Auxiliary indicator `a₂_v ∈ {0, 1}` for `∑ (1 - D_c) ≥ 2` on `T₂`. -/
  activeGeTwo₂ : W → ℤ
  /-- Pruning indicator `p_v ∈ {0, 1}` on `T₂`. -/
  prunedVar₂ : W → ℤ
  /-- Imaginary-parent indicator `P_{u,v} ∈ {0, 1}` on `T₂`. -/
  parentVar₂ : W → W → ℤ
  /-- Linearized path-matching product `M_{u₁,v₁,u₂,v₂} = m_{v₁,v₂} · P₁_{u₁,v₁} · P₂_{u₂,v₂}`
  (`main.tex:580`). -/
  pmVar : V → V → W → W → ℤ
  /-- `{0, 1}` integrality bounds on `mapVar`. -/
  mapVar_bounds : ∀ u v, 0 ≤ mapVar u v ∧ mapVar u v ≤ 1
  /-- `{0, 1}` integrality bounds on `delVar₁`. -/
  delVar₁_bounds : ∀ u, 0 ≤ delVar₁ u ∧ delVar₁ u ≤ 1
  /-- `{0, 1}` integrality bounds on `subDelVar₁`. -/
  subDelVar₁_bounds : ∀ u, 0 ≤ subDelVar₁ u ∧ subDelVar₁ u ≤ 1
  /-- `{0, 1}` integrality bounds on `activeGeOne₁`. -/
  activeGeOne₁_bounds : ∀ u, 0 ≤ activeGeOne₁ u ∧ activeGeOne₁ u ≤ 1
  /-- `{0, 1}` integrality bounds on `activeGeTwo₁`. -/
  activeGeTwo₁_bounds : ∀ u, 0 ≤ activeGeTwo₁ u ∧ activeGeTwo₁ u ≤ 1
  /-- `{0, 1}` integrality bounds on `prunedVar₁`. -/
  prunedVar₁_bounds : ∀ u, 0 ≤ prunedVar₁ u ∧ prunedVar₁ u ≤ 1
  /-- `{0, 1}` integrality bounds on `parentVar₁`. -/
  parentVar₁_bounds : ∀ u v, 0 ≤ parentVar₁ u v ∧ parentVar₁ u v ≤ 1
  /-- `{0, 1}` integrality bounds on `delVar₂`. -/
  delVar₂_bounds : ∀ v, 0 ≤ delVar₂ v ∧ delVar₂ v ≤ 1
  /-- `{0, 1}` integrality bounds on `subDelVar₂`. -/
  subDelVar₂_bounds : ∀ v, 0 ≤ subDelVar₂ v ∧ subDelVar₂ v ≤ 1
  /-- `{0, 1}` integrality bounds on `activeGeOne₂`. -/
  activeGeOne₂_bounds : ∀ v, 0 ≤ activeGeOne₂ v ∧ activeGeOne₂ v ≤ 1
  /-- `{0, 1}` integrality bounds on `activeGeTwo₂`. -/
  activeGeTwo₂_bounds : ∀ v, 0 ≤ activeGeTwo₂ v ∧ activeGeTwo₂ v ≤ 1
  /-- `{0, 1}` integrality bounds on `prunedVar₂`. -/
  prunedVar₂_bounds : ∀ v, 0 ≤ prunedVar₂ v ∧ prunedVar₂ v ≤ 1
  /-- `{0, 1}` integrality bounds on `parentVar₂`. -/
  parentVar₂_bounds : ∀ u v, 0 ≤ parentVar₂ u v ∧ parentVar₂ u v ≤ 1
  /-- `{0, 1}` integrality bounds on `pmVar`. -/
  pmVar_bounds : ∀ u₁ v₁ u₂ v₂, 0 ≤ pmVar u₁ v₁ u₂ v₂ ∧ pmVar u₁ v₁ u₂ v₂ ≤ 1
  /-- One-to-one row constraint (`main.tex:571`): `∑_{v ∈ V(T₂)} m_{u,v} ≤ 1`. -/
  map_row_le_one : ∀ u ∈ T₁.verts, ∑ v ∈ T₂.verts, mapVar u v ≤ 1
  /-- One-to-one column constraint (`main.tex:571`): `∑_{u ∈ V(T₁)} m_{u,v} ≤ 1`. -/
  map_col_le_one : ∀ v ∈ T₂.verts, ∑ u ∈ T₁.verts, mapVar u v ≤ 1
  /-- Ancestor-preservation inequality (`main.tex:572`): `m_{u,v} + m_{x,y} ≤ 1` for
  ancestor-incompatible pairs. -/
  map_anc_incompat : ∀ u ∈ T₁.verts, ∀ x ∈ T₁.verts, ∀ v ∈ T₂.verts, ∀ y ∈ T₂.verts,
    ¬ (T₁.IsAncestor u x ↔ T₂.IsAncestor v y) → mapVar u v + mapVar x y ≤ 1
  /-- Root-to-root matching (`main.tex:631-635`). -/
  map_root : mapVar T₁.root T₂.root = 1
  /-- Linear deletion definition on `T₁`: `d_u = 1 - ∑_{v ∈ V(T₂)} m_{u,v}`. -/
  del₁_eq : ∀ u ∈ T₁.verts, delVar₁ u = 1 - ∑ v ∈ T₂.verts, mapVar u v
  /-- Linear deletion definition on `T₂`: `d_v = 1 - ∑_{u ∈ V(T₁)} m_{u,v}`. -/
  del₂_eq : ∀ v ∈ T₂.verts, delVar₂ v = 1 - ∑ u ∈ T₁.verts, mapVar u v
  /-- Subtree-deletion upper bound on `T₁`: `|desc(u)| · D_u ≤ ∑_{x ∈ desc(u)} d_x`. -/
  subDel₁_ub : ∀ u ∈ T₁.verts,
    ((T₁.descendants u).card : ℤ) * subDelVar₁ u ≤ ∑ x ∈ T₁.descendants u, delVar₁ x
  /-- Subtree-deletion lower bound on `T₁`: `∑_{x ∈ desc(u)} d_x - |desc(u)| + 1 ≤ D_u`. -/
  subDel₁_lb : ∀ u ∈ T₁.verts,
    (∑ x ∈ T₁.descendants u, delVar₁ x) - ((T₁.descendants u).card : ℤ) + 1 ≤ subDelVar₁ u
  /-- Subtree-deletion upper bound on `T₂`. -/
  subDel₂_ub : ∀ v ∈ T₂.verts,
    ((T₂.descendants v).card : ℤ) * subDelVar₂ v ≤ ∑ y ∈ T₂.descendants v, delVar₂ y
  /-- Subtree-deletion lower bound on `T₂`. -/
  subDel₂_lb : ∀ v ∈ T₂.verts,
    (∑ y ∈ T₂.descendants v, delVar₂ y) - ((T₂.descendants v).card : ℤ) + 1 ≤ subDelVar₂ v
  /-- Active-children `≥ 1` upper bound on `T₁`. -/
  activeGeOne₁_ub : ∀ u ∈ T₁.verts,
    activeGeOne₁ u ≤ ∑ c ∈ T₁.children u, (1 - subDelVar₁ c)
  /-- Active-children `≥ 1` lower bound on `T₁`. -/
  activeGeOne₁_lb : ∀ u ∈ T₁.verts,
    ∑ c ∈ T₁.children u, (1 - subDelVar₁ c) ≤ ((T₁.children u).card : ℤ) * activeGeOne₁ u
  /-- Active-children `≥ 2` upper bound on `T₁`. -/
  activeGeTwo₁_ub : ∀ u ∈ T₁.verts,
    2 * activeGeTwo₁ u ≤ ∑ c ∈ T₁.children u, (1 - subDelVar₁ c)
  /-- Active-children `≥ 2` lower bound on `T₁`. -/
  activeGeTwo₁_lb : ∀ u ∈ T₁.verts,
    (∑ c ∈ T₁.children u, (1 - subDelVar₁ c)) - 1 ≤ ((T₁.children u).card : ℤ) * activeGeTwo₁ u
  /-- Pruning upper bound `p_u ≤ d_u` on `T₁`. -/
  pruned₁_le_del : ∀ u ∈ T₁.verts, prunedVar₁ u ≤ delVar₁ u
  /-- Pruning upper bound `p_u ≤ a₁_u` on `T₁`. -/
  pruned₁_le_geOne : ∀ u ∈ T₁.verts, prunedVar₁ u ≤ activeGeOne₁ u
  /-- Pruning upper bound `p_u ≤ 1 - a₂_u` on `T₁`. -/
  pruned₁_le_notGeTwo : ∀ u ∈ T₁.verts, prunedVar₁ u ≤ 1 - activeGeTwo₁ u
  /-- Pruning lower bound `d_u + a₁_u + (1 - a₂_u) - 2 ≤ p_u` on `T₁`. -/
  pruned₁_ge : ∀ u ∈ T₁.verts,
    delVar₁ u + activeGeOne₁ u + (1 - activeGeTwo₁ u) - 2 ≤ prunedVar₁ u
  /-- Active-children `≥ 1` upper bound on `T₂`. -/
  activeGeOne₂_ub : ∀ v ∈ T₂.verts,
    activeGeOne₂ v ≤ ∑ c ∈ T₂.children v, (1 - subDelVar₂ c)
  /-- Active-children `≥ 1` lower bound on `T₂`. -/
  activeGeOne₂_lb : ∀ v ∈ T₂.verts,
    ∑ c ∈ T₂.children v, (1 - subDelVar₂ c) ≤ ((T₂.children v).card : ℤ) * activeGeOne₂ v
  /-- Active-children `≥ 2` upper bound on `T₂`. -/
  activeGeTwo₂_ub : ∀ v ∈ T₂.verts,
    2 * activeGeTwo₂ v ≤ ∑ c ∈ T₂.children v, (1 - subDelVar₂ c)
  /-- Active-children `≥ 2` lower bound on `T₂`. -/
  activeGeTwo₂_lb : ∀ v ∈ T₂.verts,
    (∑ c ∈ T₂.children v, (1 - subDelVar₂ c)) - 1 ≤ ((T₂.children v).card : ℤ) * activeGeTwo₂ v
  /-- Pruning upper bound `p_v ≤ d_v` on `T₂`. -/
  pruned₂_le_del : ∀ v ∈ T₂.verts, prunedVar₂ v ≤ delVar₂ v
  /-- Pruning upper bound `p_v ≤ a₁_v` on `T₂`. -/
  pruned₂_le_geOne : ∀ v ∈ T₂.verts, prunedVar₂ v ≤ activeGeOne₂ v
  /-- Pruning upper bound `p_v ≤ 1 - a₂_v` on `T₂`. -/
  pruned₂_le_notGeTwo : ∀ v ∈ T₂.verts, prunedVar₂ v ≤ 1 - activeGeTwo₂ v
  /-- Pruning lower bound `d_v + a₁_v + (1 - a₂_v) - 2 ≤ p_v` on `T₂`. -/
  pruned₂_ge : ∀ v ∈ T₂.verts,
    delVar₂ v + activeGeOne₂ v + (1 - activeGeTwo₂ v) - 2 ≤ prunedVar₂ v
  /-- Imaginary parent vanishes unless `u < v` on `T₁`. -/
  parent₁_nonAnc : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts,
    ¬ T₁.IsStrictAncestor u v → parentVar₁ u v = 0
  /-- Imaginary parent requires `v` not deleted on `T₁`: `P_{u,v} ≤ 1 - d_v`. -/
  parent₁_le_kept : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts, parentVar₁ u v ≤ 1 - delVar₁ v
  /-- Imaginary parent requires `u` not pruned on `T₁`: `P_{u,v} ≤ 1 - p_u`. -/
  parent₁_le_notPruned : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts, parentVar₁ u v ≤ 1 - prunedVar₁ u
  /-- Imaginary parent requires intermediate nodes `u < w < v` pruned on `T₁`. -/
  parent₁_le_mid : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts, ∀ w ∈ T₁.verts,
    T₁.IsStrictAncestor u w → T₁.IsStrictAncestor w v → parentVar₁ u v ≤ prunedVar₁ w
  /-- Imaginary parent lower bound when all conditions hold on `T₁`. -/
  parent₁_ge : ∀ u ∈ T₁.verts, ∀ v ∈ T₁.verts, T₁.IsStrictAncestor u v →
    (1 - delVar₁ v) + (1 - prunedVar₁ u) +
      (∑ w ∈ T₁.verts.filter (fun w ↦ T₁.IsStrictAncestor u w ∧ T₁.IsStrictAncestor w v),
        prunedVar₁ w) -
      ((T₁.verts.filter (fun w ↦ T₁.IsStrictAncestor u w ∧ T₁.IsStrictAncestor w v)).card : ℤ) -
      1 ≤ parentVar₁ u v
  /-- Imaginary parent vanishes unless `u < v` on `T₂`. -/
  parent₂_nonAnc : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts,
    ¬ T₂.IsStrictAncestor u v → parentVar₂ u v = 0
  /-- Imaginary parent requires `v` not deleted on `T₂`. -/
  parent₂_le_kept : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts, parentVar₂ u v ≤ 1 - delVar₂ v
  /-- Imaginary parent requires `u` not pruned on `T₂`. -/
  parent₂_le_notPruned : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts, parentVar₂ u v ≤ 1 - prunedVar₂ u
  /-- Imaginary parent requires intermediate nodes `u < w < v` pruned on `T₂`. -/
  parent₂_le_mid : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts, ∀ w ∈ T₂.verts,
    T₂.IsStrictAncestor u w → T₂.IsStrictAncestor w v → parentVar₂ u v ≤ prunedVar₂ w
  /-- Imaginary parent lower bound when all conditions hold on `T₂`. -/
  parent₂_ge : ∀ u ∈ T₂.verts, ∀ v ∈ T₂.verts, T₂.IsStrictAncestor u v →
    (1 - delVar₂ v) + (1 - prunedVar₂ u) +
      (∑ w ∈ T₂.verts.filter (fun w ↦ T₂.IsStrictAncestor u w ∧ T₂.IsStrictAncestor w v),
        prunedVar₂ w) -
      ((T₂.verts.filter (fun w ↦ T₂.IsStrictAncestor u w ∧ T₂.IsStrictAncestor w v)).card : ℤ) -
      1 ≤ parentVar₂ u v
  /-- Linearization `M_{u₁,v₁,u₂,v₂} ≤ m_{v₁,v₂}` (`main.tex:580`). -/
  pm_le_map : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts, ∀ u₂ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
    pmVar u₁ v₁ u₂ v₂ ≤ mapVar v₁ v₂
  /-- Linearization `M_{u₁,v₁,u₂,v₂} ≤ P₁_{u₁,v₁}`. -/
  pm_le_par₁ : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts, ∀ u₂ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
    pmVar u₁ v₁ u₂ v₂ ≤ parentVar₁ u₁ v₁
  /-- Linearization `M_{u₁,v₁,u₂,v₂} ≤ P₂_{u₂,v₂}`. -/
  pm_le_par₂ : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts, ∀ u₂ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
    pmVar u₁ v₁ u₂ v₂ ≤ parentVar₂ u₂ v₂
  /-- Linearization `m_{v₁,v₂} + P₁_{u₁,v₁} + P₂_{u₂,v₂} - 2 ≤ M_{u₁,v₁,u₂,v₂}`. -/
  pm_ge : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts, ∀ u₂ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
    mapVar v₁ v₂ + parentVar₁ u₁ v₁ + parentVar₂ u₂ v₂ - 2 ≤ pmVar u₁ v₁ u₂ v₂

namespace DeformationILP

/-- Linearized ILP objective function (`main.tex:561-563, 578-581`). -/
def objective {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W} (S : DeformationILP T₁ T₂) : ℝ :=
  T₁.totalPersistence + T₂.totalPersistence +
    ∑ u₁ ∈ T₁.verts, ∑ v₁ ∈ T₁.verts, ∑ u₂ ∈ T₂.verts, ∑ v₂ ∈ T₂.verts,
      (S.pmVar u₁ v₁ u₂ v₂ : ℝ) *
        (|T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂| -
          T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂)

private theorem sum_ind_eq_card_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (∑ x ∈ s, (if P x then (1 : ℤ) else 0)) = ((s.filter P).card : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    by_cases h : P a
    · simp [h, Finset.mem_filter, ha, ih]; omega
    · simp [h, ih]

private theorem sum_zero_one_eq_card {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1) :
    (∑ x ∈ s, f x) = (s.card : ℤ) := by
  rw [Finset.sum_congr rfl hf]; simp

private theorem sum_zero_one_eq_card_iff {α : Type*} (s : Finset α) (f : α → ℤ)
    (hb : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) :
    (∑ x ∈ s, f x = (s.card : ℤ)) ↔ ∀ x ∈ s, f x = 1 := by
  constructor
  · intro hsum x hx
    by_contra hne
    have hlt : f x < 1 := lt_of_le_of_ne (hb x hx).2 hne
    have hsum_lt : ∑ y ∈ s, f y < ∑ _y ∈ s, (1 : ℤ) :=
      Finset.sum_lt_sum (fun y hy ↦ (hb y hy).2) ⟨x, hx, hlt⟩
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    omega
  · intro hall
    exact sum_zero_one_eq_card s f hall

private theorem sum_binary_le_one_unique {α : Type*} (s : Finset α) (f : α → ℤ)
    (hb : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) (hsum : ∑ x ∈ s, f x ≤ 1)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hfx : f x = 1) (hfy : f y = 1) : x = y := by
  by_contra hne
  have hle : f x + f y ≤ ∑ z ∈ s, f z := Finset.add_le_sum (fun z hz ↦ (hb z hz).1) hx hy hne
  omega

private theorem sum_binary_ge_one_exists {α : Type*} (s : Finset α) (f : α → ℤ)
    (hb : ∀ x ∈ s, 0 ≤ f x ∧ f x ≤ 1) (hpos : 1 ≤ ∑ x ∈ s, f x) :
    ∃ x ∈ s, f x = 1 := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ x ∈ s, f x ≤ 0 := Finset.sum_nonpos fun x hx ↦ by
    have := (hb x hx).1; have := (hb x hx).2; have := hnone x hx; omega
  omega

private theorem sum_children_nonSubDel {T : RootedTree V} (K : Finset V) (u : V) :
    (∑ c ∈ T.children u,
      (1 - (if T.descendants c ∩ K = ∅ then (1 : ℤ) else 0))) =
      ((T.activeChildren K u).card : ℤ) := by
  classical
  have h1 : (∑ c ∈ T.children u,
      (1 - (if T.descendants c ∩ K = ∅ then (1 : ℤ) else 0))) =
      ∑ c ∈ T.children u, (if (T.descendants c ∩ K).Nonempty then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hne : T.descendants c ∩ K = ∅
    · simp [hne]
    · simp [hne, Finset.nonempty_iff_ne_empty.mpr hne]
  rw [h1, sum_ind_eq_card_filter]
  congr 2
  ext ch
  simp [RootedTree.mem_activeChildren]

private theorem parent_ge_helper {U : Type*} [DecidableEq U] (T : EdgeMergeTree U)
    (K : Finset U) (hr : T.root ∈ K) {u v : U} (hu : u ∈ T.verts) (hv : v ∈ T.verts)
    (huv : T.IsStrictAncestor u v) :
    let del : U → ℤ := fun x ↦ if x ∈ K then 0 else 1
    let pr : U → ℤ := fun x ↦ if T.IsPruned K x then 1 else 0
    let par : U → U → ℤ := fun a b ↦
      if b ∈ K ∧ b ≠ T.root ∧ a = T.imaginaryParent K b then 1 else 0
    let I := T.verts.filter fun w ↦ T.IsStrictAncestor u w ∧ T.IsStrictAncestor w v
    (1 - del v) + (1 - pr u) + (∑ w ∈ I, pr w) - (I.card : ℤ) - 1 ≤ par u v := by
  classical
  intro del pr par I
  have hle_I : ∑ w ∈ I, pr w ≤ (I.card : ℤ) := by
    calc ∑ w ∈ I, pr w ≤ ∑ _w ∈ I, (1 : ℤ) :=
          Finset.sum_le_sum fun w _ ↦ by dsimp only [pr]; split_ifs <;> omega
      _ = (I.card : ℤ) := by simp
  have hpar_nn : 0 ≤ par u v := by dsimp only [par]; split_ifs <;> omega
  by_cases hvK : v ∈ K
  · have hdel_v : del v = 0 := by simp [del, hvK]
    by_cases hup : T.IsPruned K u
    · have hpr_u : pr u = 1 := by simp [pr, hup]
      omega
    · have hpr_u : pr u = 0 := by simp [pr, hup]
      by_cases hmid : ∀ w ∈ I, T.IsPruned K w
      · have hvr : v ≠ T.root := by
          rintro rfl; have hd := huv.depth_lt; rw [T.depth_root] at hd; omega
        have him : u = T.imaginaryParent K v :=
          (T.imaginaryParent_eq_iff hr hv hvr).mpr
            ⟨hu, huv, hup, fun w hw huw hwv ↦ hmid w (Finset.mem_filter.mpr ⟨hw, huw, hwv⟩)⟩
        have hpar : par u v = 1 := by simp [par, hvK, hvr, him]
        omega
      · push Not at hmid
        obtain ⟨w, hwI, hwnp⟩ := hmid
        have hlt_I : ∑ z ∈ I, pr z < (I.card : ℤ) := by
          have hlt' : ∑ z ∈ I, pr z < ∑ _z ∈ I, (1 : ℤ) :=
            Finset.sum_lt_sum (fun z _ ↦ by dsimp only [pr]; split_ifs <;> omega)
              ⟨w, hwI, by simp [pr, hwnp]⟩
          simpa using hlt'
        omega
  · have hdel_v : del v = 1 := by simp [del, hvK]
    have hpr_u_nn : 0 ≤ pr u := by dsimp only [pr]; split_ifs <;> omega
    omega

/-- Construct a feasible `DeformationILP` from any `RawMapping`. -/
noncomputable def ofRawMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : DeformationILP T₁ T₂ := by
  classical
  let mapV : V → W → ℤ := fun u v ↦ if u ∈ M.K₁ ∧ M.iso.toFun u = v then 1 else 0
  let del1 : V → ℤ := fun u ↦ if u ∈ M.K₁ then 0 else 1
  let del2 : W → ℤ := fun v ↦ if v ∈ M.K₂ then 0 else 1
  let sdel1 : V → ℤ := fun u ↦ if T₁.descendants u ∩ M.K₁ = ∅ then 1 else 0
  let sdel2 : W → ℤ := fun v ↦ if T₂.descendants v ∩ M.K₂ = ∅ then 1 else 0
  let act1_1 : V → ℤ := fun u ↦ if 1 ≤ (T₁.activeChildren M.K₁ u).card then 1 else 0
  let act2_1 : V → ℤ := fun u ↦ if 2 ≤ (T₁.activeChildren M.K₁ u).card then 1 else 0
  let act1_2 : W → ℤ := fun v ↦ if 1 ≤ (T₂.activeChildren M.K₂ v).card then 1 else 0
  let act2_2 : W → ℤ := fun v ↦ if 2 ≤ (T₂.activeChildren M.K₂ v).card then 1 else 0
  let pr1 : V → ℤ := fun u ↦ if T₁.IsPruned M.K₁ u then 1 else 0
  let pr2 : W → ℤ := fun v ↦ if T₂.IsPruned M.K₂ v then 1 else 0
  let par1 : V → V → ℤ := fun u v ↦
    if v ∈ M.K₁ ∧ v ≠ T₁.root ∧ u = T₁.imaginaryParent M.K₁ v then 1 else 0
  let par2 : W → W → ℤ := fun u v ↦
    if v ∈ M.K₂ ∧ v ≠ T₂.root ∧ u = T₂.imaginaryParent M.K₂ v then 1 else 0
  let pm : V → V → W → W → ℤ := fun u₁ v₁ u₂ v₂ ↦
    if mapV v₁ v₂ = 1 ∧ par1 u₁ v₁ = 1 ∧ par2 u₂ v₂ = 1 then 1 else 0
  have hsum_row : ∀ u ∈ T₁.verts, (∑ v ∈ T₂.verts, mapV u v) = if u ∈ M.K₁ then 1 else 0 := by
    intro u _
    by_cases hu : u ∈ M.K₁
    · simp only [hu, ↓reduceIte]
      have hfuV : M.iso.toFun u ∈ T₂.verts := M.hsub₂ (by
        simpa [restrictRooted_verts] using M.iso.map_mem u (by rw [restrictRooted_verts]; exact hu))
      rw [Finset.sum_eq_single (M.iso.toFun u)]
      · simp [mapV, hu]
      · intro v _ hv; simp [mapV, hv.symm]
      · intro h; exact absurd hfuV h
    · simp only [hu, ↓reduceIte]
      exact Finset.sum_eq_zero fun v _ ↦ by simp [mapV, hu]
  have hsum_col : ∀ v ∈ T₂.verts, (∑ u ∈ T₁.verts, mapV u v) = if v ∈ M.K₂ then 1 else 0 := by
    intro v _
    by_cases hv : v ∈ M.K₂
    · simp only [hv, ↓reduceIte]
      have hguK : M.iso.invFun v ∈ M.K₁ := by
        simpa [restrictRooted_verts] using M.iso.inv_mem v (by rw [restrictRooted_verts]; exact hv)
      have hguV : M.iso.invFun v ∈ T₁.verts := M.hsub₁ hguK
      have hfgu : M.iso.toFun (M.iso.invFun v) = v :=
        M.iso.right_inv v (by rw [restrictRooted_verts]; exact hv)
      rw [Finset.sum_eq_single (M.iso.invFun v)]
      · simp [mapV, hguK, hfgu]
      · intro u _ hu
        by_cases huK : u ∈ M.K₁
        · have hne : M.iso.toFun u ≠ v := fun h ↦ hu (M.iso.injOn
            (by rw [restrictRooted_verts]; exact huK) (by rw [restrictRooted_verts]; exact hguK)
            (h.trans hfgu.symm))
          simp [mapV, hne]
        · simp [mapV, huK]
      · intro h; exact absurd hguV h
    · simp only [hv, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases huK : u ∈ M.K₁
      · have hne : M.iso.toFun u ≠ v := fun h ↦ hv (h ▸ by
          simpa [restrictRooted_verts] using
            M.iso.map_mem u (by rw [restrictRooted_verts]; exact huK))
        simp [mapV, hne]
      · simp [mapV, huK]
  have hanc_iso : ∀ u ∈ M.K₁, ∀ x ∈ M.K₁,
      (T₁.IsAncestor u x ↔ T₂.IsAncestor (M.iso.toFun u) (M.iso.toFun x)) := by
    intro u hu x hx
    have h1 := M.iso.map_isAncestor_iff (by rw [restrictRooted_verts]; exact hu)
      (by rw [restrictRooted_verts]; exact hx)
    have hfu : M.iso.toFun u ∈ M.K₂ := by
      simpa [restrictRooted_verts] using M.iso.map_mem u (by rw [restrictRooted_verts]; exact hu)
    have hfx : M.iso.toFun x ∈ M.K₂ := by
      simpa [restrictRooted_verts] using M.iso.map_mem x (by rw [restrictRooted_verts]; exact hx)
    rw [T₂.restrictRooted_isAncestor_iff M.hsub₂ M.hr₂ hfu hfx,
      T₁.restrictRooted_isAncestor_iff M.hsub₁ M.hr₁ hu hx] at h1
    exact h1.symm
  have hsdel_sub₁ : ∀ u,
      ((T₁.descendants u).card : ℤ) * sdel1 u ≤ ∑ x ∈ T₁.descendants u, del1 x := by
    intro u
    by_cases h : T₁.descendants u ∩ M.K₁ = ∅
    · simp only [sdel1, h, ↓reduceIte, mul_one]
      rw [sum_zero_one_eq_card _ _ fun x hx ↦ by
        have hxK : x ∉ M.K₁ := fun hk ↦
          Finset.notMem_empty x (h ▸ Finset.mem_inter.mpr ⟨hx, hk⟩)
        simp [del1, hxK]]
    · simp only [sdel1, h, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun x _ ↦ by dsimp only [del1]; split_ifs <;> omega
  have hsdel_lb₁ : ∀ u,
      (∑ x ∈ T₁.descendants u, del1 x) - ((T₁.descendants u).card : ℤ) + 1 ≤ sdel1 u := by
    intro u
    by_cases h : T₁.descendants u ∩ M.K₁ = ∅
    · simp only [sdel1, h, ↓reduceIte]
      have hle : ∑ x ∈ T₁.descendants u, del1 x ≤ ((T₁.descendants u).card : ℤ) :=
        (Finset.sum_le_sum fun x _ ↦ show del1 x ≤ (1 : ℤ) by
          dsimp only [del1]; split_ifs <;> omega).trans (by simp)
      omega
    · simp only [sdel1, h, ↓reduceIte]
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hxm := Finset.mem_inter.mp hx
      have hlt : ∑ y ∈ T₁.descendants u, del1 y < ((T₁.descendants u).card : ℤ) := by
        have hlt' : ∑ y ∈ T₁.descendants u, del1 y < ∑ _y ∈ T₁.descendants u, (1 : ℤ) :=
          Finset.sum_lt_sum (fun y _ ↦ by dsimp only [del1]; split_ifs <;> omega)
            ⟨x, hxm.1, by simp [del1, hxm.2]⟩
        simpa using hlt'
      omega
  have hsdel_sub₂ : ∀ v,
      ((T₂.descendants v).card : ℤ) * sdel2 v ≤ ∑ y ∈ T₂.descendants v, del2 y := by
    intro v
    by_cases h : T₂.descendants v ∩ M.K₂ = ∅
    · simp only [sdel2, h, ↓reduceIte, mul_one]
      rw [sum_zero_one_eq_card _ _ fun y hy ↦ by
        have hyK : y ∉ M.K₂ := fun hk ↦
          Finset.notMem_empty y (h ▸ Finset.mem_inter.mpr ⟨hy, hk⟩)
        simp [del2, hyK]]
    · simp only [sdel2, h, ↓reduceIte, mul_zero]
      exact Finset.sum_nonneg fun y _ ↦ by dsimp only [del2]; split_ifs <;> omega
  have hsdel_lb₂ : ∀ v,
      (∑ y ∈ T₂.descendants v, del2 y) - ((T₂.descendants v).card : ℤ) + 1 ≤ sdel2 v := by
    intro v
    by_cases h : T₂.descendants v ∩ M.K₂ = ∅
    · simp only [sdel2, h, ↓reduceIte]
      have hle : ∑ y ∈ T₂.descendants v, del2 y ≤ ((T₂.descendants v).card : ℤ) :=
        (Finset.sum_le_sum fun y _ ↦ show del2 y ≤ (1 : ℤ) by
          dsimp only [del2]; split_ifs <;> omega).trans (by simp)
      omega
    · simp only [sdel2, h, ↓reduceIte]
      obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr h
      have hym := Finset.mem_inter.mp hy
      have hlt : ∑ z ∈ T₂.descendants v, del2 z < ((T₂.descendants v).card : ℤ) := by
        have hlt' : ∑ z ∈ T₂.descendants v, del2 z < ∑ _z ∈ T₂.descendants v, (1 : ℤ) :=
          Finset.sum_lt_sum (fun z _ ↦ by dsimp only [del2]; split_ifs <;> omega)
            ⟨y, hym.1, by simp [del2, hym.2]⟩
        simpa using hlt'
      omega
  have hact_card₁ : ∀ u, (T₁.activeChildren M.K₁ u).card ≤ (T₁.children u).card := fun u ↦
    Finset.card_le_card fun ch hch ↦ (RootedTree.mem_activeChildren.mp hch).1
  have hact_card₂ : ∀ v, (T₂.activeChildren M.K₂ v).card ≤ (T₂.children v).card := fun v ↦
    Finset.card_le_card fun ch hch ↦ (RootedTree.mem_activeChildren.mp hch).1
  exact
    { mapVar := mapV
      delVar₁ := del1
      subDelVar₁ := sdel1
      activeGeOne₁ := act1_1
      activeGeTwo₁ := act2_1
      prunedVar₁ := pr1
      parentVar₁ := par1
      delVar₂ := del2
      subDelVar₂ := sdel2
      activeGeOne₂ := act1_2
      activeGeTwo₂ := act2_2
      prunedVar₂ := pr2
      parentVar₂ := par2
      pmVar := pm
      mapVar_bounds := fun u v ↦ by dsimp only [mapV]; split_ifs <;> omega
      delVar₁_bounds := fun u ↦ by dsimp only [del1]; split_ifs <;> omega
      subDelVar₁_bounds := fun u ↦ by dsimp only [sdel1]; split_ifs <;> omega
      activeGeOne₁_bounds := fun u ↦ by dsimp only [act1_1]; split_ifs <;> omega
      activeGeTwo₁_bounds := fun u ↦ by dsimp only [act2_1]; split_ifs <;> omega
      prunedVar₁_bounds := fun u ↦ by dsimp only [pr1]; split_ifs <;> omega
      parentVar₁_bounds := fun u v ↦ by dsimp only [par1]; split_ifs <;> omega
      delVar₂_bounds := fun v ↦ by dsimp only [del2]; split_ifs <;> omega
      subDelVar₂_bounds := fun v ↦ by dsimp only [sdel2]; split_ifs <;> omega
      activeGeOne₂_bounds := fun v ↦ by dsimp only [act1_2]; split_ifs <;> omega
      activeGeTwo₂_bounds := fun v ↦ by dsimp only [act2_2]; split_ifs <;> omega
      prunedVar₂_bounds := fun v ↦ by dsimp only [pr2]; split_ifs <;> omega
      parentVar₂_bounds := fun u v ↦ by dsimp only [par2]; split_ifs <;> omega
      pmVar_bounds := fun u₁ v₁ u₂ v₂ ↦ by dsimp only [pm]; split_ifs <;> omega
      map_row_le_one := fun u hu ↦ by rw [hsum_row u hu]; split_ifs <;> omega
      map_col_le_one := fun v hv ↦ by rw [hsum_col v hv]; split_ifs <;> omega
      map_anc_incompat := fun u _ x _ v _ y _ hnot ↦ by
        dsimp only [mapV]
        split_ifs with h1 h2
        · exfalso; apply hnot
          rw [← h1.2, ← h2.2]
          exact hanc_iso u h1.1 x h2.1
        · omega
        · omega
        · omega
      map_root := by
        simp only [mapV, M.hr₁, true_and]
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using M.iso.map_root
        simp [hmr]
      del₁_eq := fun u hu ↦ by
        rw [hsum_row u hu]; dsimp only [del1]; split_ifs <;> omega
      del₂_eq := fun v hv ↦ by
        rw [hsum_col v hv]; dsimp only [del2]; split_ifs <;> omega
      subDel₁_ub := fun u _ ↦ hsdel_sub₁ u
      subDel₁_lb := fun u _ ↦ hsdel_lb₁ u
      subDel₂_ub := fun v _ ↦ hsdel_sub₂ v
      subDel₂_lb := fun v _ ↦ hsdel_lb₂ v
      activeGeOne₁_ub := fun u _ ↦ by
        rw [sum_children_nonSubDel M.K₁ u]; dsimp only [act1_1]; split_ifs <;> omega
      activeGeOne₁_lb := fun u _ ↦ by
        rw [sum_children_nonSubDel M.K₁ u]
        have hle := hact_card₁ u
        dsimp only [act1_1]; split_ifs
        · simpa using Int.ofNat_le.mpr hle
        · omega
      activeGeTwo₁_ub := fun u _ ↦ by
        rw [sum_children_nonSubDel M.K₁ u]; dsimp only [act2_1]; split_ifs <;> omega
      activeGeTwo₁_lb := fun u _ ↦ by
        rw [sum_children_nonSubDel M.K₁ u]
        have hle := hact_card₁ u
        dsimp only [act2_1]; split_ifs
        · have : ((T₁.activeChildren M.K₁ u).card : ℤ) ≤ ((T₁.children u).card : ℤ) :=
            Int.ofNat_le.mpr hle
          omega
        · omega
      pruned₁_le_del := fun u _ ↦ by
        dsimp only [pr1, del1]; split_ifs with hp hm
        · exact absurd hm hp.2.1
        · omega
        · omega
        · omega
      pruned₁_le_geOne := fun u _ ↦ by
        dsimp only [pr1, act1_1]
        split_ifs with hp ha
        · omega
        · exfalso; rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card] at hp
          omega
        · omega
        · omega
      pruned₁_le_notGeTwo := fun u _ ↦ by
        dsimp only [pr1, act2_1]
        split_ifs with hp ha
        · exfalso; rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card] at hp
          omega
        · omega
        · omega
        · omega
      pruned₁_ge := fun u hu ↦ by
        dsimp only [pr1, del1, act1_1, act2_1]
        by_cases hp : T₁.IsPruned M.K₁ u
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
          split_ifs <;> omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          by_cases hm : u ∈ M.K₁
          · split_ifs <;> omega
          · by_cases ha1 : 1 ≤ (T₁.activeChildren M.K₁ u).card
            · by_cases ha2 : 2 ≤ (T₁.activeChildren M.K₁ u).card
              · simp [hm, ha1, ha2]
              · exfalso
                apply hp
                rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
                exact ⟨hu, hm, by omega⟩
            · simp [hm, ha1]
              split_ifs <;> omega
      activeGeOne₂_ub := fun v _ ↦ by
        rw [sum_children_nonSubDel M.K₂ v]; dsimp only [act1_2]; split_ifs <;> omega
      activeGeOne₂_lb := fun v _ ↦ by
        rw [sum_children_nonSubDel M.K₂ v]
        have hle := hact_card₂ v
        dsimp only [act1_2]; split_ifs
        · simpa using Int.ofNat_le.mpr hle
        · omega
      activeGeTwo₂_ub := fun v _ ↦ by
        rw [sum_children_nonSubDel M.K₂ v]; dsimp only [act2_2]; split_ifs <;> omega
      activeGeTwo₂_lb := fun v _ ↦ by
        rw [sum_children_nonSubDel M.K₂ v]
        have hle := hact_card₂ v
        dsimp only [act2_2]; split_ifs
        · have : ((T₂.activeChildren M.K₂ v).card : ℤ) ≤ ((T₂.children v).card : ℤ) :=
            Int.ofNat_le.mpr hle
          omega
        · omega
      pruned₂_le_del := fun v _ ↦ by
        dsimp only [pr2, del2]; split_ifs with hp hm
        · exact absurd hm hp.2.1
        · omega
        · omega
        · omega
      pruned₂_le_geOne := fun v _ ↦ by
        dsimp only [pr2, act1_2]
        split_ifs with hp ha
        · omega
        · exfalso; rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card] at hp
          omega
        · omega
        · omega
      pruned₂_le_notGeTwo := fun v _ ↦ by
        dsimp only [pr2, act2_2]
        split_ifs with hp ha
        · exfalso; rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card] at hp
          omega
        · omega
        · omega
        · omega
      pruned₂_ge := fun v hv ↦ by
        dsimp only [pr2, del2, act1_2, act2_2]
        by_cases hp : T₂.IsPruned M.K₂ v
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
          split_ifs <;> omega
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
          by_cases hm : v ∈ M.K₂
          · split_ifs <;> omega
          · by_cases ha1 : 1 ≤ (T₂.activeChildren M.K₂ v).card
            · by_cases ha2 : 2 ≤ (T₂.activeChildren M.K₂ v).card
              · simp [hm, ha1, ha2]
              · exfalso
                apply hp
                rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
                exact ⟨hv, hm, by omega⟩
            · simp [hm, ha1]
              split_ifs <;> omega
      parent₁_nonAnc := fun u _ v hv hnot ↦ by
        dsimp only [par1]; split_ifs with h
        · exfalso
          have hsp := T₁.imaginaryParent_spec M.hr₁ hv h.2.1
          rw [← h.2.2] at hsp
          exact hnot hsp.2.1
        · rfl
      parent₁_le_kept := fun u _ v _ ↦ by
        dsimp only [par1, del1]; split_ifs with h1 h2
        · omega
        · exfalso; exact h2 h1.1
        · omega
        · omega
      parent₁_le_notPruned := fun u _ v hv ↦ by
        dsimp only [par1, pr1]; split_ifs with h1 h2
        · exfalso
          have hsp := T₁.imaginaryParent_spec M.hr₁ hv h1.2.1
          rw [← h1.2.2] at hsp
          exact hsp.2.2.1 h2
        · omega
        · omega
        · omega
      parent₁_le_mid := fun u _ v hv w hw huw hwv ↦ by
        dsimp only [par1, pr1]; split_ifs with h1 h2
        · omega
        · exfalso
          have hsp := T₁.imaginaryParent_spec M.hr₁ hv h1.2.1
          rw [← h1.2.2] at hsp
          exact h2 (hsp.2.2.2 w hw huw hwv)
        · omega
        · omega
      parent₁_ge := fun u hu v hv huv ↦ parent_ge_helper T₁ M.K₁ M.hr₁ hu hv huv
      parent₂_nonAnc := fun u _ v hv hnot ↦ by
        dsimp only [par2]; split_ifs with h
        · exfalso
          have hsp := T₂.imaginaryParent_spec M.hr₂ hv h.2.1
          rw [← h.2.2] at hsp
          exact hnot hsp.2.1
        · rfl
      parent₂_le_kept := fun u _ v _ ↦ by
        dsimp only [par2, del2]; split_ifs with h1 h2
        · omega
        · exfalso; exact h2 h1.1
        · omega
        · omega
      parent₂_le_notPruned := fun u _ v hv ↦ by
        dsimp only [par2, pr2]; split_ifs with h1 h2
        · exfalso
          have hsp := T₂.imaginaryParent_spec M.hr₂ hv h1.2.1
          rw [← h1.2.2] at hsp
          exact hsp.2.2.1 h2
        · omega
        · omega
        · omega
      parent₂_le_mid := fun u _ v hv w hw huw hwv ↦ by
        dsimp only [par2, pr2]; split_ifs with h1 h2
        · omega
        · exfalso
          have hsp := T₂.imaginaryParent_spec M.hr₂ hv h1.2.1
          rw [← h1.2.2] at hsp
          exact h2 (hsp.2.2.2 w hw huw hwv)
        · omega
        · omega
      parent₂_ge := fun u hu v hv huv ↦ parent_ge_helper T₂ M.K₂ M.hr₂ hu hv huv
      pm_le_map := fun _ _ _ _ _ _ _ _ ↦ by dsimp only [pm, mapV]; split_ifs <;> omega
      pm_le_par₁ := fun _ _ _ _ _ _ _ _ ↦ by dsimp only [pm, par1]; split_ifs <;> omega
      pm_le_par₂ := fun _ _ _ _ _ _ _ _ ↦ by dsimp only [pm, par2]; split_ifs <;> omega
      pm_ge := fun _ _ _ _ _ _ _ _ ↦ by
        dsimp only [pm, mapV, par1, par2]; split_ifs <;> omega }

/-- Construct a feasible `DeformationILP` from any `DeformationMapping`. -/
noncomputable def ofMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : DeformationILP T₁ T₂ :=
  ofRawMapping M.toRawMapping

private theorem ofRawMapping_pmVar {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) (u₁ v₁ : V) (u₂ v₂ : W) :
    (ofRawMapping M).pmVar u₁ v₁ u₂ v₂ =
      if (v₁ ∈ M.K₁ ∧ M.iso.toFun v₁ = v₂) ∧
          (v₁ ∈ M.K₁ ∧ v₁ ≠ T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁) ∧
          (v₂ ∈ M.K₂ ∧ v₂ ≠ T₂.root ∧ u₂ = T₂.imaginaryParent M.K₂ v₂) then 1 else 0 := by
  classical
  unfold ofRawMapping
  dsimp only
  by_cases hm : v₁ ∈ M.K₁ ∧ M.iso.toFun v₁ = v₂ <;>
    by_cases hp1 : v₁ ∈ M.K₁ ∧ v₁ ≠ T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ <;>
    by_cases hp2 : v₂ ∈ M.K₂ ∧ v₂ ≠ T₂.root ∧ u₂ = T₂.imaginaryParent M.K₂ v₂ <;>
    simp [hm, hp1, hp2]

/-- The ILP objective of `ofRawMapping M` equals `M.cost`. -/
theorem objective_ofRawMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : RawMapping T₁ T₂) : (DeformationILP.ofRawMapping M).objective = M.cost := by
  classical
  rw [M.cost_eq_paper_formula]
  unfold objective
  congr 1
  have hinner : ∀ u₁ ∈ T₁.verts, ∀ v₁ ∈ T₁.verts,
      (∑ u₂ ∈ T₂.verts, ∑ v₂ ∈ T₂.verts,
        ((DeformationILP.ofRawMapping M).pmVar u₁ v₁ u₂ v₂ : ℝ) *
          (|T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂| -
            T₁.ancPathWeight u₁ v₁ - T₂.ancPathWeight u₂ v₂)) =
      if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
        |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
          T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
      else 0 := by
    intro u₁ _ v₁ hv₁
    by_cases hcond : v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁
    · rcases hcond with ⟨hv₁_er, rfl⟩
      simp only [hv₁_er, true_and, ↓reduceIte]
      have hv₁K : v₁ ∈ M.K₁ := (Finset.mem_erase.mp hv₁_er).2
      have hv₁r : v₁ ≠ T₁.root := (Finset.mem_erase.mp hv₁_er).1
      have hv₂K : M.iso.toFun v₁ ∈ M.K₂ := by
        simpa [restrictRooted_verts] using
          M.iso.map_mem v₁ (by rw [restrictRooted_verts]; exact hv₁K)
      have hv₂V : M.iso.toFun v₁ ∈ T₂.verts := M.hsub₂ hv₂K
      have hv₂r : M.iso.toFun v₁ ≠ T₂.root := by
        intro hr
        have hmr : M.iso.toFun T₁.root = T₂.root := by
          simpa [restrictRooted_root] using M.iso.map_root
        rw [← hmr] at hr
        exact hv₁r (M.iso.injOn (by rw [restrictRooted_verts]; exact hv₁K)
          (by rw [restrictRooted_verts]; exact M.hr₁) hr)
      have hu₂V : T₂.imaginaryParent M.K₂ (M.iso.toFun v₁) ∈ T₂.verts :=
        (T₂.imaginaryParent_spec M.hr₂ hv₂V hv₂r).1
      rw [Finset.sum_eq_single (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁))]
      · rw [Finset.sum_eq_single (M.iso.toFun v₁)]
        · have hpm : (DeformationILP.ofRawMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁
              (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁)) (M.iso.toFun v₁) = 1 := by
            rw [ofRawMapping_pmVar]; simp [hv₁K, hv₁r, hv₂K, hv₂r]
          rw [hpm]
          simp only [Int.cast_one, one_mul,
            T₁.ancPathWeight_imaginaryParent M.hr₁ hv₁ hv₁r,
            T₂.ancPathWeight_imaginaryParent M.hr₂ hv₂V hv₂r]
        · intro v₂ _ hv₂_ne
          have hpm : (DeformationILP.ofRawMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁
              (T₂.imaginaryParent M.K₂ (M.iso.toFun v₁)) v₂ = 0 := by
            rw [ofRawMapping_pmVar]; simp [hv₂_ne.symm]
          simp [hpm]
        · intro h; exact absurd hv₂V h
      · intro u₂ _ hu₂_ne
        refine Finset.sum_eq_zero fun v₂ _ ↦ ?_
        have hpm : (DeformationILP.ofRawMapping M).pmVar (T₁.imaginaryParent M.K₁ v₁) v₁ u₂ v₂ =
            0 := by
          rw [ofRawMapping_pmVar]
          by_cases hv₂_eq : M.iso.toFun v₁ = v₂
          · subst hv₂_eq; simp [hu₂_ne]
          · simp [hv₂_eq]
        simp [hpm]
      · intro h; exact absurd hu₂V h
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun u₂ _ ↦ Finset.sum_eq_zero fun v₂ _ ↦ ?_
      have hpm : (DeformationILP.ofRawMapping M).pmVar u₁ v₁ u₂ v₂ = 0 := by
        rw [ofRawMapping_pmVar]
        split_ifs with h
        · exfalso; exact hcond ⟨Finset.mem_erase.mpr ⟨h.2.1.2.1, h.1.1⟩, h.2.1.2.2⟩
        · rfl
      simp [hpm]
  trans ∑ v₁ ∈ T₁.verts, ∑ u₁ ∈ T₁.verts,
    (if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
      |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
        T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
    else 0)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v₁ hv₁ ↦ Finset.sum_congr rfl fun u₁ hu₁ ↦ hinner u₁ hu₁ v₁ hv₁
  · have hstep : ∀ v₁ ∈ T₁.verts,
        (∑ u₁ ∈ T₁.verts,
          if v₁ ∈ M.K₁.erase T₁.root ∧ u₁ = T₁.imaginaryParent M.K₁ v₁ then
            |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
              T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
          else 0) =
        if v₁ ∈ M.K₁.erase T₁.root then
          |T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)| -
            T₁.inducedWeight M.K₁ v₁ - T₂.inducedWeight M.K₂ (M.iso.toFun v₁)
        else 0 := by
      intro v₁ hv₁
      by_cases hv₁m : v₁ ∈ M.K₁.erase T₁.root
      · simp only [hv₁m, true_and, ↓reduceIte]
        have hu₁V : T₁.imaginaryParent M.K₁ v₁ ∈ T₁.verts :=
          (T₁.imaginaryParent_spec M.hr₁ hv₁ (Finset.mem_erase.mp hv₁m).1).1
        rw [Finset.sum_eq_single (T₁.imaginaryParent M.K₁ v₁)]
        · simp
        · intro u₁ _ hne; simp [hne]
        · intro h; exact absurd hu₁V h
      · simp [hv₁m]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter]
    have hfilt : T₁.verts.filter (fun v₁ ↦ v₁ ∈ M.K₁.erase T₁.root) = M.K₁.erase T₁.root := by
      ext v; simp only [Finset.mem_filter, Finset.mem_erase, and_iff_right_iff_imp]
      exact fun h ↦ M.hsub₁ h.2
    rw [hfilt]

/-- The ILP objective of `ofMapping M` equals `M.cost`. -/
theorem objective_ofMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : (DeformationILP.ofMapping M).objective = M.cost := by
  unfold ofMapping
  rw [objective_ofRawMapping, M.cost_toRawMapping]

private theorem exists_mapVar_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) {u : V} (hu : u ∈ T₁.verts.filter fun u ↦ S.delVar₁ u = 0) :
    ∃ v ∈ T₂.verts.filter fun v ↦ S.delVar₂ v = 0, S.mapVar u v = 1 := by
  have hm := Finset.mem_filter.mp hu
  have hsum : ∑ v ∈ T₂.verts, S.mapVar u v = 1 := by
    have := S.del₁_eq u hm.1; omega
  obtain ⟨v, hvV, huv⟩ := sum_binary_ge_one_exists T₂.verts (S.mapVar u)
    (fun w _ ↦ S.mapVar_bounds u w) (by omega)
  have hcol_ge : 1 ≤ ∑ u' ∈ T₁.verts, S.mapVar u' v := by
    calc (1 : ℤ) = S.mapVar u v := huv.symm
      _ ≤ ∑ u' ∈ T₁.verts, S.mapVar u' v :=
        Finset.single_le_sum (fun u' _ ↦ (S.mapVar_bounds u' v).1) hm.1
  have hcol_le := S.map_col_le_one v hvV
  have hdv : S.delVar₂ v = 0 := by have := S.del₂_eq v hvV; omega
  exact ⟨v, Finset.mem_filter.mpr ⟨hvV, hdv⟩, huv⟩

private theorem exists_mapVar_left {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) {v : W} (hv : v ∈ T₂.verts.filter fun v ↦ S.delVar₂ v = 0) :
    ∃ u ∈ T₁.verts.filter fun u ↦ S.delVar₁ u = 0, S.mapVar u v = 1 := by
  have hm := Finset.mem_filter.mp hv
  have hsum : ∑ u ∈ T₁.verts, S.mapVar u v = 1 := by
    have := S.del₂_eq v hm.1; omega
  obtain ⟨u, huV, huv⟩ := sum_binary_ge_one_exists T₁.verts (fun u' ↦ S.mapVar u' v)
    (fun w _ ↦ S.mapVar_bounds w v) (by omega)
  have hrow_ge : 1 ≤ ∑ v' ∈ T₂.verts, S.mapVar u v' := by
    calc (1 : ℤ) = S.mapVar u v := huv.symm
      _ ≤ ∑ v' ∈ T₂.verts, S.mapVar u v' :=
        Finset.single_le_sum (fun v' _ ↦ (S.mapVar_bounds u v').1) hm.1
  have hrow_le := S.map_row_le_one u huV
  have hdu : S.delVar₁ u = 0 := by have := S.del₁_eq u huV; omega
  exact ⟨u, Finset.mem_filter.mpr ⟨huV, hdu⟩, huv⟩

private theorem root_mem_left {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : T₁.root ∈ T₁.verts.filter fun u ↦ S.delVar₁ u = 0 := by
  refine Finset.mem_filter.mpr ⟨T₁.root_mem, ?_⟩
  have hge : 1 ≤ ∑ v ∈ T₂.verts, S.mapVar T₁.root v := by
    calc (1 : ℤ) = S.mapVar T₁.root T₂.root := S.map_root.symm
      _ ≤ ∑ v ∈ T₂.verts, S.mapVar T₁.root v :=
        Finset.single_le_sum (fun v _ ↦ (S.mapVar_bounds T₁.root v).1) T₂.root_mem
  have hle := S.map_row_le_one T₁.root T₁.root_mem
  have hdel := S.del₁_eq T₁.root T₁.root_mem
  omega

private theorem root_mem_right {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : T₂.root ∈ T₂.verts.filter fun v ↦ S.delVar₂ v = 0 := by
  refine Finset.mem_filter.mpr ⟨T₂.root_mem, ?_⟩
  have hge : 1 ≤ ∑ u ∈ T₁.verts, S.mapVar u T₂.root := by
    calc (1 : ℤ) = S.mapVar T₁.root T₂.root := S.map_root.symm
      _ ≤ ∑ u ∈ T₁.verts, S.mapVar u T₂.root :=
        Finset.single_le_sum (fun u _ ↦ (S.mapVar_bounds u T₂.root).1) T₁.root_mem
  have hle := S.map_col_le_one T₂.root T₂.root_mem
  have hdel := S.del₂_eq T₂.root T₂.root_mem
  omega

/-- Extract the underlying unvalidated `RawMapping` from any feasible `DeformationILP`. -/
noncomputable def toRawMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : RawMapping T₁ T₂ := by
  classical
  let K₁ := T₁.verts.filter fun u ↦ S.delVar₁ u = 0
  let K₂ := T₂.verts.filter fun v ↦ S.delVar₂ v = 0
  have hsub₁ : K₁ ⊆ T₁.verts := Finset.filter_subset _ _
  have hsub₂ : K₂ ⊆ T₂.verts := Finset.filter_subset _ _
  have hr₁ : T₁.root ∈ K₁ := S.root_mem_left
  have hr₂ : T₂.root ∈ K₂ := S.root_mem_right
  have huniq_r : ∀ u ∈ T₁.verts, ∀ v₁ ∈ T₂.verts, ∀ v₂ ∈ T₂.verts,
      S.mapVar u v₁ = 1 → S.mapVar u v₂ = 1 → v₁ = v₂ := fun u hu _ hv₁ _ hv₂ h1 h2 ↦
    sum_binary_le_one_unique T₂.verts (S.mapVar u) (fun w _ ↦ S.mapVar_bounds u w)
      (S.map_row_le_one u hu) hv₁ hv₂ h1 h2
  have huniq_l : ∀ v ∈ T₂.verts, ∀ u₁ ∈ T₁.verts, ∀ u₂ ∈ T₁.verts,
      S.mapVar u₁ v = 1 → S.mapVar u₂ v = 1 → u₁ = u₂ := fun v hv _ hu₁ _ hu₂ h1 h2 ↦
    sum_binary_le_one_unique T₁.verts (fun u ↦ S.mapVar u v) (fun w _ ↦ S.mapVar_bounds w v)
      (S.map_col_le_one v hv) hu₁ hu₂ h1 h2
  let f : V → W := fun u ↦ if h : u ∈ K₁ then (S.exists_mapVar_right h).choose else T₂.root
  let g : W → V := fun v ↦ if h : v ∈ K₂ then (S.exists_mapVar_left h).choose else T₁.root
  have hf_map : ∀ u ∈ K₁, S.mapVar u (f u) = 1 := fun u hu ↦ by
    simp only [f, hu, ↓reduceDIte]; exact (S.exists_mapVar_right hu).choose_spec.2
  have hf_mem : ∀ u ∈ K₁, f u ∈ K₂ := fun u hu ↦ by
    simp only [f, hu, ↓reduceDIte]; exact (S.exists_mapVar_right hu).choose_spec.1
  have hg_map : ∀ v ∈ K₂, S.mapVar (g v) v = 1 := fun v hv ↦ by
    simp only [g, hv, ↓reduceDIte]; exact (S.exists_mapVar_left hv).choose_spec.2
  have hg_mem : ∀ v ∈ K₂, g v ∈ K₁ := fun v hv ↦ by
    simp only [g, hv, ↓reduceDIte]; exact (S.exists_mapVar_left hv).choose_spec.1
  refine
    { K₁ := K₁
      K₂ := K₂
      hsub₁ := hsub₁
      hsub₂ := hsub₂
      hr₁ := hr₁
      hr₂ := hr₂
      iso := TreeIso.ofIsAncestorIff f g
        (fun u hu ↦ by rw [restrictRooted_verts] at hu ⊢; exact hf_mem u hu)
        (fun v hv ↦ by rw [restrictRooted_verts] at hv ⊢; exact hg_mem v hv)
        (fun u hu ↦ by
          rw [restrictRooted_verts] at hu
          exact huniq_l (f u) (hsub₂ (hf_mem u hu)) _ (hsub₁ (hg_mem (f u) (hf_mem u hu))) u
            (hsub₁ hu) (hg_map (f u) (hf_mem u hu)) (hf_map u hu))
        (fun v hv ↦ by
          rw [restrictRooted_verts] at hv
          exact huniq_r (g v) (hsub₁ (hg_mem v hv)) _ (hsub₂ (hf_mem (g v) (hg_mem v hv))) v
            (hsub₂ hv) (hf_map (g v) (hg_mem v hv)) (hg_map v hv))
        (by
          rw [restrictRooted_root, restrictRooted_root]
          exact huniq_r T₁.root T₁.root_mem _ (hsub₂ (hf_mem T₁.root hr₁)) T₂.root T₂.root_mem
            (hf_map T₁.root hr₁) S.map_root)
        (fun u hu v hv ↦ by
          rw [restrictRooted_verts] at hu hv
          rw [T₂.restrictRooted_isAncestor_iff hsub₂ hr₂ (hf_mem u hu) (hf_mem v hv),
            T₁.restrictRooted_isAncestor_iff hsub₁ hr₁ hu hv]
          by_contra hne
          have hnot : ¬ (T₁.IsAncestor u v ↔ T₂.IsAncestor (f u) (f v)) := fun h ↦ hne h.symm
          have hlin := S.map_anc_incompat u (hsub₁ hu) v (hsub₁ hv) (f u) (hsub₂ (hf_mem u hu))
            (f v) (hsub₂ (hf_mem v hv)) hnot
          have h1 := hf_map u hu
          have h2 := hf_map v hv
          omega) }

/-- Every feasible ILP solution has objective equal to the cost of its extracted `RawMapping`. -/
theorem objective_eq_toRawMapping_cost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂) : S.objective = S.toRawMapping.cost := by
  have hobj_eq : S.objective = (DeformationILP.ofRawMapping S.toRawMapping).objective := by
    unfold objective
    congr 1
    refine Finset.sum_congr rfl fun u₁ hu₁ ↦ Finset.sum_congr rfl fun v₁ hv₁ ↦
      Finset.sum_congr rfl fun u₂ hu₂ ↦ Finset.sum_congr rfl fun v₂ hv₂ ↦ ?_
    have hK1 : S.toRawMapping.K₁ = T₁.verts.filter fun u ↦ S.delVar₁ u = 0 := rfl
    have hK2 : S.toRawMapping.K₂ = T₂.verts.filter fun v ↦ S.delVar₂ v = 0 := rfl
    have hmap_iff : ∀ u ∈ T₁.verts, ∀ v ∈ T₂.verts,
        S.mapVar u v = 1 ↔ u ∈ S.toRawMapping.K₁ ∧ S.toRawMapping.iso.toFun u = v := by
      intro u hu v hv
      constructor
      · intro huv
        have hrow_ge : 1 ≤ ∑ w ∈ T₂.verts, S.mapVar u w := by
          calc (1 : ℤ) = S.mapVar u v := huv.symm
            _ ≤ ∑ w ∈ T₂.verts, S.mapVar u w :=
              Finset.single_le_sum (fun w _ ↦ (S.mapVar_bounds u w).1) hv
        have hrow_le := S.map_row_le_one u hu
        have hdel := S.del₁_eq u hu
        have huK : u ∈ S.toRawMapping.K₁ := Finset.mem_filter.mpr ⟨hu, by omega⟩
        refine ⟨huK, ?_⟩
        have h1 : S.mapVar u (S.toRawMapping.iso.toFun u) = 1 := by
          have huK' : u ∈ T₁.verts.filter fun x ↦ S.delVar₁ x = 0 := huK
          change S.mapVar u (if h : u ∈ T₁.verts.filter (fun x ↦ S.delVar₁ x = 0) then
            (S.exists_mapVar_right h).choose else T₂.root) = 1
          simp only [huK', ↓reduceDIte]
          exact (S.exists_mapVar_right huK').choose_spec.2
        have hfu_mem : S.toRawMapping.iso.toFun u ∈ T₂.verts := S.toRawMapping.hsub₂ (by
          simpa [restrictRooted_verts] using
            S.toRawMapping.iso.map_mem u (by rw [restrictRooted_verts]; exact huK))
        exact sum_binary_le_one_unique T₂.verts (S.mapVar u) (fun w _ ↦ S.mapVar_bounds u w)
          hrow_le hfu_mem hv h1 huv
      · rintro ⟨huK, rfl⟩
        have huK' : u ∈ T₁.verts.filter fun x ↦ S.delVar₁ x = 0 := huK
        change S.mapVar u (if h : u ∈ T₁.verts.filter (fun x ↦ S.delVar₁ x = 0) then
          (S.exists_mapVar_right h).choose else T₂.root) = 1
        simp only [huK', ↓reduceDIte]
        exact (S.exists_mapVar_right huK').choose_spec.2
    have hsdel1_iff : ∀ u ∈ T₁.verts,
        S.subDelVar₁ u = 1 ↔ T₁.descendants u ∩ S.toRawMapping.K₁ = ∅ := by
      intro u hu
      have hpos : 0 < (T₁.descendants u).card :=
        Finset.card_pos.mpr ⟨u, RootedTree.mem_descendants.mpr (T₁.isAncestor_refl hu)⟩
      have hub := S.subDel₁_ub u hu
      have hlb := S.subDel₁_lb u hu
      have hsd := S.subDelVar₁_bounds u
      have hsum_iff : (∑ x ∈ T₁.descendants u, S.delVar₁ x = ((T₁.descendants u).card : ℤ)) ↔
          ∀ x ∈ T₁.descendants u, S.delVar₁ x = 1 :=
        sum_zero_one_eq_card_iff _ _ fun x _ ↦ S.delVar₁_bounds x
      have hle_card : ∑ x ∈ T₁.descendants u, S.delVar₁ x ≤ ((T₁.descendants u).card : ℤ) :=
        (Finset.sum_le_sum fun x _ ↦ (S.delVar₁_bounds x).2).trans (by simp)
      have h1 : S.subDelVar₁ u = 1 ↔ ∀ x ∈ T₁.descendants u, S.delVar₁ x = 1 := by
        rw [← hsum_iff]
        constructor
        · intro heq; rw [heq, mul_one] at hub; omega
        · intro hsum; omega
      rw [h1, Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro hall x hx
        have hxm := Finset.mem_inter.mp hx
        have hx1 := hall x hxm.1
        have hx0 : S.delVar₁ x = 0 := (Finset.mem_filter.mp hxm.2).2
        omega
      · intro hall x hx
        have hxV : x ∈ T₁.verts := (RootedTree.isAncestor_iff.mp (T₁.mem_descendants.mp hx)).2.1
        have hxnot : x ∉ S.toRawMapping.K₁ := fun hk ↦ hall x (Finset.mem_inter.mpr ⟨hx, hk⟩)
        rw [hK1, Finset.mem_filter] at hxnot
        have hx0 : S.delVar₁ x ≠ 0 := fun h0 ↦ hxnot ⟨hxV, h0⟩
        have hb := S.delVar₁_bounds x
        omega
    have hsdel2_iff : ∀ v ∈ T₂.verts,
        S.subDelVar₂ v = 1 ↔ T₂.descendants v ∩ S.toRawMapping.K₂ = ∅ := by
      intro v hv
      have hpos : 0 < (T₂.descendants v).card :=
        Finset.card_pos.mpr ⟨v, RootedTree.mem_descendants.mpr (T₂.isAncestor_refl hv)⟩
      have hub := S.subDel₂_ub v hv
      have hlb := S.subDel₂_lb v hv
      have hsd := S.subDelVar₂_bounds v
      have hsum_iff : (∑ y ∈ T₂.descendants v, S.delVar₂ y = ((T₂.descendants v).card : ℤ)) ↔
          ∀ y ∈ T₂.descendants v, S.delVar₂ y = 1 :=
        sum_zero_one_eq_card_iff _ _ fun y _ ↦ S.delVar₂_bounds y
      have hle_card : ∑ y ∈ T₂.descendants v, S.delVar₂ y ≤ ((T₂.descendants v).card : ℤ) :=
        (Finset.sum_le_sum fun y _ ↦ (S.delVar₂_bounds y).2).trans (by simp)
      have h1 : S.subDelVar₂ v = 1 ↔ ∀ y ∈ T₂.descendants v, S.delVar₂ y = 1 := by
        rw [← hsum_iff]
        constructor
        · intro heq; rw [heq, mul_one] at hub; omega
        · intro hsum; omega
      rw [h1, Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro hall y hy
        have hym := Finset.mem_inter.mp hy
        have hy1 := hall y hym.1
        have hy0 : S.delVar₂ y = 0 := (Finset.mem_filter.mp hym.2).2
        omega
      · intro hall y hy
        have hyV : y ∈ T₂.verts := (RootedTree.isAncestor_iff.mp (T₂.mem_descendants.mp hy)).2.1
        have hynot : y ∉ S.toRawMapping.K₂ := fun hk ↦ hall y (Finset.mem_inter.mpr ⟨hy, hk⟩)
        rw [hK2, Finset.mem_filter] at hynot
        have hy0 : S.delVar₂ y ≠ 0 := fun h0 ↦ hynot ⟨hyV, h0⟩
        have hb := S.delVar₂_bounds y
        omega
    have hact1_eq : ∀ u, (∑ c ∈ T₁.children u, (1 - S.subDelVar₁ c)) =
        ((T₁.activeChildren S.toRawMapping.K₁ u).card : ℤ) := by
      intro u
      rw [← sum_children_nonSubDel S.toRawMapping.K₁ u]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcV := (RootedTree.mem_children.mp hc).1
      have hsd := S.subDelVar₁_bounds c
      by_cases h : T₁.descendants c ∩ S.toRawMapping.K₁ = ∅
      · simp only [h, ↓reduceIte]; rw [(hsdel1_iff c hcV).mpr h]
      · simp only [h, ↓reduceIte]
        have h0 : S.subDelVar₁ c ≠ 1 := fun heq ↦ h ((hsdel1_iff c hcV).mp heq)
        omega
    have hact2_eq : ∀ v, (∑ c ∈ T₂.children v, (1 - S.subDelVar₂ c)) =
        ((T₂.activeChildren S.toRawMapping.K₂ v).card : ℤ) := by
      intro v
      rw [← sum_children_nonSubDel S.toRawMapping.K₂ v]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcV := (RootedTree.mem_children.mp hc).1
      have hsd := S.subDelVar₂_bounds c
      by_cases h : T₂.descendants c ∩ S.toRawMapping.K₂ = ∅
      · simp only [h, ↓reduceIte]; rw [(hsdel2_iff c hcV).mpr h]
      · simp only [h, ↓reduceIte]
        have h0 : S.subDelVar₂ c ≠ 1 := fun heq ↦ h ((hsdel2_iff c hcV).mp heq)
        omega
    have hpr1_iff : ∀ u ∈ T₁.verts, S.prunedVar₁ u = 1 ↔ T₁.IsPruned S.toRawMapping.K₁ u := by
      intro u hu
      rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
      have hdel : S.delVar₁ u = 1 ↔ u ∉ S.toRawMapping.K₁ := by
        rw [hK1, Finset.mem_filter]; have := S.delVar₁_bounds u; simp [hu]; omega
      have ha1 : S.activeGeOne₁ u = 1 ↔ 1 ≤ (T₁.activeChildren S.toRawMapping.K₁ u).card := by
        have hub := S.activeGeOne₁_ub u hu
        have hlb := S.activeGeOne₁_lb u hu
        have hb := S.activeGeOne₁_bounds u
        rw [hact1_eq u] at hub hlb
        constructor
        · intro heq; rw [heq] at hub; omega
        · intro hge
          by_contra hne
          have h0 : S.activeGeOne₁ u = 0 := by omega
          rw [h0, mul_zero] at hlb
          omega
      have ha2 : S.activeGeTwo₁ u = 1 ↔ 2 ≤ (T₁.activeChildren S.toRawMapping.K₁ u).card := by
        have hub := S.activeGeTwo₁_ub u hu
        have hlb := S.activeGeTwo₁_lb u hu
        have hb := S.activeGeTwo₁_bounds u
        rw [hact1_eq u] at hub hlb
        constructor
        · intro heq; rw [heq] at hub; omega
        · intro hge
          by_contra hne
          have h0 : S.activeGeTwo₁ u = 0 := by omega
          rw [h0, mul_zero] at hlb
          omega
      have hp_le1 := S.pruned₁_le_del u hu
      have hp_le2 := S.pruned₁_le_geOne u hu
      have hp_le3 := S.pruned₁_le_notGeTwo u hu
      have hp_ge := S.pruned₁_ge u hu
      have hpb := S.prunedVar₁_bounds u
      have hb1 := S.activeGeOne₁_bounds u
      have hb2 := S.activeGeTwo₁_bounds u
      have hdb := S.delVar₁_bounds u
      constructor
      · intro hp1
        refine ⟨hu, hdel.mp (by omega), ?_⟩
        have hge1 : 1 ≤ (T₁.activeChildren S.toRawMapping.K₁ u).card := ha1.mp (by omega)
        have hlt2 : ¬ 2 ≤ (T₁.activeChildren S.toRawMapping.K₁ u).card := fun h ↦ by
          have := ha2.mpr h; omega
        omega
      · rintro ⟨_, hnotK, hcard⟩
        have hd1 : S.delVar₁ u = 1 := hdel.mpr hnotK
        have hge1 : S.activeGeOne₁ u = 1 := ha1.mpr (by omega)
        have hge2 : S.activeGeTwo₁ u = 0 := by
          have hne : S.activeGeTwo₁ u ≠ 1 := fun h ↦ by have := ha2.mp h; omega
          omega
        omega
    have hpr2_iff : ∀ v ∈ T₂.verts, S.prunedVar₂ v = 1 ↔ T₂.IsPruned S.toRawMapping.K₂ v := by
      intro v hv
      rw [RootedTree.isPruned_iff, RootedTree.activeBranchCount_eq_card]
      have hdel : S.delVar₂ v = 1 ↔ v ∉ S.toRawMapping.K₂ := by
        rw [hK2, Finset.mem_filter]; have := S.delVar₂_bounds v; simp [hv]; omega
      have ha1 : S.activeGeOne₂ v = 1 ↔ 1 ≤ (T₂.activeChildren S.toRawMapping.K₂ v).card := by
        have hub := S.activeGeOne₂_ub v hv
        have hlb := S.activeGeOne₂_lb v hv
        have hb := S.activeGeOne₂_bounds v
        rw [hact2_eq v] at hub hlb
        constructor
        · intro heq; rw [heq] at hub; omega
        · intro hge
          by_contra hne
          have h0 : S.activeGeOne₂ v = 0 := by omega
          rw [h0, mul_zero] at hlb
          omega
      have ha2 : S.activeGeTwo₂ v = 1 ↔ 2 ≤ (T₂.activeChildren S.toRawMapping.K₂ v).card := by
        have hub := S.activeGeTwo₂_ub v hv
        have hlb := S.activeGeTwo₂_lb v hv
        have hb := S.activeGeTwo₂_bounds v
        rw [hact2_eq v] at hub hlb
        constructor
        · intro heq; rw [heq] at hub; omega
        · intro hge
          by_contra hne
          have h0 : S.activeGeTwo₂ v = 0 := by omega
          rw [h0, mul_zero] at hlb
          omega
      have hp_le1 := S.pruned₂_le_del v hv
      have hp_le2 := S.pruned₂_le_geOne v hv
      have hp_le3 := S.pruned₂_le_notGeTwo v hv
      have hp_ge := S.pruned₂_ge v hv
      have hpb := S.prunedVar₂_bounds v
      have hb1 := S.activeGeOne₂_bounds v
      have hb2 := S.activeGeTwo₂_bounds v
      have hdb := S.delVar₂_bounds v
      constructor
      · intro hp1
        refine ⟨hv, hdel.mp (by omega), ?_⟩
        have hge1 : 1 ≤ (T₂.activeChildren S.toRawMapping.K₂ v).card := ha1.mp (by omega)
        have hlt2 : ¬ 2 ≤ (T₂.activeChildren S.toRawMapping.K₂ v).card := fun h ↦ by
          have := ha2.mpr h; omega
        omega
      · rintro ⟨_, hnotK, hcard⟩
        have hd1 : S.delVar₂ v = 1 := hdel.mpr hnotK
        have hge1 : S.activeGeOne₂ v = 1 := ha1.mpr (by omega)
        have hge2 : S.activeGeTwo₂ v = 0 := by
          have hne : S.activeGeTwo₂ v ≠ 1 := fun h ↦ by have := ha2.mp h; omega
          omega
        omega
    have hpar1_iff : S.parentVar₁ u₁ v₁ = 1 ↔
        v₁ ∈ S.toRawMapping.K₁ ∧ v₁ ≠ T₁.root ∧ u₁ = T₁.imaginaryParent S.toRawMapping.K₁ v₁ := by
      constructor
      · intro hp1
        have huv : T₁.IsStrictAncestor u₁ v₁ := by
          by_contra hnot
          have := S.parent₁_nonAnc u₁ hu₁ v₁ hv₁ hnot
          omega
        have hvr : v₁ ≠ T₁.root := by
          rintro rfl; have h1 := huv.depth_lt; rw [T₁.depth_root] at h1; omega
        have hk : S.delVar₁ v₁ = 0 := by
          have := S.parent₁_le_kept u₁ hu₁ v₁ hv₁; have := S.delVar₁_bounds v₁; omega
        have hvK : v₁ ∈ S.toRawMapping.K₁ := Finset.mem_filter.mpr ⟨hv₁, hk⟩
        have hnp : ¬ T₁.IsPruned S.toRawMapping.K₁ u₁ := by
          intro hpr
          have h1 := (hpr1_iff u₁ hu₁).mpr hpr
          have h2 := S.parent₁_le_notPruned u₁ hu₁ v₁ hv₁
          omega
        have hmid : ∀ w ∈ T₁.verts, T₁.IsStrictAncestor u₁ w → T₁.IsStrictAncestor w v₁ →
            T₁.IsPruned S.toRawMapping.K₁ w := fun w hw huw hwv ↦ by
          have hle := S.parent₁_le_mid u₁ hu₁ v₁ hv₁ w hw huw hwv
          have hwb := S.prunedVar₁_bounds w
          exact (hpr1_iff w hw).mp (by omega)
        exact ⟨hvK, hvr,
          (T₁.imaginaryParent_eq_iff S.toRawMapping.hr₁ hv₁ hvr).mpr ⟨hu₁, huv, hnp, hmid⟩⟩
      · rintro ⟨hvK, hvr, rfl⟩
        have hsp := T₁.imaginaryParent_spec S.toRawMapping.hr₁ hv₁ hvr
        have hge := S.parent₁_ge _ hu₁ v₁ hv₁ hsp.2.1
        have hk : S.delVar₁ v₁ = 0 := (Finset.mem_filter.mp hvK).2
        have hnp0 : S.prunedVar₁ (T₁.imaginaryParent S.toRawMapping.K₁ v₁) = 0 := by
          have hne : S.prunedVar₁ (T₁.imaginaryParent S.toRawMapping.K₁ v₁) ≠ 1 := fun h ↦
            hsp.2.2.1 ((hpr1_iff _ hu₁).mp h)
          have hb := S.prunedVar₁_bounds (T₁.imaginaryParent S.toRawMapping.K₁ v₁)
          omega
        have hsum : ∑ w ∈ T₁.verts.filter (fun w ↦
            T₁.IsStrictAncestor (T₁.imaginaryParent S.toRawMapping.K₁ v₁) w ∧
              T₁.IsStrictAncestor w v₁), S.prunedVar₁ w =
            ((T₁.verts.filter (fun w ↦
              T₁.IsStrictAncestor (T₁.imaginaryParent S.toRawMapping.K₁ v₁) w ∧
                T₁.IsStrictAncestor w v₁)).card : ℤ) := by
          refine sum_zero_one_eq_card _ _ fun w hw ↦ ?_
          have hwm := Finset.mem_filter.mp hw
          exact (hpr1_iff w hwm.1).mpr (hsp.2.2.2 w hwm.1 hwm.2.1 hwm.2.2)
        have hpb := S.parentVar₁_bounds (T₁.imaginaryParent S.toRawMapping.K₁ v₁) v₁
        omega
    have hpar2_iff : S.parentVar₂ u₂ v₂ = 1 ↔
        v₂ ∈ S.toRawMapping.K₂ ∧ v₂ ≠ T₂.root ∧ u₂ = T₂.imaginaryParent S.toRawMapping.K₂ v₂ := by
      constructor
      · intro hp1
        have huv : T₂.IsStrictAncestor u₂ v₂ := by
          by_contra hnot
          have := S.parent₂_nonAnc u₂ hu₂ v₂ hv₂ hnot
          omega
        have hvr : v₂ ≠ T₂.root := by
          rintro rfl; have h1 := huv.depth_lt; rw [T₂.depth_root] at h1; omega
        have hk : S.delVar₂ v₂ = 0 := by
          have := S.parent₂_le_kept u₂ hu₂ v₂ hv₂; have := S.delVar₂_bounds v₂; omega
        have hvK : v₂ ∈ S.toRawMapping.K₂ := Finset.mem_filter.mpr ⟨hv₂, hk⟩
        have hnp : ¬ T₂.IsPruned S.toRawMapping.K₂ u₂ := by
          intro hpr
          have h1 := (hpr2_iff u₂ hu₂).mpr hpr
          have h2 := S.parent₂_le_notPruned u₂ hu₂ v₂ hv₂
          omega
        have hmid : ∀ w ∈ T₂.verts, T₂.IsStrictAncestor u₂ w → T₂.IsStrictAncestor w v₂ →
            T₂.IsPruned S.toRawMapping.K₂ w := fun w hw huw hwv ↦ by
          have hle := S.parent₂_le_mid u₂ hu₂ v₂ hv₂ w hw huw hwv
          have hwb := S.prunedVar₂_bounds w
          exact (hpr2_iff w hw).mp (by omega)
        exact ⟨hvK, hvr,
          (T₂.imaginaryParent_eq_iff S.toRawMapping.hr₂ hv₂ hvr).mpr ⟨hu₂, huv, hnp, hmid⟩⟩
      · rintro ⟨hvK, hvr, rfl⟩
        have hsp := T₂.imaginaryParent_spec S.toRawMapping.hr₂ hv₂ hvr
        have hge := S.parent₂_ge _ hu₂ v₂ hv₂ hsp.2.1
        have hk : S.delVar₂ v₂ = 0 := (Finset.mem_filter.mp hvK).2
        have hnp0 : S.prunedVar₂ (T₂.imaginaryParent S.toRawMapping.K₂ v₂) = 0 := by
          have hne : S.prunedVar₂ (T₂.imaginaryParent S.toRawMapping.K₂ v₂) ≠ 1 := fun h ↦
            hsp.2.2.1 ((hpr2_iff _ hu₂).mp h)
          have hb := S.prunedVar₂_bounds (T₂.imaginaryParent S.toRawMapping.K₂ v₂)
          omega
        have hsum : ∑ w ∈ T₂.verts.filter (fun w ↦
            T₂.IsStrictAncestor (T₂.imaginaryParent S.toRawMapping.K₂ v₂) w ∧
              T₂.IsStrictAncestor w v₂), S.prunedVar₂ w =
            ((T₂.verts.filter (fun w ↦
              T₂.IsStrictAncestor (T₂.imaginaryParent S.toRawMapping.K₂ v₂) w ∧
                T₂.IsStrictAncestor w v₂)).card : ℤ) := by
          refine sum_zero_one_eq_card _ _ fun w hw ↦ ?_
          have hwm := Finset.mem_filter.mp hw
          exact (hpr2_iff w hwm.1).mpr (hsp.2.2.2 w hwm.1 hwm.2.1 hwm.2.2)
        have hpb := S.parentVar₂_bounds (T₂.imaginaryParent S.toRawMapping.K₂ v₂) v₂
        omega
    have hpm_iff : S.pmVar u₁ v₁ u₂ v₂ = 1 ↔
        (DeformationILP.ofRawMapping S.toRawMapping).pmVar u₁ v₁ u₂ v₂ = 1 := by
      have hle1 := S.pm_le_map u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
      have hle2 := S.pm_le_par₁ u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
      have hle3 := S.pm_le_par₂ u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
      have hge := S.pm_ge u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂
      have hb_pm := S.pmVar_bounds u₁ v₁ u₂ v₂
      have hb_m := S.mapVar_bounds v₁ v₂
      have hb_p1 := S.parentVar₁_bounds u₁ v₁
      have hb_p2 := S.parentVar₂_bounds u₂ v₂
      have hS_iff : S.pmVar u₁ v₁ u₂ v₂ = 1 ↔
          S.mapVar v₁ v₂ = 1 ∧ S.parentVar₁ u₁ v₁ = 1 ∧ S.parentVar₂ u₂ v₂ = 1 := by
        constructor <;> intro h <;> omega
      rw [hS_iff, hmap_iff v₁ hv₁ v₂ hv₂, hpar1_iff, hpar2_iff, ofRawMapping_pmVar]
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, and_assoc]
    have hpm_eq : S.pmVar u₁ v₁ u₂ v₂ =
        (DeformationILP.ofRawMapping S.toRawMapping).pmVar u₁ v₁ u₂ v₂ := by
      have hb1 := S.pmVar_bounds u₁ v₁ u₂ v₂
      have hb2 := (DeformationILP.ofRawMapping S.toRawMapping).pmVar_bounds u₁ v₁ u₂ v₂
      by_cases h : S.pmVar u₁ v₁ u₂ v₂ = 1
      · rw [h, (hpm_iff.mp h).symm]
      · have h0 : S.pmVar u₁ v₁ u₂ v₂ = 0 := by omega
        have h0' : (DeformationILP.ofRawMapping S.toRawMapping).pmVar u₁ v₁ u₂ v₂ ≠ 1 :=
          fun h1 ↦ h (hpm_iff.mpr h1)
        omega
    rw [hpm_eq]
  rw [hobj_eq, objective_ofRawMapping]

/-- Extract a `DeformationMapping` from a feasible `DeformationILP` whose kept vertex sets are
contraction-valid. -/
noncomputable def toMapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂)
    (hK₁ : T₁.ValidSubset S.toRawMapping.K₁)
    (hK₂ : T₂.ValidSubset S.toRawMapping.K₂) : DeformationMapping T₁ T₂ where
  K₁ := S.toRawMapping.K₁
  K₂ := S.toRawMapping.K₂
  hK₁ := hK₁
  hK₂ := hK₂
  iso :=
    { toFun := S.toRawMapping.iso.toFun
      invFun := S.toRawMapping.iso.invFun
      map_mem := fun v hv ↦ by
        rw [restrict_toRootedTree] at hv ⊢
        exact S.toRawMapping.iso.map_mem v hv
      inv_mem := fun w hw ↦ by
        rw [restrict_toRootedTree] at hw ⊢
        exact S.toRawMapping.iso.inv_mem w hw
      left_inv := fun v hv ↦ by
        rw [restrict_toRootedTree] at hv
        exact S.toRawMapping.iso.left_inv v hv
      right_inv := fun w hw ↦ by
        rw [restrict_toRootedTree] at hw
        exact S.toRawMapping.iso.right_inv w hw
      map_root := by
        rw [restrict_toRootedTree, restrict_toRootedTree]
        exact S.toRawMapping.iso.map_root
      map_parent := fun v hv ↦ by
        have hv' : v ∈ (T₁.restrictRooted S.toRawMapping.K₁ S.toRawMapping.hsub₁
            S.toRawMapping.hr₁).verts := by
          rw [congrArg RootedTree.verts (T₁.restrict_toRootedTree S.toRawMapping.K₁ hK₁)] at hv
          exact hv
        have hp1 := congrArg RootedTree.parent (T₁.restrict_toRootedTree S.toRawMapping.K₁ hK₁)
        have hp2 := congrArg RootedTree.parent (T₂.restrict_toRootedTree S.toRawMapping.K₂ hK₂)
        change S.toRawMapping.iso.toFun
            ((T₁.restrict S.toRawMapping.K₁ hK₁).toRootedTree.parent v) =
          (T₂.restrict S.toRawMapping.K₂ hK₂).toRootedTree.parent (S.toRawMapping.iso.toFun v)
        rw [hp1, hp2]
        exact S.toRawMapping.iso.map_parent v hv' }

/-- Every feasible ILP solution with contraction-valid kept subsets has objective equal to the
cost of its extracted `DeformationMapping`. -/
theorem objective_eq_toMapping_cost {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (S : DeformationILP T₁ T₂)
    (hK₁ : T₁.ValidSubset S.toRawMapping.K₁)
    (hK₂ : T₂.ValidSubset S.toRawMapping.K₂) :
    S.objective = (S.toMapping hK₁ hK₂).cost := by
  rw [S.objective_eq_toRawMapping_cost, RawMapping.cost_eq, DeformationMapping.cost_eq,
    RawMapping.relabelCost_eq_sum, DeformationMapping.relabelCost_eq_sum]
  rfl

end DeformationILP

/-- **Section 2 ILP Soundness and Completeness (general vertex types, `main.tex:566-586`)**: the
minimum ILP objective over trees on arbitrary vertex types equals `mapDist T₁ T₂`. -/
theorem mapDist_eq_sInf_ilpObjective (T₁ : EdgeMergeTree V) (T₂ : EdgeMergeTree W) :
    mapDist T₁ T₂ = sInf { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } := by
  obtain ⟨M₀, hM₀⟩ := exists_min_deformationMapping T₁ T₂
  have hne : { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c }.Nonempty :=
    ⟨M₀.cost, DeformationILP.ofMapping M₀, DeformationILP.objective_ofMapping M₀⟩
  have hlb : ∀ c ∈ { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c }, mapDist T₁ T₂ ≤ c := by
    rintro c ⟨S, rfl⟩
    obtain ⟨M', hM'⟩ := S.toRawMapping.exists_deformationMapping_le
    rw [S.objective_eq_toRawMapping_cost]
    exact (mapDist_le M').trans hM'
  have hbdd : BddBelow { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } :=
    ⟨mapDist T₁ T₂, hlb⟩
  apply le_antisymm
  · exact le_csInf hne hlb
  · rw [← hM₀]
    exact csInf_le hbdd ⟨DeformationILP.ofMapping M₀, DeformationILP.objective_ofMapping M₀⟩

/-- **Section 2 ILP Soundness and Completeness (`main.tex:566-586`)**: the optimal objective of the
binary ILP equals the unconstrained deformation-based edit distance `editDist T₁ T₂`. -/
theorem editDist_eq_sInf_ilpObjective (T₁ T₂ : EdgeMergeTree V) :
    editDist T₁ T₂ = sInf { c : ℝ | ∃ S : DeformationILP T₁ T₂, S.objective = c } := by
  rw [editDist_eq_mapDist, mapDist_eq_sInf_ilpObjective]

/-! ### Symmetry reductions (`main.tex:619-636`) -/

/-- **Leaf Symmetry Reduction (`main.tex:621-627`)**: every deformation mapping maps leaves of `T₁`
strictly to leaves of `T₂` (and non-leaves to non-leaves). -/
theorem leaf_symmetry_of_mapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) {v : V} (hv : v ∈ M.K₁) :
    T₁.IsLeaf v ↔ T₂.IsLeaf (M.iso.toFun v) := by
  have hfvK : M.iso.toFun v ∈ M.K₂ := by
    simpa [restrict_verts] using M.iso.map_mem v (by rw [restrict_verts]; exact hv)
  have h1 : T₁.IsLeaf v ↔ (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf v := by
    constructor
    · intro hl
      refine ⟨by rw [restrictRooted_verts]; exact hv, by rw [restrictRooted_root]; exact hl.2.1, ?_⟩
      rw [RootedTree.deg_eq_card_children, Finset.card_eq_zero]
      ext x
      simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
        restrictRooted_parent, Finset.notMem_empty, iff_false]
      rintro ⟨hxK, hxr, hpx⟩
      have hvx := (T₁.parentIn_spec M.hK₁.root_mem (M.hK₁.subset hxK) hxr).2.1
      rw [hpx] at hvx
      exact not_isStrictAncestor_of_isLeaf hl hvx
    · exact M.hK₁.leaf_preserving v hv
  have h2 : T₂.IsLeaf (M.iso.toFun v) ↔
      (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).IsLeaf (M.iso.toFun v) := by
    constructor
    · intro hl
      refine ⟨by rw [restrictRooted_verts]; exact hfvK,
        by rw [restrictRooted_root]; exact hl.2.1, ?_⟩
      rw [RootedTree.deg_eq_card_children, Finset.card_eq_zero]
      ext x
      simp only [RootedTree.mem_children, restrictRooted_verts, restrictRooted_root,
        restrictRooted_parent, Finset.notMem_empty, iff_false]
      rintro ⟨hxK, hxr, hpx⟩
      have hvx := (T₂.parentIn_spec M.hK₂.root_mem (M.hK₂.subset hxK) hxr).2.1
      rw [hpx] at hvx
      exact not_isStrictAncestor_of_isLeaf hl hvx
    · exact M.hK₂.leaf_preserving (M.iso.toFun v) hfvK
  have h3 := M.iso.map_isLeaf_iff (by rw [restrict_verts]; exact hv)
  have h3l : (T₁.restrict M.K₁ M.hK₁).toRootedTree.IsLeaf v ↔
      (T₁.restrictRooted M.K₁ M.hK₁.subset M.hK₁.root_mem).IsLeaf v := by
    rw [T₁.restrict_toRootedTree]
  have h3r : ∀ w, (T₂.restrict M.K₂ M.hK₂).toRootedTree.IsLeaf w ↔
      (T₂.restrictRooted M.K₂ M.hK₂.subset M.hK₂.root_mem).IsLeaf w :=
    fun w ↦ by rw [T₂.restrict_toRootedTree]
  exact h1.trans (h3l.symm.trans (h3.symm.trans ((h3r _).trans h2.symm)))

/-- **Leaf Extension Monotonicity (`main.tex:625-626`)**: replacing a non-leaf target `v₂` (whose
entire proper subtree is deleted) by any leaf descendant `z₂` increases the matched path length by
`ancPathWeight T₂ v₂ z₂ ≥ 0` and therefore never increases the mapping cost contribution
`|ℓ₁ - ℓ₂| - ℓ₁ - ℓ₂`. -/
theorem leaf_extension_cost_le (T₂ : EdgeMergeTree W) (ℓ₁ ℓ₂ : ℝ) (v₂ z₂ : W) :
    |ℓ₁ - (ℓ₂ + T₂.ancPathWeight v₂ z₂)| - ℓ₁ - (ℓ₂ + T₂.ancPathWeight v₂ z₂) ≤
      |ℓ₁ - ℓ₂| - ℓ₁ - ℓ₂ := by
  have hnn : 0 ≤ T₂.ancPathWeight v₂ z₂ := T₂.ancPathWeight_nonneg v₂ z₂
  have h1 : ∀ a b : ℝ, |a - b| - a - b = -(2 * min a b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [h1, h1]
  have hmin : min ℓ₁ ℓ₂ ≤ min ℓ₁ (ℓ₂ + T₂.ancPathWeight v₂ z₂) :=
    min_le_min_left ℓ₁ (by linarith)
  linarith

/-- **Root Symmetry Reduction (`main.tex:631-635`)**: every deformation mapping matches `T₁.root`
to `T₂.root`. -/
theorem root_symmetry_of_mapping {T₁ : EdgeMergeTree V} {T₂ : EdgeMergeTree W}
    (M : DeformationMapping T₁ T₂) : M.iso.toFun T₁.root = T₂.root := by
  simpa [restrict_root] using M.iso.map_root

end Papers.arxiv_2308_08484
