module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Blanc, "Percolation with
   invariant Poisson processes of lines in the $3$-regular tree", arXiv:2310.09286 (v1),
   https://arxiv.org/abs/2310.09286. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Rooted 3-Regular Tree, Its Visual Boundary, and the Uniform Boundary Measure

This module specializes the canonical $d$-regular tree (`SimpleGraph.regularTreeGraph 3`) and
the visual boundary theory (`SimpleGraph.IsTree.GeodesicRay`, `SimpleGraph.IsTree.boundarySector`,
and `SimpleGraph.IsTree.boundaryUniformMeasure`) to the rooted $3$-regular tree $\mathbb{T}$ of
Section 1 of Guillaume Blanc, *Percolation with invariant Poisson processes of lines in the
$3$-regular tree* (`arXiv:2310.09286v1`).

## Main declarations

- `Papers.«arxiv-2310.09286».Tree3`, `Papers.«arxiv-2310.09286».root3`,
  `Papers.«arxiv-2310.09286».tree3`: canonical vertex type, root, and $3$-regular tree graph.
- `Papers.«arxiv-2310.09286».isTree_tree3`, `Papers.«arxiv-2310.09286».isRegularOfDegree_tree3`,
  `Papers.«arxiv-2310.09286».hasNoTerminalVertices_tree3`: structural properties of $\mathbb{T}$.
- `Papers.«arxiv-2310.09286».Boundary3`, `Papers.«arxiv-2310.09286».RayPasses`,
  `Papers.«arxiv-2310.09286».rayMeetDepth`, `Papers.«arxiv-2310.09286».rayMeetVertex`,
  `Papers.«arxiv-2310.09286».boundaryDist`: visual boundary $\partial\mathbb{T}$, confluence
  depth/vertex $\xi \wedge \eta$, and ultrametric $d(\xi, \eta) = 2^{-|\xi \wedge \eta|}$.
- `Papers.«arxiv-2310.09286».boundaryProb`, `Papers.«arxiv-2310.09286».boundaryProb_sector_ne_root`,
  `Papers.«arxiv-2310.09286».nonDescendant_sector_lintegral`: the uniform Borel probability
  measure on $\partial\mathbb{T}$, its exact cylinder-sector masses $(3 \cdot 2^{|x| - 1})^{-1}$,
  and the non-descendant pair integral $\frac{4}{9} \cdot 2^{-d(x, y)}$.

## Source correspondence

- `3_1.tex`, Section 1 (`\label{sec:mu}`):
  - Visual boundary $\partial\mathbb{T}$, confluence $\xi \wedge \eta$, ultrametric
    $d(\xi, \eta) = 2^{-|\xi \wedge \eta|}$, and uniform boundary measure.

-/

@[expose] public section

open MeasureTheory SimpleGraph
open scoped ENNReal

namespace Papers.arxiv_2310_09286

/-! ### 1. The Rooted 3-Regular Tree $\mathbb{T}$ -/

section TreeSetup

/-- Vertex type of the rooted $3$-regular tree $\mathbb{T}$. -/
abbrev Tree3 : Type := SimpleGraph.RegularTreeVertex 3

/-- The canonical root $\varnothing \in \mathbb{T}$. -/
abbrev root3 : Tree3 := SimpleGraph.regularTreeRoot 3

/-- The canonical $3$-regular tree graph on `Tree3`. -/
abbrev tree3 : SimpleGraph Tree3 := SimpleGraph.regularTreeGraph 3

/-- `tree3` is a tree (connected and acyclic). -/
theorem isTree_tree3 : tree3.IsTree := SimpleGraph.isTree_regularTreeGraph 3

/-- `tree3` is $3$-regular: every vertex has degree $3$. -/
theorem isRegularOfDegree_tree3 : tree3.IsRegularOfDegree 3 :=
  SimpleGraph.isRegularOfDegree_regularTreeGraph 3

/-- `tree3` has no terminal vertices (every vertex has degree $3 \ge 2$). -/
theorem hasNoTerminalVertices_tree3 : tree3.HasNoTerminalVertices := by
  intro v hterm
  rw [SimpleGraph.isTerminalVertex_def] at hterm
  obtain ⟨u, _, huniq⟩ := hterm
  have hcard : (tree3.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact isRegularOfDegree_tree3 v
  have h1 : 1 < (tree3.neighborFinset v).card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  exact hab (((huniq a ((tree3.mem_neighborFinset v a).mp ha)).trans
    (huniq b ((tree3.mem_neighborFinset v b).mp hb)).symm))

/-- Every vertex in `Tree3` has `vertexLength` equal to `tree3.dist root3 x`. -/
theorem vertexLength_root3 (x : Tree3) : tree3.vertexLength root3 x = tree3.dist root3 x :=
  tree3.vertexLength_def root3 x

/-- The number of children of `root3` in `tree3` is $3$. -/
theorem card_childrenFinset_root3 :
    (isTree_tree3.childrenFinset root3 root3).card = 3 := by
  simpa using isTree_tree3.card_childrenFinset_root isRegularOfDegree_tree3 (q := 2) root3

/-- Every non-root vertex $x \neq \varnothing$ in `tree3` has $2$ children. -/
theorem card_childrenFinset_ne_root3 {x : Tree3} (hx : x ≠ root3) :
    (isTree_tree3.childrenFinset root3 x).card = 2 := by
  simpa using isTree_tree3.card_childrenFinset_ne_root isRegularOfDegree_tree3 (q := 2) root3 hx

/-- The sphere of radius $n \ge 1$ around `root3` in `tree3` has cardinality $3 \cdot 2^{n - 1}$. -/
theorem card_sphereFinset_tree3 {n : ℕ} (hn : n ≠ 0) :
    (isTree_tree3.sphereFinset root3 n).card = 3 * 2 ^ (n - 1) := by
  rw [isTree_tree3.card_sphereFinset isRegularOfDegree_tree3 (q := 2) root3]
  simp [hn]

end TreeSetup

/-! ### 2. Visual Boundary $\partial\mathbb{T}$, Confluence, and Ultrametric -/

section BoundaryGeometry

/-- The visual boundary $\partial\mathbb{T}$ of rays $(\varnothing = x_0, x_1, \dots)$ starting at
`root3`. -/
abbrev Boundary3 : Type := isTree_tree3.GeodesicRay root3

/-- A vertex $x \in \mathbb{T}$ lies on a ray $\xi \in \partial\mathbb{T}$ if
$\xi(|x|) = x$, i.e., $\xi \in \mathrm{boundarySector}(x)$. -/
def RayPasses (ξ : Boundary3) (x : Tree3) : Prop :=
  ξ ∈ isTree_tree3.boundarySector root3 x

/-- Definitional unfolding of `RayPasses`. -/
theorem rayPasses_def (ξ : Boundary3) (x : Tree3) :
    RayPasses ξ x ↔ ξ ∈ isTree_tree3.boundarySector root3 x := Iff.rfl

@[simp, grind =]
theorem rayPasses_iff (ξ : Boundary3) (x : Tree3) :
    RayPasses ξ x ↔ ξ (tree3.dist root3 x) = x := by
  rw [rayPasses_def, isTree_tree3.mem_boundarySector_iff, vertexLength_root3]

theorem rayPasses_root3 (ξ : Boundary3) : RayPasses ξ root3 := by
  rw [rayPasses_def, isTree_tree3.boundarySector_root]
  trivial

/-- If `RayPasses ξ x` and $y$ is an ancestor of $x$, then `RayPasses ξ y`. -/
theorem RayPasses.of_isAncestor {ξ : Boundary3} {x y : Tree3}
    (hξ : RayPasses ξ x) (hyx : isTree_tree3.IsAncestor root3 y x) : RayPasses ξ y := by
  rw [rayPasses_def] at hξ ⊢
  exact isTree_tree3.boundarySector_subset_of_isAncestor hyx hξ

/-- Two rays agree at step $n$ if and only if they agree at all steps $m \le n$. -/
theorem ray_eq_on_le_of_eq {ξ η : Boundary3} {n : ℕ} (h : ξ n = η n) {m : ℕ} (hm : m ≤ n) :
    ξ m = η m :=
  ξ.eq_of_apply_eq η hm h

/-- Two distinct rays must differ at some positive step `n + 1`. -/
theorem exists_ray_step_ne {ξ η : Boundary3} (hne : ξ ≠ η) :
    ∃ n : ℕ, ξ (n + 1) ≠ η (n + 1) := by
  by_contra hall
  push Not at hall
  apply hne
  ext n
  cases n with
  | zero => exact ξ.apply_zero.trans η.apply_zero.symm
  | succ k => exact hall k

/-- The depth $|\xi \wedge \eta|$ of the deepest vertex common to two distinct rays
$\xi \neq \eta \in \partial\mathbb{T}$ (and `0` when $\xi = \eta$). -/
noncomputable def rayMeetDepth (ξ η : Boundary3) : ℕ :=
  sInf {n : ℕ | ξ (n + 1) ≠ η (n + 1)}

/-- Distinct rays diverge immediately after `rayMeetDepth`. -/
theorem rayMeetDepth_spec {ξ η : Boundary3} (hne : ξ ≠ η) :
    ξ (rayMeetDepth ξ η + 1) ≠ η (rayMeetDepth ξ η + 1) :=
  Nat.sInf_mem (show {n : ℕ | ξ (n + 1) ≠ η (n + 1)}.Nonempty from exists_ray_step_ne hne)

/-- Distinct rays agree at every depth $m \le \mathrm{rayMeetDepth}(\xi, \eta)$. -/
theorem ray_eq_of_le_rayMeetDepth {ξ η : Boundary3} {m : ℕ}
    (hm : m ≤ rayMeetDepth ξ η) : ξ m = η m := by
  cases m with
  | zero => exact ξ.apply_zero.trans η.apply_zero.symm
  | succ k =>
    by_contra hne_k
    have hle : rayMeetDepth ξ η ≤ k := Nat.sInf_le hne_k
    omega

/-- `rayMeetDepth` is symmetric in `ξ` and `η`. -/
theorem rayMeetDepth_symm (ξ η : Boundary3) :
    rayMeetDepth ξ η = rayMeetDepth η ξ := by
  dsimp [rayMeetDepth]
  congr 1
  ext n
  simp [ne_comm]

/-- Characterizing `m ≤ rayMeetDepth ξ η` by agreement of `ξ` and `η` at step `m` when `ξ ≠ η`. -/
theorem le_rayMeetDepth_iff {ξ η : Boundary3} (hne : ξ ≠ η) (m : ℕ) :
    m ≤ rayMeetDepth ξ η ↔ ξ m = η m := by
  refine ⟨ray_eq_of_le_rayMeetDepth, fun hm ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact rayMeetDepth_spec hne (ray_eq_on_le_of_eq hm (Nat.succ_le_of_lt hlt))

/-- The deepest vertex $\xi \wedge \eta \in \mathbb{T}$ common to two rays
$\xi, \eta \in \partial\mathbb{T}$. -/
noncomputable def rayMeetVertex (ξ η : Boundary3) : Tree3 :=
  ξ (rayMeetDepth ξ η)

/-- `rayMeetVertex` is symmetric in `ξ` and `η`. -/
theorem rayMeetVertex_symm (ξ η : Boundary3) :
    rayMeetVertex ξ η = rayMeetVertex η ξ := by
  dsimp [rayMeetVertex]
  have heq : ξ (rayMeetDepth ξ η) = η (rayMeetDepth ξ η) := ray_eq_of_le_rayMeetDepth le_rfl
  rw [heq, rayMeetDepth_symm]

/-- The depth of `rayMeetVertex ξ η` from `root3` equals `rayMeetDepth ξ η`. -/
theorem dist_root3_rayMeetVertex (ξ η : Boundary3) :
    tree3.dist root3 (rayMeetVertex ξ η) = rayMeetDepth ξ η := by
  rw [rayMeetVertex, ← vertexLength_root3, ξ.vertexLength_apply]

/-- The ultrametric $d(\xi, \eta)$ on $\partial\mathbb{T}$, equal to $0$ if $\xi = \eta$ and
$2^{-|\xi \wedge \eta|}$ otherwise. -/
noncomputable def boundaryDist (ξ η : Boundary3) : ℝ := by
  classical
  exact if ξ = η then 0 else (2 : ℝ) ^ (-(rayMeetDepth ξ η : ℝ))

/-- Unfolding of `boundaryDist` for distinct rays `ξ ≠ η`. -/
theorem boundaryDist_of_ne {ξ η : Boundary3} (hne : ξ ≠ η) :
    boundaryDist ξ η = (2 : ℝ) ^ (-(rayMeetDepth ξ η : ℝ)) := by
  classical
  change (if ξ = η then 0 else (2 : ℝ) ^ (-(rayMeetDepth ξ η : ℝ))) = _
  simp [hne]

/-- `boundaryDist ξ ξ = 0`. -/
@[simp]
theorem boundaryDist_self (ξ : Boundary3) : boundaryDist ξ ξ = 0 := by
  classical
  change (if ξ = ξ then 0 else (2 : ℝ) ^ (-(rayMeetDepth ξ ξ : ℝ))) = 0
  simp

/-- `boundaryDist` is symmetric. -/
theorem boundaryDist_comm (ξ η : Boundary3) : boundaryDist ξ η = boundaryDist η ξ := by
  by_cases h : ξ = η
  · subst h; rfl
  · rw [boundaryDist_of_ne h, boundaryDist_of_ne (Ne.symm h), rayMeetDepth_symm]

/-- `boundaryDist` is nonnegative. -/
theorem boundaryDist_nonneg (ξ η : Boundary3) : 0 ≤ boundaryDist ξ η := by
  by_cases h : ξ = η
  · subst h; simp
  · rw [boundaryDist_of_ne h]
    positivity

/-- `boundaryDist ξ η` is strictly positive for distinct rays `ξ ≠ η`. -/
theorem boundaryDist_pos_of_ne {ξ η : Boundary3} (hne : ξ ≠ η) : 0 < boundaryDist ξ η := by
  rw [boundaryDist_of_ne hne]
  positivity

/-- `boundaryDist ξ η = 0` if and only if `ξ = η`. -/
@[simp]
theorem boundaryDist_eq_zero {ξ η : Boundary3} : boundaryDist ξ η = 0 ↔ ξ = η := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact boundaryDist_self ξ⟩
  by_contra hne
  exact (boundaryDist_pos_of_ne hne).ne' h0

/-- Strong triangle (ultrametric) inequality on $\partial\mathbb{T}$. -/
theorem boundaryDist_ultrametric (ξ η ζ : Boundary3) :
    boundaryDist ξ ζ ≤ max (boundaryDist ξ η) (boundaryDist η ζ) := by
  by_cases h1 : ξ = ζ
  · subst h1
    rw [boundaryDist_self]
    exact le_max_of_le_left (boundaryDist_nonneg _ _)
  by_cases h2 : ξ = η
  · subst h2
    exact le_max_right _ _
  by_cases h3 : η = ζ
  · subst h3
    exact le_max_left _ _
  rw [boundaryDist_of_ne h1, boundaryDist_of_ne h2, boundaryDist_of_ne h3]
  set m := min (rayMeetDepth ξ η) (rayMeetDepth η ζ)
  have hm_le : m ≤ rayMeetDepth ξ ζ := by
    rw [le_rayMeetDepth_iff h1]
    exact (ray_eq_of_le_rayMeetDepth (min_le_left _ _)).trans
      (ray_eq_of_le_rayMeetDepth (min_le_right _ _))
  by_cases hmin : rayMeetDepth ξ η ≤ rayMeetDepth η ζ
  · have hm_eq : m = rayMeetDepth ξ η := min_eq_left hmin
    rw [hm_eq] at hm_le
    refine le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_)
    exact neg_le_neg (Nat.cast_le.mpr hm_le)
  · push Not at hmin
    have hm_eq : m = rayMeetDepth η ζ := min_eq_right hmin.le
    rw [hm_eq] at hm_le
    refine le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_)
    exact neg_le_neg (Nat.cast_le.mpr hm_le)

/-- Triangle inequality for `boundaryDist`. -/
theorem boundaryDist_triangle (ξ η ζ : Boundary3) :
    boundaryDist ξ ζ ≤ boundaryDist ξ η + boundaryDist η ζ :=
  (boundaryDist_ultrametric ξ η ζ).trans
    (max_le_add_of_nonneg (boundaryDist_nonneg ξ η) (boundaryDist_nonneg η ζ))

/-- `boundaryDist` is jointly Borel measurable on `Boundary3 × Boundary3`. -/
theorem measurable_boundaryDist : Measurable (Function.uncurry boundaryDist) := by
  classical
  have hdiag : MeasurableSet {p : Boundary3 × Boundary3 | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  have hstep (n : ℕ) : MeasurableSet {p : Boundary3 × Boundary3 | p.1 n = p.2 n} := by
    let _ : TopologicalSpace Tree3 := ⊥
    have _ : DiscreteTopology Tree3 := ⟨rfl⟩
    have hc1 : Continuous (fun p : Boundary3 × Boundary3 ↦ p.1 n) :=
      (continuous_apply n).comp (continuous_induced_dom.comp continuous_fst)
    have hc2 : Continuous (fun p : Boundary3 × Boundary3 ↦ p.2 n) :=
      (continuous_apply n).comp (continuous_induced_dom.comp continuous_snd)
    exact (isClosed_eq hc1 hc2).measurableSet
  have hfind : Measurable fun p : Boundary3 × Boundary3 ↦ rayMeetDepth p.1 p.2 := by
    refine measurable_to_countable fun p₀ ↦ ?_
    set k := rayMeetDepth p₀.1 p₀.2
    by_cases hk : k = 0
    · rw [hk]
      have heq : (fun p : Boundary3 × Boundary3 ↦ rayMeetDepth p.1 p.2) ⁻¹' {0} =
          {p : Boundary3 × Boundary3 | p.1 = p.2} ∪
            ({p : Boundary3 × Boundary3 | p.1 ≠ p.2} ∩
              {p : Boundary3 × Boundary3 | p.1 1 ≠ p.2 1}) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_union,
          Set.mem_inter_iff]
        by_cases h : p.1 = p.2
        · have hempty : {n : ℕ | p.1 (n + 1) ≠ p.2 (n + 1)} = ∅ := by ext n; simp [h]
          simp [h, rayMeetDepth]
        · simp only [h, false_or, ne_eq, not_false_eq_true, true_and]
          rw [← Nat.le_zero, ← not_iff_not, not_le, Nat.pos_iff_ne_zero,
            ← Nat.one_le_iff_ne_zero, le_rayMeetDepth_iff h 1]
          simp
      rw [heq]
      exact hdiag.union (hdiag.compl.inter (hstep 1).compl)
    · have heq : (fun p : Boundary3 × Boundary3 ↦ rayMeetDepth p.1 p.2) ⁻¹' {k} =
          {p : Boundary3 × Boundary3 | p.1 ≠ p.2} ∩
            ({p : Boundary3 × Boundary3 | p.1 k = p.2 k} ∩
              {p : Boundary3 × Boundary3 | p.1 (k + 1) ≠ p.2 (k + 1)}) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
        by_cases h : p.1 = p.2
        · rw [h]
          simp [rayMeetDepth, Ne.symm hk]
        · simp only [h, ne_eq, not_false_eq_true, true_and]
          refine ⟨fun hdepth ↦ ?_, fun ⟨heq_k, hne_k1⟩ ↦ ?_⟩
          · rw [← hdepth]
            exact ⟨ray_eq_of_le_rayMeetDepth le_rfl, rayMeetDepth_spec h⟩
          · refine le_antisymm ?_ ((le_rayMeetDepth_iff h k).mpr heq_k)
            exact Nat.sInf_le hne_k1
      rw [heq]
      exact hdiag.compl.inter ((hstep k).inter (hstep (k + 1)).compl)
  have hfun : Function.uncurry boundaryDist = fun p : Boundary3 × Boundary3 ↦
      if p.1 = p.2 then 0 else (2 : ℝ) ^ (-(rayMeetDepth p.1 p.2 : ℝ)) := by
    ext ⟨ξ, η⟩
    by_cases h : ξ = η
    · subst h; simp
    · simp [Function.uncurry, boundaryDist_of_ne h, h]
  rw [hfun]
  refine Measurable.ite hdiag measurable_const ?_
  exact measurable_const.pow ((measurable_from_top.comp hfind).neg)

end BoundaryGeometry

/-! ### 3. Uniform Boundary Measure and Non-Descendant Pair Integral -/

section UniformBoundaryMeasure

/-- The uniform Borel probability measure on $\partial\mathbb{T}$ (law of a non-backtracking
random walk starting at `root3`). -/
noncomputable def boundaryProb : Measure Boundary3 :=
  isTree_tree3.boundaryUniformMeasure isRegularOfDegree_tree3 (by norm_num) root3

/-- `boundaryProb` is a probability measure on `Boundary3`. -/
instance instIsProbabilityMeasureBoundaryProb : IsProbabilityMeasure boundaryProb :=
  isTree_tree3.instIsProbabilityMeasureBoundaryUniformMeasure isRegularOfDegree_tree3
    (by norm_num) root3

/-- On any non-root vertex $x \neq \varnothing$, the cylinder sector $\mathrm{sector}(x)$ has
uniform boundary mass $(3 \cdot 2^{|x| - 1})^{-1}$. -/
theorem boundaryProb_sector_ne_root {x : Tree3} (hx : x ≠ root3) :
    boundaryProb (isTree_tree3.boundarySector root3 x) =
      ENNReal.ofReal (((3 : ℝ) * (2 : ℝ) ^ (tree3.dist root3 x - 1))⁻¹) := by
  rw [boundaryProb, isTree_tree3.boundaryUniformMeasure_boundarySector,
    card_sphereFinset_tree3 (isTree_tree3.vertexLength_pos_of_ne hx).ne']
  rw [vertexLength_root3]
  have hpos : (0 : ℝ) < (3 : ℝ) * (2 : ℝ) ^ (tree3.dist root3 x - 1) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hpos]
  congr 1
  norm_cast

/-- Real-valued cylinder sector mass `(3 * 2 ^ (|x| - 1))⁻¹` for `x ≠ root3`. -/
theorem boundaryProb_sector_real_ne_root {x : Tree3} (hx : x ≠ root3) :
    boundaryProb.real (isTree_tree3.boundarySector root3 x) =
      ((3 : ℝ) * (2 : ℝ) ^ (tree3.dist root3 x - 1))⁻¹ := by
  rw [Measure.real, boundaryProb_sector_ne_root hx, ENNReal.toReal_ofReal (by positivity)]

/-- If $x$ and $y$ are not ancestors of each other relative to `root3`, then any rays
$\xi \in \mathrm{sector}(x)$ and $\eta \in \mathrm{sector}(y)$ are distinct, and their confluence
depth satisfies $2 |\xi \wedge \eta| + d(x, y) = |x| + |y|$. -/
theorem rayMeetDepth_nonDescendant {x y : Tree3}
    (hxy : ¬ isTree_tree3.IsAncestor root3 x y)
    (hyx : ¬ isTree_tree3.IsAncestor root3 y x)
    {ξ η : Boundary3} (hξ : RayPasses ξ x) (hη : RayPasses η y) :
    ξ ≠ η ∧
      2 * rayMeetDepth ξ η + tree3.dist x y = tree3.dist root3 x + tree3.dist root3 y := by
  have hdisj := isTree_tree3.disjoint_boundarySector_of_not_isAncestor (o := root3) hxy hyx
  have hne : ξ ≠ η := fun heq ↦ Set.disjoint_left.mp hdisj hξ (heq ▸ hη)
  refine ⟨hne, ?_⟩
  set d := rayMeetDepth ξ η
  set w := rayMeetVertex ξ η
  have hdx : d < tree3.dist root3 x := by
    by_contra hge
    push Not at hge
    have heq : x = η (tree3.dist root3 x) :=
      ((rayPasses_iff ξ x).mp hξ).symm.trans (ray_eq_of_le_rayMeetDepth hge)
    have hle : tree3.dist root3 x ≤ tree3.dist root3 y := by
      by_contra hlt
      push Not at hlt
      have heq' : y = ξ (tree3.dist root3 y) :=
        ((rayPasses_iff η y).mp hη).symm.trans
          (ray_eq_of_le_rayMeetDepth (le_trans (Nat.le_of_lt hlt) hge)).symm
      apply hyx
      rw [← (rayPasses_iff ξ x).mp hξ, heq']
      exact ξ.isAncestor_apply_of_le (Nat.le_of_lt hlt)
    apply hxy
    rw [← (rayPasses_iff η y).mp hη, heq]
    exact η.isAncestor_apply_of_le hle
  have hdy : d < tree3.dist root3 y := by
    by_contra hge
    push Not at hge
    have heq : y = ξ (tree3.dist root3 y) :=
      ((rayPasses_iff η y).mp hη).symm.trans (ray_eq_of_le_rayMeetDepth hge).symm
    apply hyx
    rw [← (rayPasses_iff ξ x).mp hξ, heq]
    exact ξ.isAncestor_apply_of_le (by omega)
  have hwx : isTree_tree3.IsAncestor root3 w x := by
    dsimp [w, rayMeetVertex]
    rw [← (rayPasses_iff ξ x).mp hξ]
    exact ξ.isAncestor_apply_of_le hdx.le
  have hwy : isTree_tree3.IsAncestor root3 w y := by
    have hw_eq : w = η d :=
      (ray_eq_of_le_rayMeetDepth le_rfl : ξ d = η d)
    rw [hw_eq, ← (rayPasses_iff η y).mp hη]
    exact η.isAncestor_apply_of_le hdy.le
  have hdist_wx : tree3.dist root3 w + tree3.dist w x = tree3.dist root3 x :=
    isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hwx
  have hdist_wy : tree3.dist root3 w + tree3.dist w y = tree3.dist root3 y :=
    isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hwy
  have hw_d : tree3.dist root3 w = d := dist_root3_rayMeetVertex ξ η
  have hmem_w : w ∈ (isTree_tree3.uniquePath x y).support := by
    let p₁ := (isTree_tree3.uniquePath w x).reverse
    let p₂ := isTree_tree3.uniquePath w y
    have hp₁_path : p₁.IsPath := (isTree_tree3.uniquePath_isPath w x).reverse
    have hp₂_path : p₂.IsPath := isTree_tree3.uniquePath_isPath w y
    have hnodup : (p₁.append p₂).support.Nodup := by
      rw [Walk.support_append, List.nodup_append]
      refine ⟨hp₁_path.support_nodup, hp₂_path.support_nodup.tail, fun z hz₁ z' hz₂ hzz ↦ ?_⟩
      rw [Walk.support_reverse, List.mem_reverse] at hz₁
      have hz'_mem : z' ∈ p₂.support := List.mem_of_mem_tail hz₂
      have hz₂_mem : z ∈ p₂.support := hzz ▸ hz'_mem
      have hzw : z ≠ w := by
        intro h
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hz₂
        rw [List.getElem_tail] at hget
        have hlen : 0 < p₂.support.length := List.length_pos_of_ne_nil (Walk.support_ne_nil p₂)
        have h0 : p₂.support[0]'hlen = w := by
          rw [← List.head_eq_getElem_zero]
          exact Walk.head_support p₂
        have hinj := hp₂_path.support_nodup.getElem_inj_iff.mp
          (h0.trans (h.symm.trans (hzz.trans hget.symm)))
        omega
      have hz_w_x : tree3.dist w z + tree3.dist z x = tree3.dist w x :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz₁
      have hz_w_y : tree3.dist w z + tree3.dist z y = tree3.dist w y :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mp hz₂_mem
      have htri_z : tree3.dist root3 z ≤ tree3.dist root3 w + tree3.dist w z :=
        isTree_tree3.connected.dist_triangle
      have htri_x : tree3.dist root3 x ≤ tree3.dist root3 z + tree3.dist z x :=
        isTree_tree3.connected.dist_triangle
      have hz_anc_x : isTree_tree3.IsAncestor root3 z x :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have htri_y : tree3.dist root3 y ≤ tree3.dist root3 z + tree3.dist z y :=
        isTree_tree3.connected.dist_triangle
      have hz_anc_y : isTree_tree3.IsAncestor root3 z y :=
        isTree_tree3.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
      have hdz : d + 1 ≤ tree3.dist root3 z := by
        have hpos : 0 < tree3.dist w z :=
          isTree_tree3.connected.pos_dist_of_ne (Ne.symm hzw)
        omega
      have hξ_z : ξ (tree3.dist root3 z) = z := by
        rw [← vertexLength_root3]
        exact (ξ.eq_of_isAncestor_apply ((rayPasses_iff ξ x).mp hξ ▸ hz_anc_x)).symm
      have hη_z : η (tree3.dist root3 z) = z := by
        rw [← vertexLength_root3]
        exact (η.eq_of_isAncestor_apply ((rayPasses_iff η y).mp hη ▸ hz_anc_y)).symm
      exact rayMeetDepth_spec hne (ξ.eq_of_apply_eq η hdz (hξ_z.trans hη_z.symm))
    have hpath : (p₁.append p₂).IsPath := Walk.IsPath.mk' hnodup
    rw [← isTree_tree3.uniquePath_eq_of_isPath hpath, Walk.support_append, List.mem_append]
    exact Or.inl p₁.end_mem_support
  have hdist_xy := isTree_tree3.dist_add_dist_eq_of_mem_uniquePath_support hmem_w
  rw [SimpleGraph.dist_comm (G := tree3)] at hdist_xy
  omega

/-- On the product of boundary sectors of two non-descendant vertices $x, y \in \mathbb{T}$,
the integral of $d(\xi, \eta)^{-2}$ against $\mathbb{P} \otimes \mathbb{P}$ equals
$\frac{4}{9} \cdot 2^{-d(x, y)}$. -/
theorem nonDescendant_sector_lintegral {x y : Tree3}
    (hxy : ¬ isTree_tree3.IsAncestor root3 x y)
    (hyx : ¬ isTree_tree3.IsAncestor root3 y x) :
    ∫⁻ p in isTree_tree3.boundarySector root3 x ×ˢ isTree_tree3.boundarySector root3 y,
      ENNReal.ofReal ((boundaryDist p.1 p.2)⁻¹ ^ 2) ∂(boundaryProb.prod boundaryProb) =
      ENNReal.ofReal ((4 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
  have hx0 : x ≠ root3 := fun h ↦ hxy (h ▸ isTree_tree3.isAncestor_root root3 y)
  have hy0 : y ≠ root3 := fun h ↦ hyx (h ▸ isTree_tree3.isAncestor_root root3 x)
  have hconst : Set.EqOn
      (fun p : Boundary3 × Boundary3 ↦ ENNReal.ofReal ((boundaryDist p.1 p.2)⁻¹ ^ 2))
      (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((tree3.dist root3 x + tree3.dist root3 y : ℝ) -
        (tree3.dist x y : ℝ))))
      (isTree_tree3.boundarySector root3 x ×ˢ isTree_tree3.boundarySector root3 y) := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    obtain ⟨hne, hdepth⟩ := rayMeetDepth_nonDescendant hxy hyx hξ hη
    dsimp only at hne hdepth ⊢
    congr 1
    rw [boundaryDist_of_ne hne, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    have hdepth_real : (2 : ℝ) * (rayMeetDepth ξ η : ℝ) + (tree3.dist x y : ℝ) =
        (tree3.dist root3 x : ℝ) + (tree3.dist root3 y : ℝ) := by exact_mod_cast hdepth
    push_cast at hdepth_real ⊢
    linarith
  rw [setLIntegral_congr_fun
    ((isTree_tree3.measurableSet_boundarySector root3 x).prod
      (isTree_tree3.measurableSet_boundarySector root3 y)) hconst,
    setLIntegral_const, Measure.prod_prod,
    boundaryProb_sector_ne_root hx0, boundaryProb_sector_ne_root hy0,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hdx_pos : 1 ≤ tree3.dist root3 x := by
    rw [← vertexLength_root3]
    exact isTree_tree3.vertexLength_pos_of_ne hx0
  have hdy_pos : 1 ≤ tree3.dist root3 y := by
    rw [← vertexLength_root3]
    exact isTree_tree3.vertexLength_pos_of_ne hy0
  have hp1 : (2 : ℝ) ^ (tree3.dist root3 x - 1) =
      (2 : ℝ) ^ ((tree3.dist root3 x : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hdx_pos, Nat.cast_one]
  have hp2 : (2 : ℝ) ^ (tree3.dist root3 y - 1) =
      (2 : ℝ) ^ ((tree3.dist root3 y : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hdy_pos, Nat.cast_one]
  rw [hp1, hp2]
  calc (2 : ℝ) ^ ((tree3.dist root3 x : ℝ) + (tree3.dist root3 y : ℝ) - (tree3.dist x y : ℝ)) *
        (((3 : ℝ) * (2 : ℝ) ^ ((tree3.dist root3 x : ℝ) - 1))⁻¹ *
          ((3 : ℝ) * (2 : ℝ) ^ ((tree3.dist root3 y : ℝ) - 1))⁻¹)
      = ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹) *
          ((2 : ℝ) ^ ((tree3.dist root3 x : ℝ) + (tree3.dist root3 y : ℝ) - (tree3.dist x y : ℝ)) *
            ((2 : ℝ) ^ (-((tree3.dist root3 x : ℝ) - 1)) *
              (2 : ℝ) ^ (-((tree3.dist root3 y : ℝ) - 1)))) := by
        rw [mul_inv, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        ring
    _ = ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹) *
          (2 : ℝ) ^ (((tree3.dist root3 x : ℝ) + (tree3.dist root3 y : ℝ) - (tree3.dist x y : ℝ)) +
            (-((tree3.dist root3 x : ℝ) - 1) + -((tree3.dist root3 y : ℝ) - 1))) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹) * (2 : ℝ) ^ ((2 : ℝ) - (tree3.dist x y : ℝ)) := by
        ring_nf
    _ = ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹) * ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ))) := by
        rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = (4 / 9 : ℝ) * (2 : ℝ) ^ (-(tree3.dist x y : ℝ)) := by
        ring_nf

end UniformBoundaryMeasure

end Papers.arxiv_2310_09286
