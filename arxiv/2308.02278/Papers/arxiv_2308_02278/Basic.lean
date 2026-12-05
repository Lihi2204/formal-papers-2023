module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyu Lei, Jiayu Zhang, and Yinyu Ye,
   "Blessing of High-Order Dimensionality: from Non-Convex to Convex Optimization for Sensor
   Network Localization", arXiv:2308.02278v1 (v1), https://arxiv.org/abs/2308.02278v1. Original
   paper copyright (c) 2023 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Sensor Network Localization Basics, Loss Functions, Rigidity, and Non-Convexity Landscapes

Foundational definitions and landscape results for the Sensor Network Localization (SNL) problem
on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Bipartite sensor-anchor graphs**: `Papers.arxiv_2308_02278.IsSensorAnchorGraph`,
  `Papers.arxiv_2308_02278.IsSensorAnchorGraph.edge_bipartition`,
  `Papers.arxiv_2308_02278.sensorEdges`, `Papers.arxiv_2308_02278.anchorEdges`.
* **Frameworks, SNL problems, and dimension augmentation**: `Papers.arxiv_2308_02278.sym2Dist`,
  `Papers.arxiv_2308_02278.SnlFramework`, `Papers.arxiv_2308_02278.SnlProblem`,
  `Papers.arxiv_2308_02278.SnlProblem.IsSnlSolution`,
  `Papers.arxiv_2308_02278.SnlProblem.snlSolutionSet`,
  `Papers.arxiv_2308_02278.SnlFramework.toSnlProblem`, `Papers.arxiv_2308_02278.embedDim`,
  `Papers.arxiv_2308_02278.projectDim`, `Papers.arxiv_2308_02278.SnlProblem.augmentDim`,
  `Papers.arxiv_2308_02278.unitDiskGraph`, `Papers.arxiv_2308_02278.unitDiskFramework`,
  `Papers.arxiv_2308_02278.unitDiskProblem`.
* **SNL loss functions and rigidity**: `Papers.arxiv_2308_02278.SnlProblem.snlLoss`,
  `Papers.arxiv_2308_02278.SnlProblem.snlLossTwoOne`,
  `Papers.arxiv_2308_02278.SnlProblem.snlLoss_two_one_eq`,
  `Papers.arxiv_2308_02278.SnlFramework.loss`,
  `Papers.arxiv_2308_02278.SnlProblem.snlLoss_nonneg`,
  `Papers.arxiv_2308_02278.SnlProblem.snlLoss_continuous`,
  `Papers.arxiv_2308_02278.SnlProblem.snlLoss_eq_zero_iff_isSnlSolution`,
  `Papers.arxiv_2308_02278.SnlFramework.loss_sensorPos_eq_zero`,
  `Papers.arxiv_2308_02278.SnlFramework.isLocalMin_loss_sensorPos`,
  `Papers.arxiv_2308_02278.SnlProblem.augmentedLoss`,
  `Papers.arxiv_2308_02278.SnlProblem.not_convexOn_augmentDim_of_not_convexOn`,
  `Papers.arxiv_2308_02278.SnlFramework.IsLocallyRigid`,
  `Papers.arxiv_2308_02278.SnlFramework.IsGloballyRigid`,
  `Papers.arxiv_2308_02278.SnlFramework.IsUniversallyRigid`.
* **Landscape examples and non-convexity criterion**:
  `Papers.arxiv_2308_02278.setOf_oneTermAnchorLoss_eq_sphere`, `Papers.arxiv_2308_02278.vec2`,
  `Papers.arxiv_2308_02278.threeAnchorOneSensorFramework`,
  `Papers.arxiv_2308_02278.isGloballyRigid_threeAnchorOneSensor`,
  `Papers.arxiv_2308_02278.not_convexOn_loss_threeAnchorOneSensor`,
  `Papers.arxiv_2308_02278.isLocalMin_loss_threeAnchorOneSensor_alt`,
  `Papers.arxiv_2308_02278.not_convexOn_loss_of_two_mul_sum_sensorDist_gt`,
  `Papers.arxiv_2308_02278.fourAnchorTwoSensorAnchors`,
  `Papers.arxiv_2308_02278.fourAnchorTwoSensorSensors`,
  `Papers.arxiv_2308_02278.convexOn_loss_fourAnchorTwoSensor_small`,
  `Papers.arxiv_2308_02278.not_convexOn_loss_fourAnchorTwoSensor_large`,
  `Papers.arxiv_2308_02278.fourAnchorTwoSensor_edge_addition_example`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02278v1`):

* Section 2 (lines 251–277): `IsSensorAnchorGraph`, `sensorEdges`, `anchorEdges`.
* Section 2 (`\label{solve_the_SNL_problem}`, lines 261–304): `sym2Dist`, `SnlFramework`,
  `SnlProblem`, `SnlProblem.IsSnlSolution`, `SnlProblem.snlSolutionSet`,
  `SnlFramework.toSnlProblem`, `embedDim`, `projectDim`, `SnlProblem.augmentDim`, `unitDiskGraph`,
  `unitDiskFramework`, `unitDiskProblem`.
* Section 2 (`\label{loss function with parameter bc}`, `\label{loss_function}`, lines 305–328):
  `SnlProblem.snlLoss`, `SnlProblem.snlLossTwoOne`, `SnlFramework.loss`,
  `SnlFramework.IsLocallyRigid`, `SnlFramework.IsGloballyRigid`,
  `SnlFramework.IsUniversallyRigid`.
* Section 3.1 (`\label{one_term_loss_function}`, lines 352–386):
  `setOf_oneTermAnchorLoss_eq_sphere`, `vec2`, `norm_vec2_sub_sq`,
  `threeAnchorOneSensorFramework`, `snlLossTwoOne_threeAnchorOneSensor`,
  `isGloballyRigid_threeAnchorOneSensor`, `not_convexOn_loss_threeAnchorOneSensor`,
  `isLocalMin_loss_threeAnchorOneSensor_alt`.
* Section 3.2 (Lemma `\label{lemma_of_main_theorem_sufficient_condition_of_non_convex}`,
  lines 418–440): `not_convexOn_loss_of_two_mul_sum_sensorDist_gt`.
* Section 3.2 (4-anchor 2-sensor edge-addition example, lines 582–631):
  `fourAnchorTwoSensorAnchors`, `fourAnchorTwoSensorSensors`,
  `convexOn_loss_fourAnchorTwoSensor_small`, `fourAnchorTwoSensor_large_midpoint_ineq`,
  `not_convexOn_loss_fourAnchorTwoSensor_large`, `fourAnchorTwoSensor_edge_addition_example`.
* Section 3.3 (`\label{new_loss_function_with_augmented_dimension}`, lines 660–670):
  `SnlProblem.augmentedLoss`, `SnlProblem.snlLoss_augmentDim_embedDim`,
  `SnlProblem.not_convexOn_augmentDim_of_not_convexOn`,
  `SnlProblem.not_convexOn_augmentedLoss_of_not_convexOn`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02278

/-! ### Bipartite sensor-anchor graphs -/

/-- A simple graph on `Fin n ⊕ Fin m` (with `n` sensors on the left and `m` anchors on the right)
is a sensor-anchor graph if there are no edges between two anchors. -/
def IsSensorAnchorGraph {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) : Prop :=
  ∀ i₁ i₂ : Fin m, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂)

/-- Definitional unfolding of `Papers.arxiv_2308_02278.IsSensorAnchorGraph`. -/
theorem isSensorAnchorGraph_def {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) :
    IsSensorAnchorGraph G = ∀ i₁ i₂ : Fin m, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂) :=
  rfl

/-- Characterization of `Papers.arxiv_2308_02278.IsSensorAnchorGraph`. -/
@[simp, grind =]
theorem isSensorAnchorGraph_iff {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)} :
    IsSensorAnchorGraph G ↔ ∀ i₁ i₂ : Fin m, ¬ G.Adj (Sum.inr i₁) (Sum.inr i₂) :=
  Iff.rfl

/-- Every edge of a sensor-anchor graph is either a sensor-sensor edge `s(inl i, inl j)` with
`i ≠ j` or an anchor-sensor edge `s(inr i, inl j)`. -/
theorem IsSensorAnchorGraph.edge_bipartition {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    (hG : IsSensorAnchorGraph G) {e : Sym2 (Fin n ⊕ Fin m)} (he : e ∈ G.edgeSet) :
    (∃ i j : Fin n, i ≠ j ∧ G.Adj (Sum.inl i) (Sum.inl j) ∧ e = s(Sum.inl i, Sum.inl j)) ∨
    (∃ (i : Fin m) (j : Fin n), G.Adj (Sum.inr i) (Sum.inl j) ∧ e = s(Sum.inr i, Sum.inl j)) := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    rcases u with i | i <;> rcases v with j | j
    · refine Or.inl ⟨i, j, ?_, he, rfl⟩
      intro hij
      subst hij
      exact G.irrefl he
    · exact Or.inr ⟨j, i, G.adj_symm he, Sym2.eq_swap⟩
    · exact Or.inr ⟨i, j, he, rfl⟩
    · exact False.elim (hG i j he)

/-- Unordered sensor-sensor edges `N_x = {{i, j} | G.Adj (inl i) (inl j)}` of a graph on
`Fin n ⊕ Fin m`. -/
noncomputable def sensorEdges {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) :
    Finset (Sym2 (Fin n)) :=
  @Finset.filter (Sym2 (Fin n))
    (Sym2.lift ⟨fun i j ↦ G.Adj (Sum.inl i) (Sum.inl j), fun _ _ ↦ propext (G.adj_comm _ _)⟩)
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_sensorEdges_iff {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) (i j : Fin n) :
    s(i, j) ∈ sensorEdges G ↔ G.Adj (Sum.inl i) (Sum.inl j) := by
  classical
  simp [sensorEdges]

/-- Every element of `sensorEdges G` is non-diagonal, since `G` is loopless. -/
theorem not_isDiag_of_mem_sensorEdges {n m : ℕ} {G : SimpleGraph (Fin n ⊕ Fin m)}
    {e : Sym2 (Fin n)} (he : e ∈ sensorEdges G) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ i j =>
    rw [mem_sensorEdges_iff] at he
    rw [Sym2.mk_isDiag_iff]
    rintro rfl
    exact G.irrefl he

/-- Ordered anchor-sensor edges `N_a = {(i, j) | G.Adj (inr i) (inl j)}` of a graph on
`Fin n ⊕ Fin m`. -/
noncomputable def anchorEdges {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) :
    Finset (Fin m × Fin n) :=
  @Finset.filter (Fin m × Fin n) (fun e ↦ G.Adj (Sum.inr e.1) (Sum.inl e.2))
    (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_anchorEdges_iff {n m : ℕ} (G : SimpleGraph (Fin n ⊕ Fin m)) (e : Fin m × Fin n) :
    e ∈ anchorEdges G ↔ G.Adj (Sum.inr e.1) (Sum.inl e.2) := by
  classical
  simp [anchorEdges]

/-! ### Frameworks, SNL problems, and dimension augmentation -/

/-- Euclidean distance between the two endpoints of an unordered sensor pair `e : Sym2 (Fin n)`. -/
noncomputable def sym2Dist {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d))
    (e : Sym2 (Fin n)) : ℝ :=
  Sym2.lift ⟨fun i j ↦ ‖x i - x j‖, fun i j ↦ norm_sub_rev (x i) (x j)⟩ e

@[simp, grind =]
theorem sym2Dist_mk {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    sym2Dist x s(i, j) = ‖x i - x j‖ :=
  rfl

/-- `sym2Dist` is always nonnegative. -/
theorem sym2Dist_nonneg {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (e : Sym2 (Fin n)) :
    0 ≤ sym2Dist x e := by
  induction e using Sym2.ind with
  | _ i j => exact norm_nonneg (x i - x j)

/-- A sensor-anchor framework in `EuclideanSpace ℝ (Fin d)` consisting of a sensor-anchor graph,
sensor positions, and anchor positions. -/
@[ext]
structure SnlFramework (n m d : ℕ) where
  /-- Underlying bipartite sensor-anchor graph. -/
  graph : SimpleGraph (Fin n ⊕ Fin m)
  /-- Absence of edges between anchors. -/
  no_anchor_adj : IsSensorAnchorGraph graph
  /-- Positions of the `n` sensors in `EuclideanSpace ℝ (Fin d)`. -/
  sensorPos : Fin n → EuclideanSpace ℝ (Fin d)
  /-- Positions of the `m` anchors in `EuclideanSpace ℝ (Fin d)`. -/
  anchorPos : Fin m → EuclideanSpace ℝ (Fin d)

/-- Combined vertex embedding `Fin n ⊕ Fin m → EuclideanSpace ℝ (Fin d)` of a framework. -/
def SnlFramework.vertexPos {n m d : ℕ} (F : SnlFramework n m d) :
    Fin n ⊕ Fin m → EuclideanSpace ℝ (Fin d) :=
  Sum.elim F.sensorPos F.anchorPos

@[simp]
theorem SnlFramework.vertexPos_inl {n m d : ℕ} (F : SnlFramework n m d) (j : Fin n) :
    F.vertexPos (Sum.inl j) = F.sensorPos j :=
  rfl

@[simp]
theorem SnlFramework.vertexPos_inr {n m d : ℕ} (F : SnlFramework n m d) (i : Fin m) :
    F.vertexPos (Sum.inr i) = F.anchorPos i :=
  rfl

/-- A sensor network localization (SNL) problem in `EuclideanSpace ℝ (Fin d)` given by a
sensor-anchor graph, nonnegative sensor-sensor and anchor-sensor target distances, and fixed
anchor positions. -/
@[ext]
structure SnlProblem (n m d : ℕ) where
  /-- Underlying sensor-anchor graph. -/
  graph : SimpleGraph (Fin n ⊕ Fin m)
  /-- Absence of edges between anchors. -/
  no_anchor_adj : IsSensorAnchorGraph graph
  /-- Target distances on sensor-sensor pairs. -/
  sensorDist : Sym2 (Fin n) → ℝ
  /-- Nonnegativity of sensor-sensor target distances on active edges. -/
  sensorDist_nonneg : ∀ e ∈ sensorEdges graph, 0 ≤ sensorDist e
  /-- Target distances on anchor-sensor pairs. -/
  anchorDist : Fin m × Fin n → ℝ
  /-- Nonnegativity of anchor-sensor target distances on active edges. -/
  anchorDist_nonneg : ∀ e ∈ anchorEdges graph, 0 ≤ anchorDist e
  /-- Known positions of the `m` anchors in `EuclideanSpace ℝ (Fin d)`. -/
  anchorPos : Fin m → EuclideanSpace ℝ (Fin d)

/-- A configuration `x` of `n` sensors solves an SNL problem `P` if it realizes all active
anchor-sensor and sensor-sensor target distances. -/
def SnlProblem.IsSnlSolution {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ e ∈ anchorEdges P.graph, ‖P.anchorPos e.1 - x e.2‖ = P.anchorDist e) ∧
    (∀ e ∈ sensorEdges P.graph, sym2Dist x e = P.sensorDist e)

/-- Definitional unfolding of `SnlProblem.IsSnlSolution`. -/
theorem SnlProblem.isSnlSolution_def {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.IsSnlSolution x =
      ((∀ e ∈ anchorEdges P.graph, ‖P.anchorPos e.1 - x e.2‖ = P.anchorDist e) ∧
        (∀ e ∈ sensorEdges P.graph, sym2Dist x e = P.sensorDist e)) :=
  rfl

/-- Adjacency-level characterization of `SnlProblem.IsSnlSolution`. -/
theorem SnlProblem.isSnlSolution_iff_adj {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.IsSnlSolution x ↔
      (∀ (i : Fin m) (j : Fin n), P.graph.Adj (Sum.inr i) (Sum.inl j) →
        ‖P.anchorPos i - x j‖ = P.anchorDist (i, j)) ∧
      (∀ i j : Fin n, P.graph.Adj (Sum.inl i) (Sum.inl j) →
        ‖x i - x j‖ = P.sensorDist s(i, j)) := by
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨fun i j hij ↦ ha (i, j) (by simp [hij]), fun i j hij ↦ ?_⟩
    simpa using hs s(i, j) (by simp [hij])
  · rintro ⟨ha, hs⟩
    refine ⟨fun e he ↦ ha e.1 e.2 (by simpa using he), fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ i j => exact hs i j (by simpa using he)

/-- Solution set `S(ξ_d)` of an SNL problem `P`. -/
def SnlProblem.snlSolutionSet {n m d : ℕ} (P : SnlProblem n m d) :
    Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
  {x | P.IsSnlSolution x}

@[simp, grind =]
theorem SnlProblem.mem_snlSolutionSet_iff {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    x ∈ P.snlSolutionSet ↔ P.IsSnlSolution x :=
  Iff.rfl

/-- The SNL problem generated by a framework `F`, taking Euclidean distances from `F`. -/
noncomputable def SnlFramework.toSnlProblem {n m d : ℕ} (F : SnlFramework n m d) :
    SnlProblem n m d where
  graph := F.graph
  no_anchor_adj := F.no_anchor_adj
  sensorDist := sym2Dist F.sensorPos
  sensorDist_nonneg e _ := sym2Dist_nonneg F.sensorPos e
  anchorDist e := ‖F.anchorPos e.1 - F.sensorPos e.2‖
  anchorDist_nonneg _ _ := norm_nonneg _
  anchorPos := F.anchorPos

@[simp]
theorem SnlFramework.toSnlProblem_graph {n m d : ℕ} (F : SnlFramework n m d) :
    F.toSnlProblem.graph = F.graph :=
  rfl

@[simp]
theorem SnlFramework.toSnlProblem_sensorDist {n m d : ℕ} (F : SnlFramework n m d) :
    F.toSnlProblem.sensorDist = sym2Dist F.sensorPos :=
  rfl

@[simp]
theorem SnlFramework.toSnlProblem_anchorDist {n m d : ℕ} (F : SnlFramework n m d)
    (e : Fin m × Fin n) :
    F.toSnlProblem.anchorDist e = ‖F.anchorPos e.1 - F.sensorPos e.2‖ :=
  rfl

@[simp]
theorem SnlFramework.toSnlProblem_anchorPos {n m d : ℕ} (F : SnlFramework n m d) :
    F.toSnlProblem.anchorPos = F.anchorPos :=
  rfl

/-- A framework's own sensor positions always solve its generated SNL problem. -/
theorem SnlFramework.isSnlSolution_toSnlProblem_sensorPos {n m d : ℕ} (F : SnlFramework n m d) :
    F.toSnlProblem.IsSnlSolution F.sensorPos :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Any SNL problem with the same graph and anchor positions solved by `F.sensorPos` agrees with
`F.toSnlProblem` on all active sensor-sensor and anchor-sensor edges. -/
theorem SnlFramework.eqOn_toSnlProblem_of_isSnlSolution {n m d : ℕ} (F : SnlFramework n m d)
    {P : SnlProblem n m d} (hG : P.graph = F.graph) (ha : P.anchorPos = F.anchorPos)
    (hsol : P.IsSnlSolution F.sensorPos) :
    (∀ e ∈ sensorEdges F.graph, P.sensorDist e = F.toSnlProblem.sensorDist e) ∧
      (∀ e ∈ anchorEdges F.graph, P.anchorDist e = F.toSnlProblem.anchorDist e) := by
  rcases hsol with ⟨hanc, hsen⟩
  refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have heP : e ∈ sensorEdges P.graph := hG ▸ he
    exact (hsen e heP).symm
  · have heP : e ∈ anchorEdges P.graph := hG ▸ he
    rw [← hanc e heP, ha, F.toSnlProblem_anchorDist]

/-- Isometric zero-padding embedding from `EuclideanSpace ℝ (Fin d)` to
`EuclideanSpace ℝ (Fin d')` for `d ≤ d'`. -/
noncomputable def embedDim {d d' : ℕ} (hd : d ≤ d') :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d') :=
  LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hd)

@[simp]
theorem embedDim_apply_castLE {d d' : ℕ} (hd : d ≤ d') (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : embedDim hd x (Fin.castLE hd k) = x k := by
  change Function.extend (Fin.castLEEmb hd) x.ofLp 0 (Fin.castLEEmb hd k) = x k
  exact (Fin.castLEEmb hd).injective.extend_apply x.ofLp 0 k

/-- Coordinates of `embedDim hd x` beyond index `d` vanish. -/
theorem embedDim_apply_of_le {d d' : ℕ} (hd : d ≤ d') (x : EuclideanSpace ℝ (Fin d))
    {k : Fin d'} (hk : d ≤ (k : ℕ)) : embedDim hd x k = 0 := by
  refine LinearIsometry.piLpExtendByZero_apply_eq_zero ?_ x
  rintro ⟨i, hi⟩
  have hlt : (i : ℕ) < d := i.isLt
  have hEq : (i : ℕ) = (k : ℕ) := congrArg Fin.val hi
  omega

/-- Coordinate-wise distance preservation for `embedDim`. -/
theorem norm_embedDim_sub {d d' : ℕ} (hd : d ≤ d') (x y : EuclideanSpace ℝ (Fin d)) :
    ‖embedDim hd x - embedDim hd y‖ = ‖x - y‖ := by
  rw [← map_sub, (embedDim hd).norm_map]

/-- `sym2Dist` is preserved under `embedDim`. -/
@[simp]
theorem sym2Dist_comp_embedDim {n d d' : ℕ} (hd : d ≤ d')
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (e : Sym2 (Fin n)) :
    sym2Dist (fun j ↦ embedDim hd (x j)) e = sym2Dist x e := by
  induction e using Sym2.ind with
  | _ i j => simp [norm_embedDim_sub]

/-- Continuous linear projection from `EuclideanSpace ℝ (Fin d')` onto the first `d` coordinates
for `d ≤ d'`. -/
noncomputable def projectDim {d d' : ℕ} (hd : d ≤ d') :
    EuclideanSpace ℝ (Fin d') →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 fun k ↦ y (Fin.castLE hd k)
  map_add' y₁ y₂ := by ext k; simp
  map_smul' c y := by ext k; simp
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp ?_
    exact continuous_pi fun k ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d' ↦ ℝ) (Fin.castLE hd k))

@[simp]
theorem projectDim_apply {d d' : ℕ} (hd : d ≤ d') (y : EuclideanSpace ℝ (Fin d'))
    (k : Fin d) : projectDim hd y k = y (Fin.castLE hd k) :=
  rfl

@[simp]
theorem projectDim_embedDim {d d' : ℕ} (hd : d ≤ d') (x : EuclideanSpace ℝ (Fin d)) :
    projectDim hd (embedDim hd x) = x := by
  ext k
  simp

/-- Direct dimension augmentation of an SNL problem from dimension `d` to `d'` (`d ≤ d'`) by
zero-padding the anchor positions. -/
noncomputable def SnlProblem.augmentDim {n m d : ℕ} (P : SnlProblem n m d) {d' : ℕ}
    (hd : d ≤ d') : SnlProblem n m d' where
  graph := P.graph
  no_anchor_adj := P.no_anchor_adj
  sensorDist := P.sensorDist
  sensorDist_nonneg := P.sensorDist_nonneg
  anchorDist := P.anchorDist
  anchorDist_nonneg := P.anchorDist_nonneg
  anchorPos i := embedDim hd (P.anchorPos i)

@[simp]
theorem SnlProblem.augmentDim_graph {n m d d' : ℕ} (P : SnlProblem n m d) (hd : d ≤ d') :
    (P.augmentDim hd).graph = P.graph :=
  rfl

@[simp]
theorem SnlProblem.augmentDim_sensorDist {n m d d' : ℕ} (P : SnlProblem n m d) (hd : d ≤ d') :
    (P.augmentDim hd).sensorDist = P.sensorDist :=
  rfl

@[simp]
theorem SnlProblem.augmentDim_anchorDist {n m d d' : ℕ} (P : SnlProblem n m d) (hd : d ≤ d') :
    (P.augmentDim hd).anchorDist = P.anchorDist :=
  rfl

@[simp]
theorem SnlProblem.augmentDim_anchorPos {n m d d' : ℕ} (P : SnlProblem n m d) (hd : d ≤ d')
    (i : Fin m) : (P.augmentDim hd).anchorPos i = embedDim hd (P.anchorPos i) :=
  rfl

/-- An embedded configuration solves `P.augmentDim hd` if and only if the original configuration
solves `P`. -/
theorem SnlProblem.isSnlSolution_augmentDim_embedDim_iff {n m d d' : ℕ} (P : SnlProblem n m d)
    (hd : d ≤ d') (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (P.augmentDim hd).IsSnlSolution (fun j ↦ embedDim hd (x j)) ↔ P.IsSnlSolution x := by
  simp only [SnlProblem.isSnlSolution_def, SnlProblem.augmentDim_graph,
    SnlProblem.augmentDim_anchorPos, SnlProblem.augmentDim_anchorDist,
    SnlProblem.augmentDim_sensorDist, norm_embedDim_sub, sym2Dist_comp_embedDim]

/-! ### Unit-disk graphs and frameworks -/

/-- The unit-disk sensor-anchor graph with communication radius `r`, anchor positions `a`, and
sensor positions `s`. -/
def unitDiskGraph {n m d : ℕ} (r : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => i ≠ j ∧ ‖s i - s j‖ ≤ r
    | Sum.inl j, Sum.inr i => ‖a i - s j‖ ≤ r
    | Sum.inr i, Sum.inl j => ‖a i - s j‖ ≤ r
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j
    · exact ⟨h.1.symm, by simpa only [norm_sub_rev] using h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | i
    · exact h.1 rfl
    · exact h⟩

@[simp]
theorem unitDiskGraph_adj_inl_inl {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    (unitDiskGraph r a s).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j ∧ ‖s i - s j‖ ≤ r :=
  Iff.rfl

@[simp]
theorem unitDiskGraph_adj_inl_inr {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (j : Fin n) (i : Fin m) :
    (unitDiskGraph r a s).Adj (Sum.inl j) (Sum.inr i) ↔ ‖a i - s j‖ ≤ r :=
  Iff.rfl

@[simp]
theorem unitDiskGraph_adj_inr_inl {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin m) (j : Fin n) :
    (unitDiskGraph r a s).Adj (Sum.inr i) (Sum.inl j) ↔ ‖a i - s j‖ ≤ r :=
  Iff.rfl

@[simp]
theorem unitDiskGraph_adj_inr_inr {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (i₁ i₂ : Fin m) :
    ¬ (unitDiskGraph r a s).Adj (Sum.inr i₁) (Sum.inr i₂) :=
  not_false

/-- Every unit-disk graph is a sensor-anchor graph. -/
theorem isSensorAnchorGraph_unitDiskGraph {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsSensorAnchorGraph (unitDiskGraph r a s) :=
  fun _ _ h ↦ h

/-- Sensor-sensor membership characterization for `unitDiskGraph`. -/
theorem mem_sensorEdges_unitDiskGraph {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (i j : Fin n) :
    s(i, j) ∈ sensorEdges (unitDiskGraph r a s) ↔ i ≠ j ∧ ‖s i - s j‖ ≤ r := by
  simp

/-- Anchor-sensor membership characterization for `unitDiskGraph`. -/
theorem mem_anchorEdges_unitDiskGraph {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d))
    (e : Fin m × Fin n) :
    e ∈ anchorEdges (unitDiskGraph r a s) ↔ ‖a e.1 - s e.2‖ ≤ r := by
  simp

/-- Monotonicity of unit-disk graphs with respect to the communication radius. -/
theorem unitDiskGraph_mono {n m d : ℕ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    unitDiskGraph r₁ a s ≤ unitDiskGraph r₂ a s := by
  intro u v huv
  rcases u with i | i <;> rcases v with j | j
  · exact ⟨huv.1, huv.2.trans hr⟩
  · exact le_trans huv hr
  · exact le_trans huv hr
  · exact huv

/-- The framework formed by a unit-disk graph on anchors `a` and sensors `s`. -/
def unitDiskFramework {n m d : ℕ} (r : ℝ) (a : Fin m → EuclideanSpace ℝ (Fin d))
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : SnlFramework n m d where
  graph := unitDiskGraph r a s
  no_anchor_adj := isSensorAnchorGraph_unitDiskGraph r a s
  sensorPos := s
  anchorPos := a

@[simp]
theorem unitDiskFramework_graph {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unitDiskFramework r a s).graph = unitDiskGraph r a s :=
  rfl

@[simp]
theorem unitDiskFramework_sensorPos {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unitDiskFramework r a s).sensorPos = s :=
  rfl

@[simp]
theorem unitDiskFramework_anchorPos {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unitDiskFramework r a s).anchorPos = a :=
  rfl

/-- The SNL problem generated by a unit-disk framework. -/
noncomputable def unitDiskProblem {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    SnlProblem n m d :=
  (unitDiskFramework r a s).toSnlProblem

/-- Definitional unfolding of `Papers.arxiv_2308_02278.unitDiskProblem`. -/
theorem unitDiskProblem_def {n m d : ℕ} (r : ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin d)) (s : Fin n → EuclideanSpace ℝ (Fin d)) :
    unitDiskProblem r a s = (unitDiskFramework r a s).toSnlProblem :=
  rfl

/-! ### SNL loss functions and direct dimension augmentation -/

/-- General `(b, c)` loss function of an SNL problem:
`∑_{e ∈ N_x} |‖x_i - x_j‖^b - d_e^b|^c + ∑_{e ∈ N_a} |‖a_i - x_j‖^b - d̃_e^b|^c`. -/
noncomputable def SnlProblem.snlLoss {n m d : ℕ} (P : SnlProblem n m d) (b c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ b - P.sensorDist e ^ b| ^ c +
    ∑ e ∈ anchorEdges P.graph, |‖P.anchorPos e.1 - x e.2‖ ^ b - P.anchorDist e ^ b| ^ c

/-- Definitional unfolding of `SnlProblem.snlLoss`. -/
theorem SnlProblem.snlLoss_def {n m d : ℕ} (P : SnlProblem n m d) (b c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.snlLoss b c x =
      ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ b - P.sensorDist e ^ b| ^ c +
        ∑ e ∈ anchorEdges P.graph, |‖P.anchorPos e.1 - x e.2‖ ^ b - P.anchorDist e ^ b| ^ c :=
  rfl

/-- Quadratic-inside, `L¹`-outside (`b = 2`, `c = 1`) SNL loss function. -/
noncomputable def SnlProblem.snlLossTwoOne {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ (2 : ℕ) - P.sensorDist e ^ (2 : ℕ)| +
    ∑ e ∈ anchorEdges P.graph,
      |‖P.anchorPos e.1 - x e.2‖ ^ (2 : ℕ) - P.anchorDist e ^ (2 : ℕ)|

/-- Definitional unfolding of `SnlProblem.snlLossTwoOne`. -/
theorem SnlProblem.snlLossTwoOne_def {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.snlLossTwoOne x =
      ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ (2 : ℕ) - P.sensorDist e ^ (2 : ℕ)| +
        ∑ e ∈ anchorEdges P.graph,
          |‖P.anchorPos e.1 - x e.2‖ ^ (2 : ℕ) - P.anchorDist e ^ (2 : ℕ)| :=
  rfl

/-- The `(2, 1)`-parameterized loss coincides with `SnlProblem.snlLossTwoOne`. -/
theorem SnlProblem.snlLoss_two_one_eq {n m d : ℕ} (P : SnlProblem n m d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.snlLoss 2 1 x = P.snlLossTwoOne x := by
  simp only [SnlProblem.snlLoss_def, SnlProblem.snlLossTwoOne_def, Real.rpow_one]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]

/-- The `(b, c)` loss function of a framework `F`, defined as the loss of `F.toSnlProblem`. -/
noncomputable def SnlFramework.loss {n m d : ℕ} (F : SnlFramework n m d) (b c : ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ :=
  F.toSnlProblem.snlLoss b c

/-- Definitional unfolding of `SnlFramework.loss`. -/
theorem SnlFramework.loss_def {n m d : ℕ} (F : SnlFramework n m d) (b c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    F.loss b c x = F.toSnlProblem.snlLoss b c x :=
  rfl

/-- Every SNL loss value is nonnegative. -/
theorem SnlProblem.snlLoss_nonneg {n m d : ℕ} (P : SnlProblem n m d) (b c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ P.snlLoss b c x := by
  rw [SnlProblem.snlLoss_def]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ ?_) (Finset.sum_nonneg fun _ _ ↦ ?_)
  · exact Real.rpow_nonneg (abs_nonneg _) _
  · exact Real.rpow_nonneg (abs_nonneg _) _

/-- Continuity of `P.snlLoss b c` for nonnegative exponents `b` and `c`. -/
theorem SnlProblem.snlLoss_continuous {n m d : ℕ} (P : SnlProblem n m d) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) : Continuous (P.snlLoss b c) := by
  have hsym : ∀ e : Sym2 (Fin n),
      Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ sym2Dist x e) := by
    intro e
    induction e using Sym2.ind with
    | _ i j =>
      simpa [sym2Dist_mk] using ((continuous_apply i).sub (continuous_apply j)).norm
  have h1 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ b - P.sensorDist e ^ b| ^ c := by
    refine continuous_finsetSum (sensorEdges P.graph) fun e _ ↦ ?_
    exact (Real.continuous_rpow_const hc).comp
      (((Real.continuous_rpow_const hb).comp (hsym e)).sub continuous_const).abs
  have h2 : Continuous fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∑ e ∈ anchorEdges P.graph, |‖P.anchorPos e.1 - x e.2‖ ^ b - P.anchorDist e ^ b| ^ c := by
    refine continuous_finsetSum (anchorEdges P.graph) fun e _ ↦ ?_
    have hnorm : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖P.anchorPos e.1 - x e.2‖) :=
      (continuous_const.sub (continuous_apply e.2)).norm
    exact (Real.continuous_rpow_const hc).comp
      (((Real.continuous_rpow_const hb).comp hnorm).sub continuous_const).abs
  exact h1.add h2

/-- For positive parameters `b` and `c`, the SNL loss vanishes at `x` if and only if `x` is a
solution to the SNL problem. -/
theorem SnlProblem.snlLoss_eq_zero_iff_isSnlSolution {n m d : ℕ} (P : SnlProblem n m d)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    P.snlLoss b c x = 0 ↔ P.IsSnlSolution x := by
  rw [SnlProblem.snlLoss_def, SnlProblem.isSnlSolution_def]
  have hs_nn : 0 ≤ ∑ e ∈ sensorEdges P.graph, |sym2Dist x e ^ b - P.sensorDist e ^ b| ^ c :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have ha_nn : 0 ≤ ∑ e ∈ anchorEdges P.graph,
      |‖P.anchorPos e.1 - x e.2‖ ^ b - P.anchorDist e ^ b| ^ c :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [add_eq_zero_iff_of_nonneg hs_nn ha_nn,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _), and_comm]
  refine and_congr (forall₂_congr fun e he ↦ ?_) (forall₂_congr fun e he ↦ ?_)
  · rw [Real.rpow_eq_zero (abs_nonneg _) hc.ne', abs_eq_zero, sub_eq_zero,
      Real.rpow_left_inj (norm_nonneg _) (P.anchorDist_nonneg e he) hb.ne']
  · rw [Real.rpow_eq_zero (abs_nonneg _) hc.ne', abs_eq_zero, sub_eq_zero,
      Real.rpow_left_inj (sym2Dist_nonneg x e) (P.sensorDist_nonneg e he) hb.ne']

/-- For `0 < c`, the loss of a framework vanishes at its defining sensor configuration. -/
theorem SnlFramework.loss_sensorPos_eq_zero {n m d : ℕ} (F : SnlFramework n m d)
    (b : ℝ) {c : ℝ} (hc : 0 < c) : F.loss b c F.sensorPos = 0 := by
  rw [SnlFramework.loss_def, SnlProblem.snlLoss_def]
  simp [hc.ne']

/-- For `0 < c`, a framework's defining sensor configuration is a local (and global) minimizer of
its loss function. -/
theorem SnlFramework.isLocalMin_loss_sensorPos {n m d : ℕ} (F : SnlFramework n m d)
    (b : ℝ) {c : ℝ} (hc : 0 < c) : IsLocalMin (F.loss b c) F.sensorPos := by
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [F.loss_sensorPos_eq_zero b hc]
  exact F.toSnlProblem.snlLoss_nonneg b c x

/-- Directly augmented SNL loss function in dimension `d + n`. -/
noncomputable def SnlProblem.augmentedLoss {n m d : ℕ} (P : SnlProblem n m d) (b c : ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin (d + n))) → ℝ :=
  (P.augmentDim (Nat.le_add_right d n)).snlLoss b c

/-- Definitional unfolding of `SnlProblem.augmentedLoss`. -/
theorem SnlProblem.augmentedLoss_def {n m d : ℕ} (P : SnlProblem n m d) (b c : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin (d + n))) :
    P.augmentedLoss b c x = (P.augmentDim (Nat.le_add_right d n)).snlLoss b c x :=
  rfl

/-- Evaluating the dimension-augmented loss along embedded configurations recovers the original
loss. -/
theorem SnlProblem.snlLoss_augmentDim_embedDim {n m d d' : ℕ} (P : SnlProblem n m d)
    (hd : d ≤ d') (b c : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    (P.augmentDim hd).snlLoss b c (fun j ↦ embedDim hd (x j)) = P.snlLoss b c x := by
  simp only [SnlProblem.snlLoss_def, SnlProblem.augmentDim_graph, SnlProblem.augmentDim_sensorDist,
    SnlProblem.augmentDim_anchorPos, SnlProblem.augmentDim_anchorDist, sym2Dist_comp_embedDim,
    norm_embedDim_sub]

/-- Direct dimension augmentation preserves non-convexity of the SNL loss function. -/
theorem SnlProblem.not_convexOn_augmentDim_of_not_convexOn {n m d d' : ℕ} (P : SnlProblem n m d)
    (hd : d ≤ d') {b c : ℝ} (hnc : ¬ ConvexOn ℝ Set.univ (P.snlLoss b c)) :
    ¬ ConvexOn ℝ Set.univ ((P.augmentDim hd).snlLoss b c) := by
  intro hconv
  apply hnc
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  have hlin : (fun j ↦ embedDim hd ((a • x + b' • y) j)) =
      a • (fun j ↦ embedDim hd (x j)) + b' • (fun j ↦ embedDim hd (y j)) := by
    ext j k
    simp
  calc
    P.snlLoss b c (a • x + b' • y)
        = (P.augmentDim hd).snlLoss b c (fun j ↦ embedDim hd ((a • x + b' • y) j)) :=
          (P.snlLoss_augmentDim_embedDim hd b c _).symm
    _ = (P.augmentDim hd).snlLoss b c
          (a • (fun j ↦ embedDim hd (x j)) + b' • (fun j ↦ embedDim hd (y j))) := by
          rw [hlin]
    _ ≤ a • (P.augmentDim hd).snlLoss b c (fun j ↦ embedDim hd (x j)) +
          b' • (P.augmentDim hd).snlLoss b c (fun j ↦ embedDim hd (y j)) :=
          hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb' hab
    _ = a • P.snlLoss b c x + b' • P.snlLoss b c y := by
          rw [P.snlLoss_augmentDim_embedDim, P.snlLoss_augmentDim_embedDim]

/-- Specialization of `SnlProblem.not_convexOn_augmentDim_of_not_convexOn` to `P.augmentedLoss`. -/
theorem SnlProblem.not_convexOn_augmentedLoss_of_not_convexOn {n m d : ℕ} (P : SnlProblem n m d)
    {b c : ℝ} (hnc : ¬ ConvexOn ℝ Set.univ (P.snlLoss b c)) :
    ¬ ConvexOn ℝ Set.univ (P.augmentedLoss b c) :=
  P.not_convexOn_augmentDim_of_not_convexOn (Nat.le_add_right d n) hnc

/-! ### Graph rigidity definitions -/

/-- A framework `F` is locally rigid if there exists a neighborhood of `F.sensorPos` containing no
other solution to `F.toSnlProblem`. -/
def SnlFramework.IsLocallyRigid {n m d : ℕ} (F : SnlFramework n m d) : Prop :=
  ∃ U ∈ nhds F.sensorPos, ∀ x ∈ U, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos

/-- Definitional unfolding of `SnlFramework.IsLocallyRigid`. -/
theorem SnlFramework.isLocallyRigid_def {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsLocallyRigid =
      ∃ U ∈ nhds F.sensorPos, ∀ x ∈ U, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos :=
  rfl

/-- Characterization of `SnlFramework.IsLocallyRigid`. -/
theorem SnlFramework.isLocallyRigid_iff {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsLocallyRigid ↔
      ∃ U ∈ nhds F.sensorPos, ∀ x ∈ U, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos :=
  Iff.rfl

/-- A framework `F` is globally rigid if `F.sensorPos` is the unique solution to `F.toSnlProblem`
in dimension `d`. -/
def SnlFramework.IsGloballyRigid {n m d : ℕ} (F : SnlFramework n m d) : Prop :=
  ∀ x, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos

/-- Definitional unfolding of `SnlFramework.IsGloballyRigid`. -/
theorem SnlFramework.isGloballyRigid_def {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsGloballyRigid = ∀ x, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos :=
  rfl

/-- Characterization of `SnlFramework.IsGloballyRigid`. -/
theorem SnlFramework.isGloballyRigid_iff {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsGloballyRigid ↔ ∀ x, F.toSnlProblem.IsSnlSolution x → x = F.sensorPos :=
  Iff.rfl

/-- A framework is globally rigid if and only if its SNL problem has a unique solution. -/
theorem SnlFramework.isGloballyRigid_iff_existsUnique {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsGloballyRigid ↔ ∃! x, F.toSnlProblem.IsSnlSolution x := by
  constructor
  · intro h
    exact ⟨F.sensorPos, F.isSnlSolution_toSnlProblem_sensorPos, h⟩
  · rintro ⟨x₀, _, huniq⟩ x hx
    have hx₀ : F.sensorPos = x₀ := huniq F.sensorPos F.isSnlSolution_toSnlProblem_sensorPos
    exact (huniq x hx).trans hx₀.symm

/-- A framework `F` is universally rigid if for every `d' ≥ d`, the embedded configuration
`fun j ↦ embedDim hd (F.sensorPos j)` is the unique solution to `F.toSnlProblem.augmentDim hd`. -/
def SnlFramework.IsUniversallyRigid {n m d : ℕ} (F : SnlFramework n m d) : Prop :=
  ∀ (d' : ℕ) (hd : d ≤ d') (x : Fin n → EuclideanSpace ℝ (Fin d')),
    (F.toSnlProblem.augmentDim hd).IsSnlSolution x → x = fun j ↦ embedDim hd (F.sensorPos j)

/-- Definitional unfolding of `SnlFramework.IsUniversallyRigid`. -/
theorem SnlFramework.isUniversallyRigid_def {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsUniversallyRigid =
      ∀ (d' : ℕ) (hd : d ≤ d') (x : Fin n → EuclideanSpace ℝ (Fin d')),
        (F.toSnlProblem.augmentDim hd).IsSnlSolution x →
          x = fun j ↦ embedDim hd (F.sensorPos j) :=
  rfl

/-- Characterization of `SnlFramework.IsUniversallyRigid`. -/
theorem SnlFramework.isUniversallyRigid_iff {n m d : ℕ} (F : SnlFramework n m d) :
    F.IsUniversallyRigid ↔
      ∀ (d' : ℕ) (hd : d ≤ d') (x : Fin n → EuclideanSpace ℝ (Fin d')),
        (F.toSnlProblem.augmentDim hd).IsSnlSolution x →
          x = fun j ↦ embedDim hd (F.sensorPos j) :=
  Iff.rfl

/-- Every universally rigid framework is globally rigid. -/
theorem SnlFramework.IsUniversallyRigid.isGloballyRigid {n m d : ℕ} {F : SnlFramework n m d}
    (h : F.IsUniversallyRigid) : F.IsGloballyRigid := by
  intro x hx
  have hx' : (F.toSnlProblem.augmentDim (le_refl d)).IsSnlSolution
      (fun j ↦ embedDim (le_refl d) (x j)) :=
    (F.toSnlProblem.isSnlSolution_augmentDim_embedDim_iff (le_refl d) x).mpr hx
  have heq := h d (le_refl d) (fun j ↦ embedDim (le_refl d) (x j)) hx'
  ext j k
  have hj := congrArg (fun f : Fin n → EuclideanSpace ℝ (Fin d) ↦ projectDim (le_refl d) (f j)) heq
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hj

/-- Every globally rigid framework is locally rigid. -/
theorem SnlFramework.IsGloballyRigid.isLocallyRigid {n m d : ℕ} {F : SnlFramework n m d}
    (h : F.IsGloballyRigid) : F.IsLocallyRigid :=
  ⟨Set.univ, Filter.univ_mem, fun x _ hx ↦ h x hx⟩

/-! ### Landscape examples and planar coordinates -/

/-- The zero set of a single `(2, 1)` anchor-sensor loss term `|‖a₀ - x‖^2 - r^2|` with `0 ≤ r`
is the Euclidean sphere `Metric.sphere a₀ r`. -/
theorem setOf_oneTermAnchorLoss_eq_sphere {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 ≤ r) :
    {x : EuclideanSpace ℝ (Fin d) | |‖a₀ - x‖ ^ (2 : ℕ) - r ^ (2 : ℕ)| = 0} =
      Metric.sphere a₀ r := by
  ext x
  simp only [Set.mem_ofPred_eq, abs_eq_zero, sub_eq_zero, Metric.mem_sphere, dist_eq_norm]
  rw [sq_eq_sq₀ (norm_nonneg _) hr, norm_sub_rev]

/-- Convenience constructor for a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

@[simp]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x :=
  rfl

@[simp]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y :=
  rfl

/-- Squared Euclidean distance formula between two planar points constructed with `vec2`. -/
theorem norm_vec2_sub_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- General squared Euclidean norm of the difference between `v : EuclideanSpace ℝ (Fin 2)` and
`vec2 x₂ y₂`. -/
private theorem norm_sub_vec2_sq (v : EuclideanSpace ℝ (Fin 2)) (x₂ y₂ : ℝ) :
    ‖v - vec2 x₂ y₂‖ ^ 2 = (v 0 - x₂) ^ 2 + (v 1 - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- The 3-anchor, 1-sensor planar framework with anchors `(-1, 0)`, `(1, 0)`, `(0, 2 / 5)`, sensor
`(0, 1)`, and complete sensor-anchor graph. -/
noncomputable def threeAnchorOneSensorFramework : SnlFramework 1 3 2 where
  graph := completeBipartiteGraph (Fin 1) (Fin 3)
  no_anchor_adj := by simp [IsSensorAnchorGraph]
  sensorPos := fun _ ↦ vec2 0 1
  anchorPos := ![vec2 (-1) 0, vec2 1 0, vec2 0 (2 / 5)]

private theorem sensorEdges_threeAnchorOneSensor :
    sensorEdges threeAnchorOneSensorFramework.graph = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ i j =>
    simp [threeAnchorOneSensorFramework]

private theorem anchorEdges_threeAnchorOneSensor :
    anchorEdges threeAnchorOneSensorFramework.graph = Finset.univ := by
  ext ⟨i, j⟩
  simp [threeAnchorOneSensorFramework]

/-- Explicit coordinate formula for the `(2, 1)` loss of `threeAnchorOneSensorFramework`. -/
theorem snlLossTwoOne_threeAnchorOneSensor (x : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    threeAnchorOneSensorFramework.toSnlProblem.snlLossTwoOne x =
      |(x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 - 2| +
      |(x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 - 2| +
      |(x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 - 9 / 25| := by
  rw [SnlProblem.snlLossTwoOne_def, SnlFramework.toSnlProblem_graph,
    sensorEdges_threeAnchorOneSensor, anchorEdges_threeAnchorOneSensor,
    Finset.sum_empty, zero_add, Fintype.sum_prod_type, Fin.sum_univ_three,
    Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
  have h0 : ‖threeAnchorOneSensorFramework.anchorPos 0 -
      threeAnchorOneSensorFramework.sensorPos 0‖ ^ 2 = 2 := by
    change ‖vec2 (-1) 0 - vec2 0 1‖ ^ 2 = 2
    rw [norm_vec2_sub_sq]; norm_num
  have h1 : ‖threeAnchorOneSensorFramework.anchorPos 1 -
      threeAnchorOneSensorFramework.sensorPos 0‖ ^ 2 = 2 := by
    change ‖vec2 1 0 - vec2 0 1‖ ^ 2 = 2
    rw [norm_vec2_sub_sq]; norm_num
  have h2 : ‖threeAnchorOneSensorFramework.anchorPos 2 -
      threeAnchorOneSensorFramework.sensorPos 0‖ ^ 2 = 9 / 25 := by
    change ‖vec2 0 (2 / 5) - vec2 0 1‖ ^ 2 = 9 / 25
    rw [norm_vec2_sub_sq]; norm_num
  have h0x : ‖threeAnchorOneSensorFramework.anchorPos 0 - x 0‖ ^ 2 =
      (x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 := by
    rw [norm_sub_rev]
    change ‖x 0 - vec2 (-1) 0‖ ^ 2 = _
    rw [norm_sub_vec2_sq]; ring
  have h1x : ‖threeAnchorOneSensorFramework.anchorPos 1 - x 0‖ ^ 2 =
      (x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 := by
    rw [norm_sub_rev]
    change ‖x 0 - vec2 1 0‖ ^ 2 = _
    rw [norm_sub_vec2_sq]; ring
  have h2x : ‖threeAnchorOneSensorFramework.anchorPos 2 - x 0‖ ^ 2 =
      (x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 := by
    rw [norm_sub_rev]
    change ‖x 0 - vec2 0 (2 / 5)‖ ^ 2 = _
    rw [norm_sub_vec2_sq]; ring
  simp only [SnlFramework.toSnlProblem_anchorPos, SnlFramework.toSnlProblem_anchorDist]
  rw [h0, h1, h2, h0x, h1x, h2x, add_assoc]

/-- The 3-anchor, 1-sensor framework is globally rigid. -/
theorem isGloballyRigid_threeAnchorOneSensor :
    threeAnchorOneSensorFramework.IsGloballyRigid := by
  intro x hx
  have hzero : threeAnchorOneSensorFramework.toSnlProblem.snlLossTwoOne x = 0 := by
    rw [← SnlProblem.snlLoss_two_one_eq]
    exact (threeAnchorOneSensorFramework.toSnlProblem.snlLoss_eq_zero_iff_isSnlSolution
      (by norm_num) (by norm_num) x).mpr hx
  rw [snlLossTwoOne_threeAnchorOneSensor] at hzero
  have ha : |(x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 - 2| = 0 := by
    have h1 : 0 ≤ |(x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    have h2 : 0 ≤ |(x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 - 9 / 25| := abs_nonneg _
    have h0 : 0 ≤ |(x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    linarith
  have hb : |(x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 - 2| = 0 := by
    have h0 : 0 ≤ |(x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    have h2 : 0 ≤ |(x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 - 9 / 25| := abs_nonneg _
    have h1 : 0 ≤ |(x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    linarith
  have hc : |(x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 - 9 / 25| = 0 := by
    have h0 : 0 ≤ |(x 0 0 + 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    have h1 : 0 ≤ |(x 0 0 - 1) ^ 2 + (x 0 1) ^ 2 - 2| := abs_nonneg _
    have h2 : 0 ≤ |(x 0 0) ^ 2 + (x 0 1 - 2 / 5) ^ 2 - 9 / 25| := abs_nonneg _
    linarith
  rw [abs_eq_zero, sub_eq_zero] at ha hb hc
  have hu : x 0 0 = 0 := by linarith
  have hv : x 0 1 = 1 := by
    rw [hu] at ha hc
    linarith
  ext j k
  fin_cases j
  fin_cases k
  · simpa [threeAnchorOneSensorFramework] using hu
  · simpa [threeAnchorOneSensorFramework] using hv

/-- Even though `threeAnchorOneSensorFramework` is globally rigid on a complete sensor-anchor graph,
its `(2, 1)` loss function is not convex. -/
theorem not_convexOn_loss_threeAnchorOneSensor :
    ¬ ConvexOn ℝ Set.univ (threeAnchorOneSensorFramework.loss 2 1) := by
  intro hconv
  let x₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 0 1
  let x₂ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 0 (-1)
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = fun _ ↦ vec2 0 0 := by
    ext j k
    change (1 / 2 : ℝ) * x₁ j k + (1 / 2 : ℝ) * x₂ j k = vec2 0 0 k
    fin_cases k
    · simp [x₁, x₂]
    · simp [x₁, x₂]
  have hineq := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  simp only [SnlFramework.loss_def, SnlProblem.snlLoss_two_one_eq,
    snlLossTwoOne_threeAnchorOneSensor] at hineq
  norm_num [x₁, x₂] at hineq

/-- The reflection point `fun _ ↦ vec2 0 (-1)` is a second, distinct local minimizer of the
`(2, 1)` loss function of `threeAnchorOneSensorFramework`. -/
theorem isLocalMin_loss_threeAnchorOneSensor_alt :
    IsLocalMin (threeAnchorOneSensorFramework.loss 2 1) (fun _ ↦ vec2 0 (-1)) ∧
      (fun _ : Fin 1 ↦ vec2 0 (-1)) ≠ threeAnchorOneSensorFramework.sensorPos := by
  refine ⟨?_, ?_⟩
  · let y₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ vec2 0 (-1)
    change IsLocalMin (threeAnchorOneSensorFramework.loss 2 1) y₀
    have hball : Metric.ball y₀ (1 / 5) ∈ nhds y₀ := Metric.ball_mem_nhds y₀ (by norm_num)
    refine Filter.mem_of_superset hball fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have hx0 : dist (x 0) (vec2 0 (-1)) < 1 / 5 := hx 0
    rw [dist_eq_norm] at hx0
    have hu_abs : |x 0 0| < 1 / 5 := by
      have h0 : ‖(x 0 - vec2 0 (-1)) 0‖ ≤ ‖x 0 - vec2 0 (-1)‖ := PiLp.norm_apply_le _ 0
      have h0' : |x 0 0| ≤ ‖x 0 - vec2 0 (-1)‖ := by simpa using h0
      exact h0'.trans_lt hx0
    have ht_abs : |x 0 1 + 1| < 1 / 5 := by
      have h1 : ‖(x 0 - vec2 0 (-1)) 1‖ ≤ ‖x 0 - vec2 0 (-1)‖ := PiLp.norm_apply_le _ 1
      have h1' : |x 0 1 + 1| ≤ ‖x 0 - vec2 0 (-1)‖ := by
        simpa [sub_neg_eq_add] using h1
      exact h1'.trans_lt hx0
    set u : ℝ := x 0 0
    set t : ℝ := x 0 1 + 1
    have hv : x 0 1 = t - 1 := by simp [t]
    have hval_y₀ : threeAnchorOneSensorFramework.loss 2 1 y₀ = 8 / 5 := by
      rw [SnlFramework.loss_def, SnlProblem.snlLoss_two_one_eq,
        snlLossTwoOne_threeAnchorOneSensor]
      norm_num [y₀]
    change threeAnchorOneSensorFramework.loss 2 1 y₀ ≤ threeAnchorOneSensorFramework.loss 2 1 x
    rw [hval_y₀, SnlFramework.loss_def, SnlProblem.snlLoss_two_one_eq,
      snlLossTwoOne_threeAnchorOneSensor, hv]
    have hA_eq : (u + 1) ^ 2 + (t - 1) ^ 2 - 2 = u ^ 2 + 2 * u + t ^ 2 - 2 * t := by ring
    have hB_eq : (u - 1) ^ 2 + (t - 1) ^ 2 - 2 = u ^ 2 - 2 * u + t ^ 2 - 2 * t := by ring
    have hC_eq : u ^ 2 + (t - 1 - 2 / 5) ^ 2 - 9 / 25 =
        u ^ 2 + t ^ 2 - 14 / 5 * t + 8 / 5 := by ring
    have ht_lt : t < 1 / 5 := (abs_lt.mp ht_abs).2
    have hC_pos : 0 ≤ u ^ 2 + t ^ 2 - 14 / 5 * t + 8 / 5 := by nlinarith [sq_nonneg u, sq_nonneg t]
    rw [hA_eq, hB_eq, hC_eq, abs_of_nonneg hC_pos]
    rcases le_or_gt t 0 with ht0 | ht0
    · have h1 : 0 ≤ |u ^ 2 + 2 * u + t ^ 2 - 2 * t| := abs_nonneg _
      have h2 : 0 ≤ |u ^ 2 - 2 * u + t ^ 2 - 2 * t| := abs_nonneg _
      nlinarith [sq_nonneg u, sq_nonneg t]
    · rcases le_or_gt t |u| with htu | hut
      · have hdiff : 4 * |u| ≤
            |u ^ 2 + 2 * u + t ^ 2 - 2 * t| + |u ^ 2 - 2 * u + t ^ 2 - 2 * t| := by
          calc
            4 * |u| = |(u ^ 2 + 2 * u + t ^ 2 - 2 * t) - (u ^ 2 - 2 * u + t ^ 2 - 2 * t)| := by
              rw [show (u ^ 2 + 2 * u + t ^ 2 - 2 * t) - (u ^ 2 - 2 * u + t ^ 2 - 2 * t) =
                4 * u by ring, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
            _ ≤ |u ^ 2 + 2 * u + t ^ 2 - 2 * t| + |u ^ 2 - 2 * u + t ^ 2 - 2 * t| :=
              abs_sub _ _
        nlinarith [sq_nonneg u, sq_nonneg t]
      · have hnegA : -(u ^ 2 + 2 * u + t ^ 2 - 2 * t) ≤ |u ^ 2 + 2 * u + t ^ 2 - 2 * t| :=
          neg_le_abs _
        have hnegB : -(u ^ 2 - 2 * u + t ^ 2 - 2 * t) ≤ |u ^ 2 - 2 * u + t ^ 2 - 2 * t| :=
          neg_le_abs _
        have hu2 : u ^ 2 < t ^ 2 := by
          rw [← sq_abs u]
          exact sq_lt_sq' (by linarith [abs_nonneg u]) hut
        nlinarith
  · intro h
    have h1 := congrArg (fun f : Fin 1 → EuclideanSpace ℝ (Fin 2) ↦ f 0 1) h
    simp [threeAnchorOneSensorFramework] at h1
    norm_num at h1

/-! ### Sufficient condition for non-convexity -/

/-- Sufficient condition for non-convexity of the `(b, c)` SNL loss function (`0 < b`, `0 < c`):
if `∑_{e ∈ N_a} |‖a_i + s_j‖^b - d̃_{ij}^b|^c < 2 * ∑_{e ∈ N_x} d_{ij}^{bc}`, then `F.loss b c`
is not convex on `Set.univ`. -/
theorem not_convexOn_loss_of_two_mul_sum_sensorDist_gt {n m d : ℕ} (F : SnlFramework n m d)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hgt : ∑ e ∈ anchorEdges F.graph,
        |‖F.anchorPos e.1 + F.sensorPos e.2‖ ^ b - F.toSnlProblem.anchorDist e ^ b| ^ c <
      2 * ∑ e ∈ sensorEdges F.graph, F.toSnlProblem.sensorDist e ^ (b * c)) :
    ¬ ConvexOn ℝ Set.univ (F.loss b c) := by
  intro hconv
  have hmid : (1 / 2 : ℝ) • F.sensorPos + (1 / 2 : ℝ) • (-F.sensorPos) = 0 := by
    ext j k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, PiLp.add_apply,
      PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  have hineq := hconv.2 (Set.mem_univ F.sensorPos) (Set.mem_univ (-F.sensorPos))
    (by norm_num) (by norm_num) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  have hzero_ge : ∑ e ∈ sensorEdges F.graph, F.toSnlProblem.sensorDist e ^ (b * c) ≤
      F.loss b c 0 := by
    rw [SnlFramework.loss_def, SnlProblem.snlLoss_def, SnlFramework.toSnlProblem_graph,
      SnlFramework.toSnlProblem_sensorDist]
    have hsensor : ∑ e ∈ sensorEdges F.graph,
        |sym2Dist (0 : Fin n → EuclideanSpace ℝ (Fin d)) e ^ b -
          sym2Dist F.sensorPos e ^ b| ^ c =
        ∑ e ∈ sensorEdges F.graph, sym2Dist F.sensorPos e ^ (b * c) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have h0 : sym2Dist (0 : Fin n → EuclideanSpace ℝ (Fin d)) e = 0 := by
        induction e using Sym2.ind with
        | _ i j => simp
      have hnn := sym2Dist_nonneg F.sensorPos e
      rw [h0, Real.zero_rpow hb.ne', zero_sub, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg hnn b), Real.rpow_mul hnn]
    have hanc : 0 ≤ ∑ e ∈ anchorEdges F.graph,
        |‖F.toSnlProblem.anchorPos e.1 - (0 : Fin n → EuclideanSpace ℝ (Fin d)) e.2‖ ^ b -
          F.toSnlProblem.anchorDist e ^ b| ^ c :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [hsensor]
    exact le_add_of_nonneg_right hanc
  have hs_zero : F.loss b c F.sensorPos = 0 := F.loss_sensorPos_eq_zero b hc
  have hy_eq : F.loss b c (-F.sensorPos) = ∑ e ∈ anchorEdges F.graph,
      |‖F.anchorPos e.1 + F.sensorPos e.2‖ ^ b - F.toSnlProblem.anchorDist e ^ b| ^ c := by
    rw [SnlFramework.loss_def, SnlProblem.snlLoss_def, SnlFramework.toSnlProblem_graph]
    have hsensor_zero : ∑ e ∈ sensorEdges F.graph,
        |sym2Dist (-F.sensorPos) e ^ b - F.toSnlProblem.sensorDist e ^ b| ^ c = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have heq : sym2Dist (-F.sensorPos) e = sym2Dist F.sensorPos e := by
        induction e using Sym2.ind with
        | _ i j =>
          simp only [sym2Dist_mk, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
      rw [SnlFramework.toSnlProblem_sensorDist, heq, sub_self, abs_zero, Real.zero_rpow hc.ne']
    rw [hsensor_zero, zero_add]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [sub_neg_eq_add]
  rw [hs_zero, hy_eq, smul_zero, zero_add, smul_eq_mul] at hineq
  linarith

/-! ### Four-anchor, two-sensor edge-addition example -/

/-- The four anchors `(-e, h), (-e, -h), (e, h), (e, -h)` of the edge-addition example. -/
def fourAnchorTwoSensorAnchors (e h : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2 (-e) h, vec2 (-e) (-h), vec2 e h, vec2 e (-h)]

/-- The two sensors `(-e, 0), (e, 0)` of the edge-addition example. -/
def fourAnchorTwoSensorSensors (e : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![vec2 (-e) 0, vec2 e 0]

@[simp]
theorem fourAnchorTwoSensorAnchors_zero (e h : ℝ) :
    fourAnchorTwoSensorAnchors e h 0 = vec2 (-e) h := rfl

@[simp]
theorem fourAnchorTwoSensorAnchors_one (e h : ℝ) :
    fourAnchorTwoSensorAnchors e h 1 = vec2 (-e) (-h) := rfl

@[simp]
theorem fourAnchorTwoSensorAnchors_two (e h : ℝ) :
    fourAnchorTwoSensorAnchors e h 2 = vec2 e h := rfl

@[simp]
theorem fourAnchorTwoSensorAnchors_three (e h : ℝ) :
    fourAnchorTwoSensorAnchors e h 3 = vec2 e (-h) := rfl

@[simp]
theorem fourAnchorTwoSensorSensors_zero (e : ℝ) :
    fourAnchorTwoSensorSensors e 0 = vec2 (-e) 0 := rfl

@[simp]
theorem fourAnchorTwoSensorSensors_one (e : ℝ) :
    fourAnchorTwoSensorSensors e 1 = vec2 e 0 := rfl

private theorem norm_fourAnchor_diag_gt {e h r : ℝ} (he : 0 < e) (hh : 0 < h)
    (hr : r < Real.sqrt (4 * e ^ 2 + h ^ 2)) :
    ¬ ‖vec2 (-e) h - vec2 e 0‖ ≤ r ∧ ¬ ‖vec2 (-e) (-h) - vec2 e 0‖ ≤ r ∧
      ¬ ‖vec2 e h - vec2 (-e) 0‖ ≤ r ∧ ¬ ‖vec2 e (-h) - vec2 (-e) 0‖ ≤ r := by
  have hlen : ∀ (s1 s2 : ℝ), s1 ^ 2 = 1 → s2 ^ 2 = 1 →
      Real.sqrt (4 * e ^ 2 + h ^ 2) = ‖vec2 (s1 * e) (s2 * h) - vec2 (-s1 * e) 0‖ := by
    intro s1 s2 hs1 hs2
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _), norm_vec2_sub_sq]
    calc
      4 * e ^ 2 + h ^ 2 = (2 * s1 * e) ^ 2 + (s2 * h) ^ 2 := by
        calc
          4 * e ^ 2 + h ^ 2 = 4 * (s1 ^ 2) * e ^ 2 + (s2 ^ 2) * h ^ 2 := by rw [hs1, hs2]; ring
          _ = (2 * s1 * e) ^ 2 + (s2 * h) ^ 2 := by ring
      _ = (s1 * e - -s1 * e) ^ 2 + (s2 * h - 0) ^ 2 := by ring
  have hr_lt : ∀ x : ℝ, Real.sqrt (4 * e ^ 2 + h ^ 2) = x → ¬ x ≤ r :=
    fun x hx hle ↦ (hr.trans_le (hx ▸ hle)).ne rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hr_lt _ (by simpa using hlen (-1) 1 (by norm_num) (by norm_num))
  · exact hr_lt _ (by simpa using hlen (-1) (-1) (by norm_num) (by norm_num))
  · exact hr_lt _ (by simpa using hlen 1 1 (by norm_num) (by norm_num))
  · exact hr_lt _ (by simpa using hlen 1 (-1) (by norm_num) (by norm_num))

private theorem anchorEdges_fourAnchor {e h r : ℝ} (he : 0 < e) (hh : 0 < h)
    (hhr : h ≤ r) (hr : r < Real.sqrt (4 * e ^ 2 + h ^ 2)) :
    anchorEdges (unitDiskGraph r (fourAnchorTwoSensorAnchors e h) (fourAnchorTwoSensorSensors e)) =
      {(0, 0), (1, 0), (2, 1), (3, 1)} := by
  have hdiag := norm_fourAnchor_diag_gt he hh hr
  have hnorm : ∀ (a₁ b₁ a₂ : ℝ), ‖vec2 a₁ b₁ - vec2 a₁ a₂‖ = |b₁ - a₂| := by
    intro a₁ b₁ a₂
    rw [← Real.sqrt_sq_eq_abs, Eq.comm,
      Real.sqrt_eq_iff_eq_sq (sq_nonneg _) (norm_nonneg _), norm_vec2_sub_sq]
    ring
  have hsame : ‖vec2 (-e) h - vec2 (-e) 0‖ = h ∧ ‖vec2 (-e) (-h) - vec2 (-e) 0‖ = h ∧
      ‖vec2 e h - vec2 e 0‖ = h ∧ ‖vec2 e (-h) - vec2 e 0‖ = h := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnorm, sub_zero, abs_of_pos hh]
    · rw [hnorm, sub_zero, abs_neg, abs_of_pos hh]
    · rw [hnorm, sub_zero, abs_of_pos hh]
    · rw [hnorm, sub_zero, abs_neg, abs_of_pos hh]
  ext ⟨i, j⟩
  rw [mem_anchorEdges_iff, unitDiskGraph_adj_inr_inl]
  fin_cases i <;> fin_cases j <;> simp [hsame, hhr, hdiag]

private theorem norm_fourAnchor_sensors {e : ℝ} (he : 0 < e) :
    ‖vec2 (-e) 0 - vec2 e 0‖ = 2 * e := by
  rw [← abs_of_pos (by positivity : 0 < 2 * e), ← Real.sqrt_sq_eq_abs, Eq.comm,
    Real.sqrt_eq_iff_eq_sq (sq_nonneg _) (norm_nonneg _), norm_vec2_sub_sq]
  ring

private theorem sensorEdges_fourAnchor_empty {e h r : ℝ} (he : 0 < e) (hr : r < 2 * e) :
    sensorEdges (unitDiskGraph r (fourAnchorTwoSensorAnchors e h) (fourAnchorTwoSensorSensors e)) =
      ∅ := by
  ext p
  induction p using Sym2.ind with
  | _ i j =>
    rw [mem_sensorEdges_iff, unitDiskGraph_adj_inl_inl]
    have h10 : ‖vec2 e 0 - vec2 (-e) 0‖ = 2 * e := by
      rw [norm_sub_rev]
      exact norm_fourAnchor_sensors he
    fin_cases i <;> fin_cases j <;>
      simp [norm_fourAnchor_sensors he, h10, not_le_of_gt hr]

private theorem sensorEdges_fourAnchor_singleton {e h r : ℝ} (he : 0 < e) (hr : 2 * e ≤ r) :
    sensorEdges (unitDiskGraph r (fourAnchorTwoSensorAnchors e h) (fourAnchorTwoSensorSensors e)) =
      {s(0, 1)} := by
  ext p
  induction p using Sym2.ind with
  | _ i j =>
    rw [mem_sensorEdges_iff, unitDiskGraph_adj_inl_inl]
    have h10 : ‖vec2 e 0 - vec2 (-e) 0‖ = 2 * e := by
      rw [norm_sub_rev]
      exact norm_fourAnchor_sensors he
    fin_cases i <;> fin_cases j <;>
      simp [norm_fourAnchor_sensors he, h10, hr, Sym2.eq_swap]

private theorem abs_add_abs_eq_max {u v h : ℝ} :
    |u ^ 2 + (v - h) ^ 2 - h ^ 2| + |u ^ 2 + (v + h) ^ 2 - h ^ 2| =
      max (2 * (u ^ 2 + v ^ 2)) (max (4 * h * v) (-(4 * h * v))) := by
  set A : ℝ := u ^ 2 + (v - h) ^ 2 - h ^ 2
  set B : ℝ := u ^ 2 + (v + h) ^ 2 - h ^ 2
  have hAB : A + B = 2 * (u ^ 2 + v ^ 2) := by simp [A, B]; ring
  have hBA : B - A = 4 * h * v := by simp [A, B]; ring
  have hAB' : A - B = -(4 * h * v) := by simp [A, B]; ring
  have hsum_nn : 0 ≤ A + B := by rw [hAB]; positivity
  rw [← hAB, ← hBA, show -(B - A) = A - B by ring]
  rcases le_total 0 A with hA | hA <;> rcases le_total 0 B with hB | hB
  · rw [abs_of_nonneg hA, abs_of_nonneg hB]
    have h1 : B - A ≤ A + B := by linarith
    have h2 : A - B ≤ A + B := by linarith
    rw [max_eq_left (max_le h1 h2)]
  · rw [abs_of_nonneg hA, abs_of_nonpos hB]
    have h1 : A + B ≤ A - B := by linarith
    have h2 : B - A ≤ A - B := by linarith
    rw [max_eq_right h2, max_eq_right h1]
    ring
  · rw [abs_of_nonpos hA, abs_of_nonneg hB]
    have h1 : A + B ≤ B - A := by linarith
    have h2 : A - B ≤ B - A := by linarith
    rw [max_eq_left h2, max_eq_right h1]
    ring
  · have hA0 : A = 0 := by linarith
    have hB0 : B = 0 := by linarith
    simp [hA0, hB0]

private theorem loss_fourAnchor_small {e h r₁ : ℝ} (he : 0 < e) (hh : 0 < h)
    (hhr : h < r₁) (hr : r₁ < 2 * e) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (unitDiskFramework r₁ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1 x =
      max (2 * ((x 0 0 + e) ^ 2 + (x 0 1) ^ 2)) (max (4 * h * x 0 1) (-(4 * h * x 0 1))) +
      max (2 * ((x 1 0 - e) ^ 2 + (x 1 1) ^ 2)) (max (4 * h * x 1 1) (-(4 * h * x 1 1))) := by
  have hr_diag : r₁ < Real.sqrt (4 * e ^ 2 + h ^ 2) := by
    refine hr.trans ?_
    rw [Real.lt_sqrt (by positivity)]
    nlinarith [sq_pos_of_pos hh]
  rw [SnlFramework.loss_def, SnlProblem.snlLoss_two_one_eq, SnlProblem.snlLossTwoOne_def]
  simp only [SnlFramework.toSnlProblem_graph, unitDiskFramework_graph,
    SnlFramework.toSnlProblem_anchorPos, SnlFramework.toSnlProblem_anchorDist,
    unitDiskFramework_anchorPos, unitDiskFramework_sensorPos]
  rw [sensorEdges_fourAnchor_empty he hr, anchorEdges_fourAnchor he hh hhr.le hr_diag,
    Finset.sum_empty, zero_add]
  have hmem01 : ((1, 0) : Fin 4 × Fin 2) ∉ ({(2, 1), (3, 1)} : Finset (Fin 4 × Fin 2)) := by
    decide
  have hmem00 : ((0, 0) : Fin 4 × Fin 2) ∉
      ({(1, 0), (2, 1), (3, 1)} : Finset (Fin 4 × Fin 2)) := by
    decide
  have hmem21 : ((2, 1) : Fin 4 × Fin 2) ∉ ({(3, 1)} : Finset (Fin 4 × Fin 2)) := by decide
  rw [Finset.sum_insert hmem00, Finset.sum_insert hmem01, Finset.sum_insert hmem21,
    Finset.sum_singleton]
  have hn00 : ‖vec2 (-e) h - vec2 (-e) 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn10 : ‖vec2 (-e) (-h) - vec2 (-e) 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn21 : ‖vec2 e h - vec2 e 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn31 : ‖vec2 e (-h) - vec2 e 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hx00 : ‖vec2 (-e) h - x 0‖ ^ 2 = (x 0 0 + e) ^ 2 + (x 0 1 - h) ^ 2 := by
    rw [norm_sub_rev, norm_sub_vec2_sq]; ring
  have hx10 : ‖vec2 (-e) (-h) - x 0‖ ^ 2 = (x 0 0 + e) ^ 2 + (x 0 1 + h) ^ 2 := by
    rw [norm_sub_rev, norm_sub_vec2_sq]; ring
  have hx21 : ‖vec2 e h - x 1‖ ^ 2 = (x 1 0 - e) ^ 2 + (x 1 1 - h) ^ 2 := by
    rw [norm_sub_rev, norm_sub_vec2_sq]
  have hx31 : ‖vec2 e (-h) - x 1‖ ^ 2 = (x 1 0 - e) ^ 2 + (x 1 1 + h) ^ 2 := by
    rw [norm_sub_rev, norm_sub_vec2_sq]; ring
  simp only [fourAnchorTwoSensorAnchors_zero, fourAnchorTwoSensorAnchors_one,
    fourAnchorTwoSensorAnchors_two, fourAnchorTwoSensorAnchors_three,
    fourAnchorTwoSensorSensors_zero, fourAnchorTwoSensorSensors_one]
  rw [hn00, hn10, hn21, hn31, hx00, hx10, hx21, hx31, ← add_assoc,
    abs_add_abs_eq_max, abs_add_abs_eq_max]

private theorem convexOn_coord_sq_add_const (j : Fin 2) (k : Fin 2) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (x j k + c) ^ 2) := by
  let L : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x j k
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by simp }
  let A : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ x j k + c
      linear := L
      map_vadd' := fun p v ↦ by
        change (v j + p j) k + c = L v +ᵥ (p j k + c)
        change (v j + p j) k + c = v j k + (p j k + c)
        simp only [PiLp.add_apply]
        ring }
  exact (even_two.convexOn_pow).comp_affineMap A

private theorem convexOn_coord_linear (j : Fin 2) (k : Fin 2) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ c * x j k) := by
  let L : (Fin 2 → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ c * x j k
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  exact L.convexOn convex_univ

private theorem convexOn_max_block (j : Fin 2) (c h : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
        max (2 * ((x j 0 + c) ^ 2 + (x j 1) ^ 2)) (max (4 * h * x j 1) (-(4 * h * x j 1)))) := by
  have hq0 : ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (x j 0 + c) ^ 2) :=
    convexOn_coord_sq_add_const j 0 c
  have hq1 : ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ (x j 1) ^ 2) := by
    simpa using convexOn_coord_sq_add_const j 1 0
  have hq : ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ 2 * ((x j 0 + c) ^ 2 + (x j 1) ^ 2)) := by
    simpa [smul_eq_mul] using (hq0.add hq1).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hl1 : ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ 4 * h * x j 1) :=
    convexOn_coord_linear j 1 (4 * h)
  have hl2 : ConvexOn ℝ Set.univ
      (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ -(4 * h * x j 1)) := by
    simpa [neg_mul] using convexOn_coord_linear j 1 (-(4 * h))
  exact hq.sup (hl1.sup hl2)

/-- For the 4-anchor, 2-sensor example with radius `h < r₁ < 2 * e`, the `(2, 1)` unit-disk SNL
loss function is convex on `Set.univ`. -/
theorem convexOn_loss_fourAnchorTwoSensor_small {e h r₁ : ℝ} (he : 0 < e) (hh : 0 < h)
    (hhr : h < r₁) (hr : r₁ < 2 * e) :
    ConvexOn ℝ Set.univ
      ((unitDiskFramework r₁ (fourAnchorTwoSensorAnchors e h)
        (fourAnchorTwoSensorSensors e)).loss 2 1) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
      max (2 * ((x 0 0 + e) ^ 2 + (x 0 1) ^ 2)) (max (4 * h * x 0 1) (-(4 * h * x 0 1))) +
      max (2 * ((x 1 0 - e) ^ 2 + (x 1 1) ^ 2)) (max (4 * h * x 1 1) (-(4 * h * x 1 1)))) := by
    have hb1 := convexOn_max_block 0 e h
    have hb2 := convexOn_max_block 1 (-e) h
    simpa only [Pi.add_def, sub_eq_add_neg] using hb1.add hb2
  refine hconv.congr fun x _ ↦ ?_
  exact (loss_fourAnchor_small he hh hhr hr x).symm

private theorem loss_fourAnchor_large_formula {e h r₂ : ℝ} (he : 0 < e) (hh : 0 < h)
    (hhr : h < 2 * e) (hr₁ : 2 * e < r₂) (hr₂ : r₂ < Real.sqrt (4 * e ^ 2 + h ^ 2))
    (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1 x =
      |‖x 0 - x 1‖ ^ 2 - 4 * e ^ 2| +
      |‖vec2 (-e) h - x 0‖ ^ 2 - h ^ 2| + |‖vec2 (-e) (-h) - x 0‖ ^ 2 - h ^ 2| +
      |‖vec2 e h - x 1‖ ^ 2 - h ^ 2| + |‖vec2 e (-h) - x 1‖ ^ 2 - h ^ 2| := by
  have hh_le : h ≤ r₂ := (hhr.trans hr₁).le
  rw [SnlFramework.loss_def, SnlProblem.snlLoss_two_one_eq, SnlProblem.snlLossTwoOne_def]
  simp only [SnlFramework.toSnlProblem_graph, unitDiskFramework_graph,
    SnlFramework.toSnlProblem_anchorPos, SnlFramework.toSnlProblem_anchorDist,
    SnlFramework.toSnlProblem_sensorDist, unitDiskFramework_anchorPos, unitDiskFramework_sensorPos]
  rw [sensorEdges_fourAnchor_singleton he hr₁.le, anchorEdges_fourAnchor he hh hh_le hr₂,
    Finset.sum_singleton]
  have hmem01 : ((1, 0) : Fin 4 × Fin 2) ∉ ({(2, 1), (3, 1)} : Finset (Fin 4 × Fin 2)) := by
    decide
  have hmem00 : ((0, 0) : Fin 4 × Fin 2) ∉
      ({(1, 0), (2, 1), (3, 1)} : Finset (Fin 4 × Fin 2)) := by
    decide
  have hmem21 : ((2, 1) : Fin 4 × Fin 2) ∉ ({(3, 1)} : Finset (Fin 4 × Fin 2)) := by decide
  rw [Finset.sum_insert hmem00, Finset.sum_insert hmem01, Finset.sum_insert hmem21,
    Finset.sum_singleton]
  have hns : ‖vec2 (-e) 0 - vec2 e 0‖ ^ 2 = 4 * e ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn00 : ‖vec2 (-e) h - vec2 (-e) 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn10 : ‖vec2 (-e) (-h) - vec2 (-e) 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn21 : ‖vec2 e h - vec2 e 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  have hn31 : ‖vec2 e (-h) - vec2 e 0‖ ^ 2 = h ^ 2 := by rw [norm_vec2_sub_sq]; ring
  simp only [sym2Dist_mk, fourAnchorTwoSensorAnchors_zero, fourAnchorTwoSensorAnchors_one,
    fourAnchorTwoSensorAnchors_two, fourAnchorTwoSensorAnchors_three,
    fourAnchorTwoSensorSensors_zero, fourAnchorTwoSensorSensors_one]
  rw [hns, hn00, hn10, hn21, hn31]
  ring_nf

/-- For the 4-anchor, 2-sensor example with `Real.sqrt 2 * e < h < 2 * e` and
`2 * e < r₂ < Real.sqrt (4 * e ^ 2 + h ^ 2)`, the `(2, 1)` unit-disk SNL loss satisfies
`F x_A + F x_B < 2 * F x_M` at `x_A = ![vec2 (-e) h, vec2 e h]`,
`x_B = ![vec2 e h, vec2 (-e) h]`, `x_M = ![vec2 0 h, vec2 0 h]`. -/
theorem fourAnchorTwoSensor_large_midpoint_ineq {e h r₂ : ℝ} (he : 0 < e)
    (hh_lo : Real.sqrt 2 * e < h) (hh_hi : h < 2 * e)
    (hr₁ : 2 * e < r₂) (hr₂ : r₂ < Real.sqrt (4 * e ^ 2 + h ^ 2)) :
    let F := (unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1
    let xA : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 (-e) h, vec2 e h]
    let xB : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 e h, vec2 (-e) h]
    let xM : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 0 h, vec2 0 h]
    F xA + F xB < 2 * F xM := by
  intro F xA xB xM
  have hh : 0 < h := (mul_pos (Real.sqrt_pos.mpr (by norm_num)) he).trans hh_lo
  have h2e_lt_h2 : 2 * e ^ 2 < h ^ 2 := by
    have hsq : (Real.sqrt 2 * e) ^ 2 < h ^ 2 :=
      sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2]) hh_lo
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh2_lt_4e2 : h ^ 2 < 4 * e ^ 2 := by
    have hsq : h ^ 2 < (2 * e) ^ 2 := sq_lt_sq' (by linarith) hh_hi
    linarith
  have hFA : F xA = 8 * h ^ 2 := by
    change (unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1 xA = 8 * h ^ 2
    rw [loss_fourAnchor_large_formula he hh hh_hi hr₁ hr₂ xA]
    simp only [xA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h01 : ‖vec2 (-e) h - vec2 e h‖ ^ 2 = 4 * e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha0 : ‖vec2 (-e) h - vec2 (-e) h‖ ^ 2 = 0 := by rw [norm_vec2_sub_sq]; ring
    have ha1 : ‖vec2 (-e) (-h) - vec2 (-e) h‖ ^ 2 = 4 * h ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha2 : ‖vec2 e h - vec2 e h‖ ^ 2 = 0 := by rw [norm_vec2_sub_sq]; ring
    have ha3 : ‖vec2 e (-h) - vec2 e h‖ ^ 2 = 4 * h ^ 2 := by rw [norm_vec2_sub_sq]; ring
    rw [h01, ha0, ha1, ha2, ha3, sub_self, abs_zero, zero_sub, abs_neg,
      abs_of_nonneg (sq_nonneg h),
      abs_of_nonneg (by nlinarith [sq_nonneg h] : 0 ≤ 4 * h ^ 2 - h ^ 2)]
    ring
  have hFB : F xB = 16 * e ^ 2 + 4 * h ^ 2 := by
    change (unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1 xB = 16 * e ^ 2 + 4 * h ^ 2
    rw [loss_fourAnchor_large_formula he hh hh_hi hr₁ hr₂ xB]
    simp only [xB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h01 : ‖vec2 e h - vec2 (-e) h‖ ^ 2 = 4 * e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha0 : ‖vec2 (-e) h - vec2 e h‖ ^ 2 = 4 * e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha1 : ‖vec2 (-e) (-h) - vec2 e h‖ ^ 2 = 4 * e ^ 2 + 4 * h ^ 2 := by
      rw [norm_vec2_sub_sq]; ring
    have ha2 : ‖vec2 e h - vec2 (-e) h‖ ^ 2 = 4 * e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha3 : ‖vec2 e (-h) - vec2 (-e) h‖ ^ 2 = 4 * e ^ 2 + 4 * h ^ 2 := by
      rw [norm_vec2_sub_sq]; ring
    rw [ha0, ha1, ha2, ha3]
    rw [sub_self, abs_zero, abs_of_nonneg (by linarith : 0 ≤ 4 * e ^ 2 - h ^ 2),
      abs_of_nonneg (by nlinarith [sq_nonneg e, sq_nonneg h] : 0 ≤ 4 * e ^ 2 + 4 * h ^ 2 - h ^ 2)]
    ring
  have hFM : F xM = 4 * e ^ 2 + 8 * h ^ 2 := by
    change (unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
      (fourAnchorTwoSensorSensors e)).loss 2 1 xM = 4 * e ^ 2 + 8 * h ^ 2
    rw [loss_fourAnchor_large_formula he hh hh_hi hr₁ hr₂ xM]
    simp only [xM, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h01 : ‖vec2 0 h - vec2 0 h‖ ^ 2 = 0 := by rw [norm_vec2_sub_sq]; ring
    have ha0 : ‖vec2 (-e) h - vec2 0 h‖ ^ 2 = e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha1 : ‖vec2 (-e) (-h) - vec2 0 h‖ ^ 2 = e ^ 2 + 4 * h ^ 2 := by
      rw [norm_vec2_sub_sq]; ring
    have ha2 : ‖vec2 e h - vec2 0 h‖ ^ 2 = e ^ 2 := by rw [norm_vec2_sub_sq]; ring
    have ha3 : ‖vec2 e (-h) - vec2 0 h‖ ^ 2 = e ^ 2 + 4 * h ^ 2 := by
      rw [norm_vec2_sub_sq]; ring
    rw [h01, ha0, ha1, ha2, ha3, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 4 * e ^ 2),
      show e ^ 2 - h ^ 2 = -(h ^ 2 - e ^ 2) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ h ^ 2 - e ^ 2),
      abs_of_nonneg (by nlinarith [sq_nonneg e, sq_nonneg h] : 0 ≤ e ^ 2 + 4 * h ^ 2 - h ^ 2)]
    ring
  linarith

/-- For the 4-anchor, 2-sensor example with `Real.sqrt 2 * e < h < 2 * e` and
`2 * e < r₂ < Real.sqrt (4 * e ^ 2 + h ^ 2)`, the `(2, 1)` unit-disk SNL loss function is not
convex on `Set.univ`. -/
theorem not_convexOn_loss_fourAnchorTwoSensor_large {e h r₂ : ℝ} (he : 0 < e)
    (hh_lo : Real.sqrt 2 * e < h) (hh_hi : h < 2 * e)
    (hr₁ : 2 * e < r₂) (hr₂ : r₂ < Real.sqrt (4 * e ^ 2 + h ^ 2)) :
    ¬ ConvexOn ℝ Set.univ
      ((unitDiskFramework r₂ (fourAnchorTwoSensorAnchors e h)
        (fourAnchorTwoSensorSensors e)).loss 2 1) := by
  intro hconv
  let xA : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 (-e) h, vec2 e h]
  let xB : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 e h, vec2 (-e) h]
  let xM : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![vec2 0 h, vec2 0 h]
  have hmid : (1 / 2 : ℝ) • xA + (1 / 2 : ℝ) • xB = xM := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [xA, xB, xM] <;> ring
  have hineq := hconv.2 (Set.mem_univ xA) (Set.mem_univ xB) (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  have hlt := fourAnchorTwoSensor_large_midpoint_ineq he hh_lo hh_hi hr₁ hr₂
  simp only [smul_eq_mul] at hineq
  linarith

/-- Concrete non-vacuity instance (`e = 1`, `h = 3 / 2`, `r₁ = 7 / 4`, `r₂ = 9 / 4`) witnessing
that enlarging the unit-disk communication radius adds an edge while turning a convex SNL loss
function into a non-convex one. -/
theorem fourAnchorTwoSensor_edge_addition_example :
    let a := fourAnchorTwoSensorAnchors 1 (3 / 2)
    let s := fourAnchorTwoSensorSensors 1
    unitDiskGraph (7 / 4) a s ≤ unitDiskGraph (9 / 4) a s ∧
      ConvexOn ℝ Set.univ ((unitDiskFramework (7 / 4) a s).loss 2 1) ∧
      ¬ ConvexOn ℝ Set.univ ((unitDiskFramework (9 / 4) a s).loss 2 1) := by
  refine ⟨unitDiskGraph_mono (by norm_num) _ _, ?_, ?_⟩
  · exact convexOn_loss_fourAnchorTwoSensor_small (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hlo : Real.sqrt 2 * 1 < (3 / 2 : ℝ) := by
      rw [mul_one, Real.sqrt_lt' (by norm_num)]
      norm_num
    have hhi : (3 / 2 : ℝ) < Real.sqrt (4 * (1 : ℝ) ^ 2 + (3 / 2) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hr2 : (9 / 4 : ℝ) < Real.sqrt (4 * (1 : ℝ) ^ 2 + (3 / 2) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact not_convexOn_loss_fourAnchorTwoSensor_large (by norm_num) hlo (by norm_num)
      (by norm_num) hr2

end Papers.arxiv_2308_02278
