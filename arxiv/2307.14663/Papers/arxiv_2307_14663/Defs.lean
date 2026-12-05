module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haim Kaplan, Matthew J. Katz, Rachel Saban,
   Micha Sharir, "The Unweighted and Weighted Reverse Shortest Path Problem for Disk Graphs",
   arXiv:2307.14663, https://arxiv.org/abs/2307.14663. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core geometric, graph-theoretic, and asymptotic definitions for `arXiv:2307.14663`

This module defines the shared geometric carriers (planar points in `EuclideanSpace ℝ (Fin 2)` and
disks with nonnegative radii), disk intersection and proximity graphs (`SimpleGraph (Fin n)`),
weighted shortest-path distances in `ℝ≥0∞` (attained by minimum-hop simple paths on finite graphs),
finite minimizer selection, and `O*`-asymptotic bounds hiding subpolynomial factors.

## Main definitions

* `Papers.arxiv_2307_14663.Point2D`: Euclidean plane `EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2307_14663.Disk`: a planar disk with center in `Point2D` and radius in `ℝ≥0`.
* `Papers.arxiv_2307_14663.Disk.centerDist`, `Disk.diskDist`, `Disk.diskWeight`: inter-center and
  inter-disk distance functions (`main.tex` Eq. `eq:distD`).
* `Papers.arxiv_2307_14663.proximityGraph`, `intersectionGraph`, `unitDiskGraph`: disk graphs as
  `SimpleGraph (Fin n)`.
* `Papers.arxiv_2307_14663.walkWeight`, `optDist`: exact weighted shortest-path distance in
  `ℝ≥0∞`.
* `Papers.arxiv_2307_14663.minByFinset`: exact finite minimizer over `Finset (Fin n)`.
* `Papers.arxiv_2307_14663.IsSubpoly`, `IsOStar`: subpolynomial and `O*(·)` asymptotics.

## Main results

* `Papers.arxiv_2307_14663.proximityGraph_eq_intersectionGraph_addScale`: reduction of proximity
  graphs to additively scaled intersection graphs (`main.tex:548-551`).
* `Papers.arxiv_2307_14663.exists_minHop_shortest_walk`: existence of a minimum-hop shortest
  simple path for every reachable vertex in a finite nonnegatively weighted graph.
* `Papers.arxiv_2307_14663.isOStar_balance_five_fourths`,
  `Papers.arxiv_2307_14663.isOStar_balance_six_fifths`: exponent balancing for `O*(n^{5/4})`
  and `O*(n^{6/5})`.
-/

public section

namespace Papers.arxiv_2307_14663

open Filter Asymptotics
open scoped NNReal ENNReal

/-! ### Planar points and disks -/

/-- The Euclidean plane `ℝ²` equipped with the standard Euclidean metric. -/
abbrev Point2D : Type := EuclideanSpace ℝ (Fin 2)

/-- A closed disk in the Euclidean plane, specified by its center `center` and nonnegative radius
`radius`. -/
@[ext] structure Disk where
  /-- The center `c_D ∈ ℝ²` of the disk. -/
  center : Point2D
  /-- The nonnegative radius `ρ_D ≥ 0` of the disk. -/
  radius : ℝ≥0

namespace Disk

/-- The Euclidean distance `‖c_D - c_{D'}‖` between the centers of two disks. -/
noncomputable def centerDist (D D' : Disk) : ℝ :=
  dist D.center D'.center

/-- The signed inter-disk distance `dist(D, D') = ‖c_D - c_{D'}‖ - ρ_D - ρ_{D'}`
(`main.tex:591`, Eq. `eq:distD`). -/
noncomputable def diskDist (D D' : Disk) : ℝ :=
  dist D.center D'.center - (D.radius : ℝ) - (D'.radius : ℝ)

/-- The clamped nonnegative inter-disk edge weight `max(dist(D, D'), 0)` (`main.tex:598-599`). -/
noncomputable def diskWeight (D D' : Disk) : ℝ :=
  max (diskDist D D') 0

/-- Additive radius scaling: replaces radius `ρ_D` with `ρ_D + α` (`main.tex:335-339`). -/
@[expose, simps] def addScale (D : Disk) (α : ℝ≥0) : Disk where
  center := D.center
  radius := D.radius + α

/-- Multiplicative radius scaling: replaces radius `ρ_D` with `λ · ρ_D` (`main.tex:520-526`). -/
@[expose, simps] def mulScale (D : Disk) (lam : ℝ≥0) : Disk where
  center := D.center
  radius := lam * D.radius

/-- Symmetry of inter-center distance. -/
theorem centerDist_comm (D D' : Disk) : centerDist D D' = centerDist D' D :=
  dist_comm D.center D'.center

/-- Zero inter-center distance from a disk to itself. -/
@[simp] theorem centerDist_self (D : Disk) : centerDist D D = 0 :=
  dist_self D.center

/-- Nonnegativity of inter-center distance. -/
theorem centerDist_nonneg (D D' : Disk) : 0 ≤ centerDist D D' :=
  dist_nonneg

/-- Triangle inequality for inter-center distances. -/
theorem centerDist_triangle (D₁ D₂ D₃ : Disk) :
    centerDist D₁ D₃ ≤ centerDist D₁ D₂ + centerDist D₂ D₃ :=
  dist_triangle D₁.center D₂.center D₃.center

/-- Explicit formula for `centerDist` in terms of `dist`. -/
theorem centerDist_eq_dist (D D' : Disk) :
    centerDist D D' = dist D.center D'.center := by
  rfl

/-- Explicit formula for `diskDist` in terms of `centerDist`. -/
theorem diskDist_eq (D D' : Disk) :
    diskDist D D' = centerDist D D' - (D.radius : ℝ) - (D'.radius : ℝ) := by
  rfl

/-- Explicit formula for `diskDist` directly in terms of Euclidean `dist`. -/
theorem diskDist_eq_dist (D D' : Disk) :
    diskDist D D' = dist D.center D'.center - (D.radius : ℝ) - (D'.radius : ℝ) := by
  rfl

/-- Symmetry of inter-disk distance. -/
theorem diskDist_comm (D D' : Disk) : diskDist D D' = diskDist D' D := by
  simp only [diskDist, dist_comm]
  ring

/-- Nonnegativity of the clamped inter-disk weight. -/
theorem diskWeight_nonneg (D D' : Disk) : 0 ≤ diskWeight D D' :=
  le_max_right _ _

/-- Symmetry of the clamped inter-disk weight. -/
theorem diskWeight_comm (D D' : Disk) : diskWeight D D' = diskWeight D' D := by
  simp only [diskWeight, diskDist_comm]

/-- Explicit formula for the clamped inter-disk weight. -/
theorem diskWeight_eq_max (D D' : Disk) : diskWeight D D' = max (diskDist D D') 0 := by
  rfl

/-- For non-overlapping disks (`0 ≤ diskDist D D'`), `diskWeight` equals `diskDist`. -/
theorem diskWeight_eq_diskDist {D D' : Disk} (h : 0 ≤ diskDist D D') :
    diskWeight D D' = diskDist D D' :=
  max_eq_left h

/-- Effect of additive radius scaling on `diskDist`. -/
theorem diskDist_addScale (D D' : Disk) (α : ℝ≥0) :
    diskDist (D.addScale α) (D'.addScale α) = diskDist D D' - 2 * (α : ℝ) := by
  simp only [diskDist, addScale, NNReal.coe_add]
  ring

/-- Effect of multiplicative radius scaling on `diskDist`. -/
theorem diskDist_mulScale (D D' : Disk) (lam : ℝ≥0) :
    diskDist (D.mulScale lam) (D'.mulScale lam) =
      centerDist D D' - (lam : ℝ) * ((D.radius : ℝ) + (D'.radius : ℝ)) := by
  simp only [diskDist, centerDist, mulScale, NNReal.coe_mul]
  ring

end Disk

/-- A family of disks is pairwise disjoint (in the proximity-graph sense) if `dist(D_i, D_j) ≥ 0`
for all `i ≠ j` (`main.tex:150, 543`). -/
def IsPairwiseDisjoint {n : ℕ} (D : Fin n → Disk) : Prop :=
  ∀ i j : Fin n, i ≠ j → 0 ≤ Disk.diskDist (D i) (D j)

/-- Characterization of `IsPairwiseDisjoint`. -/
theorem isPairwiseDisjoint_iff {n : ℕ} {D : Fin n → Disk} :
    IsPairwiseDisjoint D ↔ ∀ i j : Fin n, i ≠ j → 0 ≤ Disk.diskDist (D i) (D j) := by
  rfl

/-- A family of disks is a unit-disk family if all disks share a common radius `ρ`. -/
def IsUnitDisks {n : ℕ} (D : Fin n → Disk) : Prop :=
  ∃ ρ : ℝ≥0, ∀ i : Fin n, (D i).radius = ρ

/-- Nonnegative inter-center edge weight function for a family of disks. -/
noncomputable def centerWeightNN {n : ℕ} (D : Fin n → Disk) (i j : Fin n) : ℝ≥0 :=
  ⟨Disk.centerDist (D i) (D j), Disk.centerDist_nonneg _ _⟩

/-- Nonnegative Euclidean edge weight function for a family of planar points. -/
noncomputable def pointWeightNN {n : ℕ} (P : Fin n → Point2D) (i j : Fin n) : ℝ≥0 :=
  ⟨dist (P i) (P j), dist_nonneg⟩

/-- Nonnegative clamped inter-disk edge weight function for a family of disks. -/
noncomputable def diskWeightNN {n : ℕ} (D : Fin n → Disk) (i j : Fin n) : ℝ≥0 :=
  ⟨Disk.diskWeight (D i) (D j), Disk.diskWeight_nonneg _ _⟩

/-- Coercion of `centerWeightNN` to `ℝ`. -/
theorem coe_centerWeightNN {n : ℕ} (D : Fin n → Disk) (i j : Fin n) :
    (centerWeightNN D i j : ℝ) = dist (D i).center (D j).center := by
  rfl

/-- Coercion of `pointWeightNN` to `ℝ`. -/
theorem coe_pointWeightNN {n : ℕ} (P : Fin n → Point2D) (i j : Fin n) :
    (pointWeightNN P i j : ℝ) = dist (P i) (P j) := by
  rfl

/-- Coercion of `diskWeightNN` to `ℝ`. -/
theorem coe_diskWeightNN {n : ℕ} (D : Fin n → Disk) (i j : Fin n) :
    (diskWeightNN D i j : ℝ) = Disk.diskWeight (D i) (D j) := by
  rfl

/-- For pairwise disjoint disks and `i ≠ j`, `diskWeightNN` equals `diskDist`. -/
theorem coe_diskWeightNN_of_pairwiseDisjoint {n : ℕ} {D : Fin n → Disk}
    (hdisj : IsPairwiseDisjoint D) {i j : Fin n} (hij : i ≠ j) :
    (diskWeightNN D i j : ℝ) = Disk.diskDist (D i) (D j) :=
  Disk.diskWeight_eq_diskDist (hdisj i j hij)

/-- Symmetry of `centerWeightNN`. -/
theorem centerWeightNN_comm {n : ℕ} (D : Fin n → Disk) (i j : Fin n) :
    centerWeightNN D i j = centerWeightNN D j i := by
  ext; exact Disk.centerDist_comm (D i) (D j)

/-- Symmetry of `pointWeightNN`. -/
theorem pointWeightNN_comm {n : ℕ} (P : Fin n → Point2D) (i j : Fin n) :
    pointWeightNN P i j = pointWeightNN P j i := by
  ext; exact dist_comm (P i) (P j)

/-- Symmetry of `diskWeightNN`. -/
theorem diskWeightNN_comm {n : ℕ} (D : Fin n → Disk) (i j : Fin n) :
    diskWeightNN D i j = diskWeightNN D j i := by
  ext; exact Disk.diskWeight_comm (D i) (D j)

/-! ### Disk intersection, proximity, and unit-disk graphs -/

/-- The proximity graph `G_r` of `n` disks in the plane (`main.tex:147-149, 588-592`):
two distinct disks `D_i, D_j` are adjacent iff `dist(D_i, D_j) ≤ r`. -/
noncomputable def proximityGraph {n : ℕ} (D : Fin n → Disk) (r : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ Disk.diskDist (D i) (D j) ≤ r
  symm := ⟨fun _ _ ⟨hne, hle⟩ => ⟨hne.symm, by rwa [Disk.diskDist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency characterization for `proximityGraph`. -/
theorem proximityGraph_adj_iff {n : ℕ} (D : Fin n → Disk) (r : ℝ) (i j : Fin n) :
    (proximityGraph D r).Adj i j ↔ i ≠ j ∧ Disk.diskDist (D i) (D j) ≤ r := by
  rfl

/-- The intersection graph `G^×` of `n` disks (`main.tex:284-288`): `proximityGraph D 0`. -/
noncomputable def intersectionGraph {n : ℕ} (D : Fin n → Disk) : SimpleGraph (Fin n) :=
  proximityGraph D 0

/-- `intersectionGraph D` equals `proximityGraph D 0`. -/
theorem intersectionGraph_eq_proximityGraph_zero {n : ℕ} (D : Fin n → Disk) :
    intersectionGraph D = proximityGraph D 0 := by
  rfl

/-- Adjacency characterization for `intersectionGraph`. -/
theorem intersectionGraph_adj_iff {n : ℕ} (D : Fin n → Disk) (i j : Fin n) :
    (intersectionGraph D).Adj i j ↔
      i ≠ j ∧ dist (D i).center (D j).center ≤ (D i).radius + (D j).radius := by
  simp only [intersectionGraph, proximityGraph_adj_iff, Disk.diskDist]
  constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by linarith⟩

/-- The unit disk graph `G_r` of `n` points in the plane (`main.tex:905`):
two distinct points `p_i, p_j` are adjacent iff `‖p_i - p_j‖ ≤ r`. -/
noncomputable def unitDiskGraph {n : ℕ} (P : Fin n → Point2D) (r : ℝ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ dist (P i) (P j) ≤ r
  symm := ⟨fun _ _ ⟨hne, hle⟩ => ⟨hne.symm, by rwa [dist_comm]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Adjacency characterization for `unitDiskGraph`. -/
theorem unitDiskGraph_adj_iff {n : ℕ} (P : Fin n → Point2D) (r : ℝ) (i j : Fin n) :
    (unitDiskGraph P r).Adj i j ↔ i ≠ j ∧ dist (P i) (P j) ≤ r := by
  rfl

/-- Increasing the threshold `r` only adds edges to `proximityGraph`. -/
theorem proximityGraph_mono {n : ℕ} (D : Fin n → Disk) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    proximityGraph D r₁ ≤ proximityGraph D r₂ :=
  fun _ _ ⟨hne, hle⟩ => ⟨hne, hle.trans h⟩

/-- Increasing the threshold `r` only adds edges to `unitDiskGraph`. -/
theorem unitDiskGraph_mono {n : ℕ} (P : Fin n → Point2D) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    unitDiskGraph P r₁ ≤ unitDiskGraph P r₂ :=
  fun _ _ ⟨hne, hle⟩ => ⟨hne, hle.trans h⟩

/-- Increasing an additive radius shift only adds edges to the scaled intersection graph. -/
theorem intersectionGraph_addScale_mono {n : ℕ} (D : Fin n → Disk) {α₁ α₂ : ℝ≥0} (h : α₁ ≤ α₂) :
    intersectionGraph (fun i => (D i).addScale α₁) ≤
      intersectionGraph (fun i => (D i).addScale α₂) := by
  intro i j hij
  rw [intersectionGraph_adj_iff] at hij ⊢
  refine ⟨hij.1, ?_⟩
  have hα : (α₁ : ℝ) ≤ (α₂ : ℝ) := h
  simp only [Disk.addScale_center, Disk.addScale_radius, NNReal.coe_add] at hij ⊢
  linarith [hij.2]

/-- Increasing a multiplicative radius scale factor only adds edges to the scaled intersection
graph. -/
theorem intersectionGraph_mulScale_mono {n : ℕ} (D : Fin n → Disk) {lam₁ lam₂ : ℝ≥0}
    (h : lam₁ ≤ lam₂) :
    intersectionGraph (fun i => (D i).mulScale lam₁) ≤
      intersectionGraph (fun i => (D i).mulScale lam₂) := by
  intro i j hij
  rw [intersectionGraph_adj_iff] at hij ⊢
  refine ⟨hij.1, ?_⟩
  have hl : (lam₁ : ℝ) ≤ (lam₂ : ℝ) := h
  simp only [Disk.mulScale_center, Disk.mulScale_radius, NNReal.coe_mul] at hij ⊢
  nlinarith [hij.2, (D i).radius.coe_nonneg, (D j).radius.coe_nonneg]

/-- Reduction of proximity graphs to additively scaled intersection graphs (`main.tex:548-551`):
`G_r(D)` equals the intersection graph obtained by adding `r / 2` to every disk radius. -/
theorem proximityGraph_eq_intersectionGraph_addScale {n : ℕ} (D : Fin n → Disk) {r : ℝ}
    (hr : 0 ≤ r) :
    proximityGraph D r =
      intersectionGraph (fun i => (D i).addScale ⟨r / 2, by positivity⟩) := by
  ext i j
  rw [proximityGraph_adj_iff, intersectionGraph_adj_iff]
  change i ≠ j ∧ dist (D i).center (D j).center - (D i).radius - (D j).radius ≤ r ↔
    i ≠ j ∧ dist (D i).center (D j).center ≤
      ((D i).radius + (r / 2 : ℝ)) + ((D j).radius + (r / 2 : ℝ))
  constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by linarith⟩

/-- A unit disk graph with threshold `r ≥ 0` equals the intersection graph of disks of radius
`r / 2` (`main.tex:905`). -/
theorem unitDiskGraph_eq_intersectionGraph {n : ℕ} (P : Fin n → Point2D) {r : ℝ} (hr : 0 ≤ r) :
    unitDiskGraph P r = intersectionGraph (fun i => ⟨P i, ⟨r / 2, by positivity⟩⟩) := by
  ext i j
  rw [unitDiskGraph_adj_iff, intersectionGraph_adj_iff]
  change i ≠ j ∧ dist (P i) (P j) ≤ r ↔
    i ≠ j ∧ dist (P i) (P j) ≤ (r / 2 : ℝ) + (r / 2 : ℝ)
  constructor <;> rintro ⟨hne, h⟩ <;> exact ⟨hne, by linarith⟩

/-- A unit disk graph equals the proximity graph of zero-radius disks centered at `P`. -/
theorem unitDiskGraph_eq_proximityGraph_zero {n : ℕ} (P : Fin n → Point2D) (r : ℝ) :
    unitDiskGraph P r = proximityGraph (fun i => ⟨P i, 0⟩) r := by
  ext i j
  simp [unitDiskGraph_adj_iff, proximityGraph_adj_iff, Disk.diskDist]

/-- Extended graph distance is at most `k` iff there exists a walk of length at most `k`. -/
theorem edist_le_iff_exists_walk {V : Type*} (G : SimpleGraph V) (s t : V) (k : ℕ) :
    G.edist s t ≤ (k : ℕ∞) ↔ ∃ p : G.Walk s t, p.length ≤ k := by
  constructor
  · intro hle
    have hne : G.edist s t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    refine ⟨p, ?_⟩
    rw [← hp] at hle
    exact Nat.cast_le.mp hle
  · rintro ⟨p, hp⟩
    exact (G.edist_le p).trans (Nat.cast_le.mpr hp)

/-! ### Weighted shortest paths in `ℝ≥0∞` -/

/-- Total nonnegative weight of a walk `p` in `G` under weight function `w : V → V → ℝ≥0`. -/
def walkWeight {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0) :
    ∀ {u v : V}, G.Walk u v → ℝ≥0
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + walkWeight w p

@[simp] theorem walkWeight_nil {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0) (u : V) :
    walkWeight w (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by
  rfl

@[simp] theorem walkWeight_cons {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w u v + walkWeight w p := by
  rfl

/-- Weight of a concatenated walk equals the sum of the two weights. -/
theorem walkWeight_append {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Weight of a walk mapped into a larger graph `G ≤ H` is unchanged. -/
theorem walkWeight_mapLe {V : Type*} {G H : SimpleGraph V} (hle : G ≤ H) (w : V → V → ℝ≥0)
    {u v : V} (p : G.Walk u v) :
    walkWeight w (p.mapLe hle) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Bypassing a subwalk starting at an earlier occurrence does not increase nonnegative weight. -/
theorem walkWeight_dropUntil_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ≥0) {u v x : V} (p : G.Walk u v) (hx : x ∈ p.support) :
    walkWeight w (p.dropUntil x hx) ≤ walkWeight w p := by
  have h := SimpleGraph.Walk.take_spec p hx
  have hsum : walkWeight w (p.takeUntil x hx) + walkWeight w (p.dropUntil x hx) =
      walkWeight w p := by
    rw [← walkWeight_append, h]
  rw [← hsum]
  exact le_add_of_nonneg_left zero_le

/-- Shortening a walk to a simple path via `bypass` does not increase its nonnegative weight. -/
theorem walkWeight_bypass_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → ℝ≥0) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with ha
    · exact (walkWeight_dropUntil_le w p.bypass ha).trans (ih.trans le_add_self)
    · simp only [walkWeight_cons]
      exact add_le_add_right ih (w a b)

/-- Exact weighted shortest-path distance `optdist(s, v) ∈ ℝ≥0∞` from `s` to `v` in `G` with
nonnegative edge weights `w`, equal to `⊤` iff `v` is unreachable from `s`. -/
noncomputable def optDist {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ≥0) (s v : V) : ℝ≥0∞ :=
  ⨅ (p : G.Walk s v), ((walkWeight w p : ℝ≥0) : ℝ≥0∞)

/-- Shortest-path distance from `s` to itself is `0`. -/
@[simp] theorem optDist_self {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ≥0) (s : V) :
    optDist G w s s = 0 :=
  le_antisymm (iInf_le_of_le SimpleGraph.Walk.nil (by simp)) zero_le

/-- Every walk gives an upper bound on `optDist`. -/
theorem optDist_le_walkWeight {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s v : V} (p : G.Walk s v) :
    optDist G w s v ≤ ((walkWeight w p : ℝ≥0) : ℝ≥0∞) :=
  iInf_le _ p

/-- Lower bound on `optDist` from a uniform lower bound on all walks. -/
theorem le_optDist_of_forall_walk {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s v : V} {x : ℝ≥0∞} (h : ∀ p : G.Walk s v, x ≤ ((walkWeight w p : ℝ≥0) : ℝ≥0∞)) :
    x ≤ optDist G w s v :=
  le_iInf h

/-- Edge relaxation / triangle inequality for `optDist`. -/
theorem optDist_le_add_edge {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s u v : V} (h : G.Adj u v) :
    optDist G w s v ≤ optDist G w s u + (w u v : ℝ≥0∞) := by
  simp only [optDist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  have hwalk : optDist G w s v ≤ ((walkWeight w (p.append (.cons h .nil)) : ℝ≥0) : ℝ≥0∞) :=
    optDist_le_walkWeight w _
  simpa [optDist, walkWeight_append, ENNReal.coe_add] using hwalk

/-- `optDist G w s v = ⊤` iff `v` is not reachable from `s` in `G`. -/
theorem optDist_eq_top_iff_not_reachable {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (s v : V) : optDist G w s v = ⊤ ↔ ¬ G.Reachable s v := by
  constructor
  · intro htop hreach
    obtain ⟨p⟩ := hreach
    have hle : optDist G w s v ≤ ((walkWeight w p : ℝ≥0) : ℝ≥0∞) := optDist_le_walkWeight w p
    rw [htop] at hle
    exact absurd (top_le_iff.mp hle) ENNReal.coe_ne_top
  · intro hnot
    have : IsEmpty (G.Walk s v) := ⟨fun p => hnot ⟨p⟩⟩
    simp [optDist]

/-- `optDist G w s v ≠ ⊤` iff `v` is reachable from `s` in `G`. -/
theorem optDist_ne_top_iff_reachable {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ≥0)
    (s v : V) : optDist G w s v ≠ ⊤ ↔ G.Reachable s v := by
  rw [ne_eq, optDist_eq_top_iff_not_reachable, not_not]

/-- Adding edges to `G` can only decrease `optDist`. -/
theorem optDist_anti {V : Type*} {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (w : V → V → ℝ≥0)
    (s v : V) : optDist G₂ w s v ≤ optDist G₁ w s v := by
  refine le_iInf fun p => ?_
  have h := optDist_le_walkWeight w (p.mapLe hle)
  rwa [walkWeight_mapLe] at h

private theorem isPath_of_length_bypass_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} (p : G.Walk u v) (h : p.bypass.length = p.length) : p.IsPath := by
  induction p with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons a b c hab p ih =>
    simp only [SimpleGraph.Walk.bypass] at h
    split_ifs at h with ha
    · have h1 : (p.bypass.dropUntil a ha).length ≤ p.bypass.length :=
        SimpleGraph.Walk.length_dropUntil_le_length p.bypass ha
      have h2 : p.bypass.length ≤ p.length := SimpleGraph.Walk.length_bypass_le_length p
      simp only [SimpleGraph.Walk.length_cons] at h
      omega
    · simp only [SimpleGraph.Walk.length_cons, Nat.add_right_cancel_iff] at h
      have hp : p.IsPath := ih h
      have hnotmem : a ∉ p.support := by
        intro hmem
        rw [hp.bypass_eq_self] at ha
        exact ha hmem
      exact SimpleGraph.Walk.IsPath.cons hp hnotmem

/-- On a finite graph, every reachable vertex admits a shortest simple path attaining `optDist`. -/
theorem exists_shortest_path {V : Type*} [Finite V] {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s v : V} (hreach : G.Reachable s v) :
    ∃ p : G.Path s v, ((walkWeight w p.1 : ℝ≥0) : ℝ≥0∞) = optDist G w s v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hne_path : Nonempty (G.Path s v) := by
    obtain ⟨q⟩ := hreach
    exact ⟨q.toPath⟩
  -- Every simple path maps injectively to its `Nodup` support list, whose length is ≤ `card V`.
  have hinj : Function.Injective (fun p : G.Path s v =>
      (⟨p.1.support, by
        have hle : p.1.support.length ≤ Fintype.card V :=
          p.2.support_nodup.length_le_card
        exact hle⟩ : { l : List V // l.length ≤ Fintype.card V })) := by
    intro p₁ p₂ h
    ext1
    exact SimpleGraph.Walk.ext_support (Subtype.ext_iff.mp h)
  have hfin_sub : Finite { l : List V // l.length ≤ Fintype.card V } := by
    let φ : { l : List V // l.length ≤ Fintype.card V } →
        Fin (Fintype.card V + 1) × (Fin (Fintype.card V) → Option V) :=
      fun l => (⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i => l.1[i.val]?)
    refine Finite.of_injective φ fun l₁ l₂ h => ?_
    have hlen : l₁.1.length = l₂.1.length := congrArg (fun x => x.1.val) h
    have hget : ∀ i : Fin (Fintype.card V), l₁.1[i.val]? = l₂.1[i.val]? :=
      fun i => congrFun (congrArg Prod.snd h) i
    apply Subtype.ext
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    have hi_lt : i < Fintype.card V := lt_of_lt_of_le hi₁ l₁.2
    have hopt := hget ⟨i, hi_lt⟩
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hopt
    exact Option.some.inj hopt
  have : Finite (G.Path s v) := Finite.of_injective _ hinj
  have hfin : (Set.range fun p : G.Path s v => ((walkWeight w p.1 : ℝ≥0) : ℝ≥0∞)).Finite :=
    Set.finite_range _
  have hne : (Set.range fun p : G.Path s v => ((walkWeight w p.1 : ℝ≥0) : ℝ≥0∞)).Nonempty :=
    Set.range_nonempty _
  obtain ⟨m, hm_mem, hm_le⟩ := hfin.exists_minimalFor id _ hne
  obtain ⟨p₀, rfl⟩ := hm_mem
  refine ⟨p₀, le_antisymm ?_ (optDist_le_walkWeight w p₀.1)⟩
  refine le_iInf fun q => ?_
  have hbp : ((walkWeight w q.toPath.1 : ℝ≥0) : ℝ≥0∞) ≤ ((walkWeight w q : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast walkWeight_bypass_le w q
  have hmin : ((walkWeight w p₀.1 : ℝ≥0) : ℝ≥0∞) ≤ ((walkWeight w q.toPath.1 : ℝ≥0) : ℝ≥0∞) := by
    by_contra hlt
    push Not at hlt
    have heq := hm_le (Set.mem_range_self q.toPath) (le_of_lt hlt)
    exact not_lt_of_ge heq hlt
  exact hmin.trans hbp

/-- On a finite graph, every reachable vertex admits a **minimum-hop** shortest simple path:
a path `p : G.Walk s v` with `p.IsPath`, `walkWeight w p = optDist G w s v`, and minimum `length`
among all walks achieving `optDist G w s v`. -/
theorem exists_minHop_shortest_walk {V : Type*} [Finite V] {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s v : V} (hreach : G.Reachable s v) :
    ∃ p : G.Walk s v, p.IsPath ∧ ((walkWeight w p : ℝ≥0) : ℝ≥0∞) = optDist G w s v ∧
      ∀ q : G.Walk s v, ((walkWeight w q : ℝ≥0) : ℝ≥0∞) = optDist G w s v →
        p.length ≤ q.length := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_shortest_path w hreach
  let P : ℕ → Prop := fun k => ∃ p : G.Walk s v,
    p.length = k ∧ ((walkWeight w p : ℝ≥0) : ℝ≥0∞) = optDist G w s v
  have hex : ∃ k, P k := ⟨p₀.1.length, p₀.1, rfl, hp₀⟩
  obtain ⟨p, hlen, hw⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk s v, ((walkWeight w q : ℝ≥0) : ℝ≥0∞) = optDist G w s v →
      p.length ≤ q.length := by
    intro q hq
    rw [hlen]
    exact Nat.find_min' hex ⟨q, rfl, hq⟩
  refine ⟨p, ?_, hw, hmin⟩
  have hbp_le : ((walkWeight w p.bypass : ℝ≥0) : ℝ≥0∞) ≤ optDist G w s v :=
    (ENNReal.coe_le_coe.mpr (walkWeight_bypass_le w p)).trans hw.le
  have hbp_eq : ((walkWeight w p.bypass : ℝ≥0) : ℝ≥0∞) = optDist G w s v :=
    le_antisymm hbp_le (optDist_le_walkWeight w p.bypass)
  have hlen_le : p.length ≤ p.bypass.length := hmin p.bypass hbp_eq
  have hlen_eq : p.bypass.length = p.length :=
    le_antisymm (SimpleGraph.Walk.length_bypass_le_length p) hlen_le
  exact isPath_of_length_bypass_eq p hlen_eq

/-- Optimal-substructure property: if `p.append q` attains `optDist G w s v`, then its prefix `p`
attains `optDist G w s u`. -/
theorem optDist_prefix_of_append {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s u v : V} (p : G.Walk s u) (q : G.Walk u v)
    (hopt : ((walkWeight w (p.append q) : ℝ≥0) : ℝ≥0∞) = optDist G w s v) :
    ((walkWeight w p : ℝ≥0) : ℝ≥0∞) = optDist G w s u := by
  refine le_antisymm ?_ (optDist_le_walkWeight w p)
  by_contra hlt
  push Not at hlt
  have hex : ∃ p' : G.Walk s u,
      ((walkWeight w p' : ℝ≥0) : ℝ≥0∞) < ((walkWeight w p : ℝ≥0) : ℝ≥0∞) := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hlt (le_iInf hall)
  obtain ⟨p', hp'⟩ := hex
  have hlt2 : ((walkWeight w (p'.append q) : ℝ≥0) : ℝ≥0∞) <
      ((walkWeight w (p.append q) : ℝ≥0) : ℝ≥0∞) := by
    simp only [walkWeight_append, ENNReal.coe_add]
    exact ENNReal.add_lt_add_right ENNReal.coe_ne_top hp'
  rw [hopt] at hlt2
  exact not_le_of_gt hlt2 (optDist_le_walkWeight w (p'.append q))

/-- Optimal-substructure property for a single final edge `p.append (.cons h .nil)`. -/
theorem optDist_eq_add_last_edge {V : Type*} {G : SimpleGraph V} (w : V → V → ℝ≥0)
    {s u v : V} (p : G.Walk s u) (h : G.Adj u v)
    (hopt : ((walkWeight w (p.append (.cons h .nil)) : ℝ≥0) : ℝ≥0∞) = optDist G w s v) :
    optDist G w s v = optDist G w s u + (w u v : ℝ≥0∞) := by
  have hp := optDist_prefix_of_append w p (.cons h .nil) hopt
  rw [← hopt, walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, ENNReal.coe_add, hp]

/-- Lower bound on Euclidean walk weight by the straight-line Euclidean distance. -/
theorem dist_le_walkWeight_point {n : ℕ} (P : Fin n → Point2D) {G : SimpleGraph (Fin n)}
    {u v : Fin n} (p : G.Walk u v) :
    dist (P u) (P v) ≤ (walkWeight (pointWeightNN P) p : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c _ p ih =>
    simp only [walkWeight_cons, NNReal.coe_add, coe_pointWeightNN]
    exact (dist_triangle (P a) (P b) (P c)).trans (add_le_add_right ih _)

/-! ### Exact finite minimizer over a `Finset` -/

/-- Select a minimizer of `f : β → α` over a finite set `S : Finset β`, returning `none`
iff `S = ∅`. -/
noncomputable def minByFinset {β α : Type*} [LinearOrder α]
    (S : Finset β) (f : β → α) : Option β := by
  classical
  exact if hS : S.Nonempty then
    some (S.exists_min_image f hS).choose
  else none

/-- `minByFinset S f = none` iff `S` is empty. -/
theorem minByFinset_eq_none_iff {β α : Type*} [LinearOrder α]
    (S : Finset β) (f : β → α) :
    minByFinset S f = none ↔ S = ∅ := by
  classical
  simp only [minByFinset]
  split_ifs with hS
  · exact ⟨False.elim, fun h => absurd (h ▸ hS) Finset.not_nonempty_empty⟩
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.mp hS, fun _ => rfl⟩

/-- `minByFinset ∅ f = none`. -/
@[simp] theorem minByFinset_empty {β α : Type*} [LinearOrder α] (f : β → α) :
    minByFinset (∅ : Finset β) f = none :=
  (minByFinset_eq_none_iff ∅ f).mpr rfl

/-- If `minByFinset S f = some x`, then `x ∈ S`. -/
theorem minByFinset_mem {β α : Type*} [LinearOrder α]
    {S : Finset β} {f : β → α} {x : β}
    (h : minByFinset S f = some x) : x ∈ S := by
  classical
  simp only [minByFinset] at h
  split_ifs at h with hS
  cases h
  exact (S.exists_min_image f hS).choose_spec.1

/-- If `minByFinset S f = some x`, then `f x ≤ f y` for every `y ∈ S`. -/
theorem minByFinset_le {β α : Type*} [LinearOrder α]
    {S : Finset β} {f : β → α} {x : β}
    (h : minByFinset S f = some x) {y : β} (hy : y ∈ S) : f x ≤ f y := by
  classical
  simp only [minByFinset] at h
  split_ifs at h with hS
  cases h
  exact (S.exists_min_image f hS).choose_spec.2 y hy

/-- When `S` is nonempty, `minByFinset S f` returns `some x` with `x ∈ S` minimizing `f`. -/
theorem exists_minByFinset_of_nonempty {β α : Type*} [LinearOrder α]
    {S : Finset β} (hS : S.Nonempty) (f : β → α) :
    ∃ x ∈ S, minByFinset S f = some x ∧ ∀ y ∈ S, f x ≤ f y := by
  cases h : minByFinset S f with
  | none =>
    exact absurd ((minByFinset_eq_none_iff S f).mp h ▸ hS) Finset.not_nonempty_empty
  | some x =>
    exact ⟨x, minByFinset_mem h, rfl, fun _ hy => minByFinset_le h hy⟩

/-! ### Subpolynomial factors and `O*(·)` asymptotics -/

/-- A function `s : ℕ → ℝ` is subpolynomial (`n^{o(1)}`) if `s(n) = O(n^ε)` for every `ε > 0`. -/
def IsSubpoly (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → s =O[atTop] fun n : ℕ => (n : ℝ) ^ ε

/-- `f = O*(g)` means `f(n) = O(g(n) · n^ε)` for every `ε > 0`, hiding subpolynomial factors
(`main.tex:106-107`, Footnote 1). -/
def IsOStar (f g : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → f =O[atTop] fun n : ℕ => g n * (n : ℝ) ^ ε

/-- Any constant function is subpolynomial. -/
theorem isSubpoly_const (c : ℝ) : IsSubpoly (fun _ => c) := by
  intro ε hε
  refine IsBigO.of_bound |c| ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  nlinarith [abs_nonneg c]

/-- Product of two subpolynomial functions is subpolynomial. -/
theorem isSubpoly_mul {s₁ s₂ : ℕ → ℝ} (h₁ : IsSubpoly s₁) (h₂ : IsSubpoly s₂) :
    IsSubpoly (fun n => s₁ n * s₂ n) := by
  intro ε hε
  have h1 := h₁ (ε / 2) (by positivity)
  have h2 := h₂ (ε / 2) (by positivity)
  have hmul := h1.mul h2
  refine hmul.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [one_mul, ← Real.rpow_add hpos]
  have hsum : ε / 2 + ε / 2 = ε := by ring
  rw [hsum]

/-- `(Nat.log 2 n + 1)^k` is subpolynomial for every fixed `k : ℕ`. -/
theorem isSubpoly_natLog_add_one_pow (k : ℕ) :
    IsSubpoly (fun n : ℕ => ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k) := by
  intro ε hε
  have hlog : (fun x : ℝ => Real.log x ^ (k : ℝ)) =O[atTop] fun x : ℝ => x ^ ε :=
    (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).isBigO
  have hnat : (fun n : ℕ => Real.log (n : ℝ) ^ (k : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ε :=
    hlog.comp_tendsto tendsto_natCast_atTop_atTop
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hle_log : (fun n : ℕ => ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ k) =O[atTop]
      fun n : ℕ => Real.log (n : ℝ) ^ (k : ℝ) := by
    refine IsBigO.of_bound ((2 / Real.log 2) ^ k) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := by
      exact Real.log_le_log (by norm_num) (by linarith)
    have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hnat_log_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by positivity) hpow_le
      simpa [Real.log_pow] using h1
    have hbase : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
      have h1 : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr hnat_log_le
      have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
        (le_div_iff₀ hlog2_pos).mpr (by linarith)
      push_cast
      linarith [show (2 / Real.log 2) * Real.log (n : ℝ) =
        Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2 by ring]
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := le_trans hlog2_pos.le hlog_ge
    rw [Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg _), Real.rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hbase k
  exact hle_log.trans hnat

/-- `√(Nat.log 2 n + 1)` is subpolynomial. -/
theorem isSubpoly_sqrt_natLog_add_one :
    IsSubpoly (fun n : ℕ => ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  intro ε hε
  have h1 := isSubpoly_natLog_add_one_pow 1 ε hε
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_ge_atTop 1] with n _
  have hge1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), pow_one]
  exact Real.rpow_le_self_of_one_le hge1 (by norm_num)

/-- If `f = O(g · s)` with `s` subpolynomial, then `f = O*(g)`. -/
theorem isOStar_of_isBigO_mul_isSubpoly {f g s : ℕ → ℝ} (hs : IsSubpoly s)
    (h : f =O[atTop] fun n => g n * s n) : IsOStar f g := by
  intro ε hε
  exact h.trans ((isBigO_refl g atTop).mul (hs ε hε))

/-- Sum of two `O*(g)` functions is `O*(g)` when `g` is eventually nonnegative. -/
theorem isOStar_add {f₁ f₂ g : ℕ → ℝ} (h₁ : IsOStar f₁ g) (h₂ : IsOStar f₂ g) :
    IsOStar (fun n => f₁ n + f₂ n) g :=
  fun ε hε => (h₁ ε hε).add (h₂ ε hε)

/-- Characterization of `IsSubpoly`. -/
theorem isSubpoly_iff {s : ℕ → ℝ} :
    IsSubpoly s ↔ ∀ ε : ℝ, 0 < ε → s =O[atTop] fun n : ℕ => (n : ℝ) ^ ε := by
  rfl

/-- Characterization of `IsOStar`. -/
theorem isOStar_iff {f g : ℕ → ℝ} :
    IsOStar f g ↔ ∀ ε : ℝ, 0 < ε → f =O[atTop] fun n : ℕ => g n * (n : ℝ) ^ ε := by
  rfl

/-- Multiplying an `O*(g)` function by a constant preserves `O*(g)`. -/
theorem isOStar_const_mul_left {f g : ℕ → ℝ} (c : ℝ) (h : IsOStar f g) :
    IsOStar (fun n => c * f n) g :=
  fun ε hε => (h ε hε).const_mul_left c

/-- If `D(n) = O*(n)` and `α ≥ 1`, then `D(n) · (log₂ n + 1) = O*(n^α)`. -/
theorem isOStar_mul_natLog_of_rpow_ge_one {D : ℕ → ℝ} {α : ℝ} (hα : 1 ≤ α)
    (hD : IsOStar D (fun n => (n : ℝ))) :
    IsOStar (fun n => D n * ((Nat.log 2 n + 1 : ℕ) : ℝ)) (fun n => (n : ℝ) ^ α) := by
  intro ε hε
  have h1 := hD (ε / 2) (by positivity)
  have h2 := isSubpoly_natLog_add_one_pow 1 (ε / 2) (by positivity)
  have hprod : (fun n => D n * ((Nat.log 2 n + 1 : ℕ) : ℝ)) =O[atTop]
      fun n => ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) := by
    simpa only [pow_one] using h1.mul h2
  refine hprod.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpow1 : (n : ℝ) ≤ (n : ℝ) ^ α := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hn1 hα
  have hsum : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  calc ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2)
      = (n : ℝ) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = (n : ℝ) * (n : ℝ) ^ ε := by rw [hsum]
    _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hpow1 (by positivity)

/-- Pointwise dominance preserves `O*(g)` for nonnegative functions. -/
theorem isOStar_of_le {f₁ f₂ g : ℕ → ℝ} (hf₁ : ∀ᶠ n in atTop, 0 ≤ f₁ n)
    (hle : ∀ᶠ n in atTop, f₁ n ≤ f₂ n) (h₂ : IsOStar f₂ g) : IsOStar f₁ g := by
  intro ε hε
  refine (IsBigO.of_bound 1 ?_).trans (h₂ ε hε)
  filter_upwards [hf₁, hle] with n h0 hle_n
  rw [one_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (h0.trans hle_n)]
  exact hle_n

/-- Balancing the arbitrary-disk RSP bound (`main.tex:508-511`):
choosing `L(n) = ⌈n^{1/2}⌉` balances `s(n) · n^{3/2} / L^{1/2} + L^{1/2} · D(n) · √(log n)` to
`O*(n^{5/4})` whenever `s` is subpolynomial and `D(n) = O*(n)`. -/
theorem isOStar_balance_five_fourths {s D : ℕ → ℝ} (hs : IsSubpoly s)
    (hD : IsOStar D (fun n => (n : ℝ))) :
    IsOStar
      (fun n =>
        s n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) ^ (1 / 2 : ℝ))) +
          ((Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ)) : ℝ) ^ (1 / 2 : ℝ)) * D n *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
      (fun n => (n : ℝ) ^ (5 / 4 : ℝ)) := by
  let L : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (1 / 2 : ℝ))
  change IsOStar
    (fun n => s n * ((n : ℝ) ^ (3 / 2 : ℝ) / ((L n : ℝ) ^ (1 / 2 : ℝ))) +
      ((L n : ℝ) ^ (1 / 2 : ℝ)) * D n * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (fun n => (n : ℝ) ^ (5 / 4 : ℝ))
  apply isOStar_add
  · -- First term: `s(n) · n^{3/2} / L(n)^{1/2} = O*(n^{5/4})` since `L(n) ≥ n^{1/2}`.
    refine isOStar_of_isBigO_mul_isSubpoly hs ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_ge : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (L n : ℝ) := Nat.le_ceil _
    have hL_rpow : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (L n : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (L n : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hL_ge (by positivity)
      rwa [← Real.rpow_mul hnpos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at h1
    have hdiv : (n : ℝ) ^ (3 / 2 : ℝ) / (L n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (5 / 4 : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hL_rpow)]
      calc (n : ℝ) ^ (3 / 2 : ℝ)
          = (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hnpos]; norm_num
        _ ≤ (n : ℝ) ^ (5 / 4 : ℝ) * (L n : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_rpow (by positivity)
    rw [one_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) / (L n : ℝ) ^ (1 / 2 : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (5 / 4 : ℝ)), mul_comm |s n|]
    exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  · -- Second term: `L(n)^{1/2} · D(n) · √(log n + 1) = O*(n^{5/4})` since `L(n) ≤ 2 · n^{1/2}`.
    intro ε hε
    have hD_eps := hD (ε / 2) (by positivity)
    have hlog_eps := isSubpoly_sqrt_natLog_add_one (ε / 2) (by positivity)
    have hL_O : (fun n : ℕ => (L n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ) := by
      refine IsBigO.of_bound ((2 : ℝ) ^ (1 / 2 : ℝ)) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hL_le : (L n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hlt : (L n : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hpow : (L n : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc (L n : ℝ) ^ (1 / 2 : ℝ)
            ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hL_le (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul hnpos.le]; norm_num
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact hpow
    have hprod := (hL_O.mul hD_eps).mul hlog_eps
    refine hprod.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have heq : (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) =
        (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ ε := by
      have h1 : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (n : ℝ) ^ (1 / 4 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2)
          = ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 : ℝ)) *
              ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by rw [← h1]; ring
        _ = (n : ℝ) ^ (1 / 4 + 1 : ℝ) * (n : ℝ) ^ (ε / 2 + ε / 2) := by
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
        _ = (n : ℝ) ^ (5 / 4 : ℝ) * (n : ℝ) ^ ε := by
            congr 1 <;> congr 1 <;> ring
    exact le_of_eq heq

/-- Balancing the unit-disk RSP bound (`main.tex:559-564`):
choosing `L(n) = ⌈n^{2/5}⌉` balances `s(n) · n^{4/3} / L^{1/3} + L^{1/2} · D(n) · √(log n)` to
`O*(n^{6/5})` whenever `s` is subpolynomial and `D(n) = O*(n)`. -/
theorem isOStar_balance_six_fifths {s D : ℕ → ℝ} (hs : IsSubpoly s)
    (hD : IsOStar D (fun n => (n : ℝ))) :
    IsOStar
      (fun n =>
        s n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ)) : ℝ) ^ (1 / 3 : ℝ))) +
          ((Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ)) : ℝ) ^ (1 / 2 : ℝ)) * D n *
            ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
      (fun n => (n : ℝ) ^ (6 / 5 : ℝ)) := by
  let L : ℕ → ℕ := fun n => Nat.ceil ((n : ℝ) ^ (2 / 5 : ℝ))
  change IsOStar
    (fun n => s n * ((n : ℝ) ^ (4 / 3 : ℝ) / ((L n : ℝ) ^ (1 / 3 : ℝ))) +
      ((L n : ℝ) ^ (1 / 2 : ℝ)) * D n * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ))
    (fun n => (n : ℝ) ^ (6 / 5 : ℝ))
  apply isOStar_add
  · refine isOStar_of_isBigO_mul_isSubpoly hs ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL_ge : (n : ℝ) ^ (2 / 5 : ℝ) ≤ (L n : ℝ) := Nat.le_ceil _
    have hL_rpow : (n : ℝ) ^ (2 / 15 : ℝ) ≤ (L n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (1 / 3 : ℝ) ≤ (L n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hL_ge (by positivity)
      rwa [← Real.rpow_mul hnpos.le, show (2 / 5 : ℝ) * (1 / 3 : ℝ) = 2 / 15 by norm_num] at h1
    have hdiv : (n : ℝ) ^ (4 / 3 : ℝ) / (L n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (6 / 5 : ℝ) := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hL_rpow)]
      calc (n : ℝ) ^ (4 / 3 : ℝ)
          = (n : ℝ) ^ (6 / 5 : ℝ) * (n : ℝ) ^ (2 / 15 : ℝ) := by
            rw [← Real.rpow_add hnpos]; norm_num
        _ ≤ (n : ℝ) ^ (6 / 5 : ℝ) * (L n : ℝ) ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_rpow (by positivity)
    rw [one_mul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (4 / 3 : ℝ) / (L n : ℝ) ^ (1 / 3 : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (6 / 5 : ℝ)), mul_comm |s n|]
    exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
  · intro ε hε
    have hD_eps := hD (ε / 2) (by positivity)
    have hlog_eps := isSubpoly_sqrt_natLog_add_one (ε / 2) (by positivity)
    have hL_O : (fun n : ℕ => (L n : ℝ) ^ (1 / 2 : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ) := by
      refine IsBigO.of_bound ((2 : ℝ) ^ (1 / 2 : ℝ)) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
      have hL_le : (L n : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 5 : ℝ) := by
        have hlt : (L n : ℝ) < (n : ℝ) ^ (2 / 5 : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hpow : (L n : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
        calc (L n : ℝ) ^ (1 / 2 : ℝ)
            ≤ (2 * (n : ℝ) ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hL_le (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) ^ (2 / 5 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_mul hnpos.le]; norm_num
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact hpow
    have hprod := (hL_O.mul hD_eps).mul hlog_eps
    refine hprod.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have heq : (n : ℝ) ^ (1 / 5 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2) =
        (n : ℝ) ^ (6 / 5 : ℝ) * (n : ℝ) ^ ε := by
      have h1 : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (n : ℝ) ^ (1 / 5 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (ε / 2)) * (n : ℝ) ^ (ε / 2)
          = ((n : ℝ) ^ (1 / 5 : ℝ) * (n : ℝ) ^ (1 : ℝ)) *
              ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by rw [← h1]; ring
        _ = (n : ℝ) ^ (1 / 5 + 1 : ℝ) * (n : ℝ) ^ (ε / 2 + ε / 2) := by
            rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
        _ = (n : ℝ) ^ (6 / 5 : ℝ) * (n : ℝ) ^ ε := by
            congr 1 <;> congr 1 <;> ring
    exact le_of_eq heq

end Papers.arxiv_2307_14663
