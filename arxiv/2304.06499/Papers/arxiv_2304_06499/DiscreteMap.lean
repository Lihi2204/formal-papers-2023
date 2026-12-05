module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Segal, Aharon Bar-Gill, Nahum
   Shimkin, "Altitude-Loss Optimal Glides in Engine Failure Emergencies -- Accounting for Ground
   Obstacles and Wind", arXiv:2304.06499 (v1), https://arxiv.org/abs/2304.06499v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06499.ObstacleGeometry
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.MetricSpace.Basic

/-!
# Discrete Terrain Maps, Safe Squares, and Propositions 1–2 (`arXiv:2304.06499v1`)

This module formalizes Section III.C and Propositions 1–2 of Segal, Bar-Gill, and Shimkin
(`arXiv:2304.06499v1`), proved under standard Lean axioms:

* **Discrete digital terrain map (`DiscreteDTM`)**: `M × N` uniform grid with spacing
  `(ΔX, ΔY)`, grid-point finset of cardinality `M * N`, and sampled local obstacle matrix
  `LO[m, n]` (Eq. `eq:DiscriteLocalObstacle`).
* **Approach 1 (Triangulation linear interpolation)**: barycentric linear interpolation over
  a grid triangle, proof that at most two triangle edges undergo strict sign changes, unique
  zero crossing on each sign-changing edge, and convexity of the zero level set inside the unit
  triangle.
* **Approach 2 (Safe squares)**: safe and unsafe grid cells, closed union of unsafe squares,
  open obstacle interior, closed safe-squares free space, interior/closure/frontier identities.
* **Proposition 1 (`prp:PolygonalFTP`)**: every standard FTP of a set with polygonal boundary
  lies in its vertex set; applied to safe squares, every standard FTP lies on the `M × N` grid,
  giving at most `M * N` standard FTPs.
* **Proposition 2 (`prp:finiteGraph`)**: positive uniform lower bound on single-step altitude
  loss over any finite horizontal node set when `‖W‖ < V_{max}`, upper bound on step-chain
  length under an altitude budget `D_max`, and finiteness of the bounded-altitude reachable
  node set (including the discrete grid extended by `P_A` and `P_B`).
-/

public section

namespace Papers.arxiv_2304_06499

open Real
open scoped RealInnerProductSpace

/-! ### 1. Discrete Digital Terrain Map (`DiscreteDTM`, Eq. `eq:DiscriteLocalObstacle`) -/

/-- An `M × N` discrete digital terrain map (DTM) sampled on a uniform rectangular grid with
origin `origin`, positive grid spacings `ΔX`, `ΔY`, and elevation samples `dtm`
(Section III.C). -/
structure DiscreteDTM where
  /-- Number of grid points along the first (North / `X`) axis. -/
  M : ℕ
  /-- Number of grid points along the second (East / `Y`) axis. -/
  N : ℕ
  /-- Positivity of the grid size `M`. -/
  hM : 0 < M
  /-- Positivity of the grid size `N`. -/
  hN : 0 < N
  /-- Horizontal coordinates `(X_{I0}, Y_{I0})` of the `(0, 0)` grid sample. -/
  origin : EuclideanSpace ℝ (Fin 2)
  /-- Positive grid spacing along the first coordinate axis. -/
  ΔX : ℝ
  /-- Positive grid spacing along the second coordinate axis. -/
  ΔY : ℝ
  /-- Positivity of `ΔX`. -/
  hΔX : 0 < ΔX
  /-- Positivity of `ΔY`. -/
  hΔY : 0 < ΔY
  /-- Discrete terrain elevation samples `DTM[m, n]`. -/
  dtm : Fin M → Fin N → ℝ

/-- Horizontal grid point `(X_{I0} + m ΔX, Y_{I0} + n ΔY)` of a discrete DTM
(Section III.C, Eq. `eq:DiscriteLocalObstacle`). -/
noncomputable def DiscreteDTM.gridPoint (G : DiscreteDTM) (m : Fin G.M) (n : Fin G.N) :
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![G.origin 0 + (m : ℝ) * G.ΔX, G.origin 1 + (n : ℝ) * G.ΔY]

/-- Definitional unfolding of `DiscreteDTM.gridPoint`. -/
theorem DiscreteDTM.gridPoint_def (G : DiscreteDTM) (m : Fin G.M) (n : Fin G.N) :
    G.gridPoint m n = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![G.origin 0 + (m : ℝ) * G.ΔX, G.origin 1 + (n : ℝ) * G.ΔY] := by rfl

/-- First coordinate of a DTM grid point. -/
@[simp]
theorem DiscreteDTM.gridPoint_zero (G : DiscreteDTM) (m : Fin G.M) (n : Fin G.N) :
    G.gridPoint m n 0 = G.origin 0 + (m : ℝ) * G.ΔX := by
  rw [DiscreteDTM.gridPoint_def]; rfl

/-- Second coordinate of a DTM grid point. -/
@[simp]
theorem DiscreteDTM.gridPoint_one (G : DiscreteDTM) (m : Fin G.M) (n : Fin G.N) :
    G.gridPoint m n 1 = G.origin 1 + (n : ℝ) * G.ΔY := by
  rw [DiscreteDTM.gridPoint_def]; rfl

/-- Distinct grid index pairs map to distinct horizontal points. -/
theorem DiscreteDTM.gridPoint_injective (G : DiscreteDTM) :
    Function.Injective (fun p : Fin G.M × Fin G.N => G.gridPoint p.1 p.2) := by
  intro p q hEq
  have h0 : G.gridPoint p.1 p.2 0 = G.gridPoint q.1 q.2 0 := congrArg (fun v => v 0) hEq
  have h1 : G.gridPoint p.1 p.2 1 = G.gridPoint q.1 q.2 1 := congrArg (fun v => v 1) hEq
  rw [G.gridPoint_zero, G.gridPoint_zero] at h0
  rw [G.gridPoint_one, G.gridPoint_one] at h1
  have hm : (p.1 : ℝ) = (q.1 : ℝ) :=
    mul_right_cancel₀ (ne_of_gt G.hΔX) (add_left_cancel h0)
  have hn : (p.2 : ℝ) = (q.2 : ℝ) :=
    mul_right_cancel₀ (ne_of_gt G.hΔY) (add_left_cancel h1)
  exact Prod.ext (Fin.ext (Nat.cast_injective hm)) (Fin.ext (Nat.cast_injective hn))

/-- Finite set of all `M * N` horizontal grid points of a discrete DTM. -/
noncomputable def DiscreteDTM.gridPointsFinset (G : DiscreteDTM) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.map ⟨fun p : Fin G.M × Fin G.N => G.gridPoint p.1 p.2, G.gridPoint_injective⟩

/-- Definitional unfolding of `DiscreteDTM.gridPointsFinset`. -/
theorem DiscreteDTM.gridPointsFinset_def (G : DiscreteDTM) :
    G.gridPointsFinset = Finset.univ.map
      ⟨fun p : Fin G.M × Fin G.N => G.gridPoint p.1 p.2, G.gridPoint_injective⟩ := by rfl

/-- The grid-point finset has cardinality `G.M * G.N`. -/
theorem DiscreteDTM.card_gridPointsFinset (G : DiscreteDTM) :
    G.gridPointsFinset.card = G.M * G.N := by
  rw [DiscreteDTM.gridPointsFinset_def, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Membership characterization of `DiscreteDTM.gridPointsFinset`. -/
@[simp]
theorem DiscreteDTM.mem_gridPointsFinset_iff (G : DiscreteDTM) (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ G.gridPointsFinset ↔ ∃ (m : Fin G.M) (n : Fin G.N), G.gridPoint m n = P := by
  rw [DiscreteDTM.gridPointsFinset_def, Finset.mem_map]
  constructor
  · rintro ⟨⟨m, n⟩, _, hEq⟩; exact ⟨m, n, hEq⟩
  · rintro ⟨m, n, hEq⟩; exact ⟨(m, n), Finset.mem_univ _, hEq⟩

/-- Discrete local obstacle matrix `LO[m, n]` obtained by sampling `LO` on the DTM grid
(Section III.C, Eq. `eq:DiscriteLocalObstacle`). -/
noncomputable def DiscreteDTM.discreteLO (G : DiscreteDTM) (p : AircraftParams)
    (W P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (m : Fin G.M) (n : Fin G.N) : ℝ :=
  -Z_A - p.aloManifold W (G.gridPoint m n - P_A) - G.dtm m n

/-- Definitional unfolding of `DiscreteDTM.discreteLO`. -/
theorem DiscreteDTM.discreteLO_def (G : DiscreteDTM) (p : AircraftParams)
    (W P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (m : Fin G.M) (n : Fin G.N) :
    G.discreteLO p W P_A Z_A m n =
      -Z_A - p.aloManifold W (G.gridPoint m n - P_A) - G.dtm m n := by rfl

/-- If a continuous terrain map `DTM` agrees with `G.dtm` at `(m, n)`, then `G.discreteLO`
equals the continuous local obstacle function evaluated at `G.gridPoint m n`. -/
theorem DiscreteDTM.discreteLO_eq_localObstacleFn (G : DiscreteDTM) (p : AircraftParams)
    (W P_A : EuclideanSpace ℝ (Fin 2)) (Z_A : ℝ) (DTM : EuclideanSpace ℝ (Fin 2) → ℝ)
    (m : Fin G.M) (n : Fin G.N) (hDTM : DTM (G.gridPoint m n) = G.dtm m n) :
    G.discreteLO p W P_A Z_A m n = p.localObstacleFn W DTM P_A Z_A (G.gridPoint m n) := by
  rw [G.discreteLO_def, p.localObstacleFn_def, hDTM]

/-! ### 2. Approach 1: Linear Approximation over a Triangulation (Section III.C) -/

/-- Barycentric linear interpolation `(1 - u - v) L₀ + u L₁ + v L₂` over a grid triangle
(Section III.C, Approach 1). -/
def triBaryInterp (L₀ L₁ L₂ u v : ℝ) : ℝ :=
  (1 - u - v) * L₀ + u * L₁ + v * L₂

/-- Definitional unfolding of `triBaryInterp`. -/
theorem triBaryInterp_def (L₀ L₁ L₂ u v : ℝ) :
    triBaryInterp L₀ L₁ L₂ u v = (1 - u - v) * L₀ + u * L₁ + v * L₂ := by rfl

/-- Evaluation of `triBaryInterp` at vertex `(0, 0)`. -/
@[simp]
theorem triBaryInterp_zero_zero (L₀ L₁ L₂ : ℝ) : triBaryInterp L₀ L₁ L₂ 0 0 = L₀ := by
  rw [triBaryInterp_def]; ring

/-- Evaluation of `triBaryInterp` at vertex `(1, 0)`. -/
@[simp]
theorem triBaryInterp_one_zero (L₀ L₁ L₂ : ℝ) : triBaryInterp L₀ L₁ L₂ 1 0 = L₁ := by
  rw [triBaryInterp_def]; ring

/-- Evaluation of `triBaryInterp` at vertex `(0, 1)`. -/
@[simp]
theorem triBaryInterp_zero_one (L₀ L₁ L₂ : ℝ) : triBaryInterp L₀ L₁ L₂ 0 1 = L₂ := by
  rw [triBaryInterp_def]; ring

/-- Strict sign-change predicate across a triangle edge with endpoint values `a` and `b`. -/
def triEdgeCrosses (a b : ℝ) : Prop :=
  (a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a)

/-- Definitional unfolding of `triEdgeCrosses`. -/
theorem triEdgeCrosses_def (a b : ℝ) :
    triEdgeCrosses a b = ((a < 0 ∧ 0 < b) ∨ (b < 0 ∧ 0 < a)) := by rfl

/-- Symmetry of the strict sign-change predicate `triEdgeCrosses`. -/
theorem triEdgeCrosses_symm (a b : ℝ) : triEdgeCrosses a b ↔ triEdgeCrosses b a := by
  rw [triEdgeCrosses_def, triEdgeCrosses_def, or_comm]

/-- A triangle has at most two strict sign-change boundary crossings across its three edges
(Section III.C, Approach 1). -/
theorem triEdgeCrosses_at_most_two (L₀ L₁ L₂ : ℝ) :
    ¬ (triEdgeCrosses L₀ L₁ ∧ triEdgeCrosses L₁ L₂ ∧ triEdgeCrosses L₂ L₀) := by
  rw [triEdgeCrosses_def, triEdgeCrosses_def, triEdgeCrosses_def]
  rintro ⟨h01, h12, h20⟩
  rcases h01 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h12 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases h20 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma existsUnique_linear_zero {a b : ℝ} (h : triEdgeCrosses a b) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 - t) * a + t * b = 0 := by
  rw [triEdgeCrosses_def] at h
  have hne : a - b ≠ 0 := by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  refine ⟨a / (a - b), ⟨?_, ?_⟩, ?_⟩
  · rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · refine ⟨div_pos_of_neg_of_neg ha (by linarith), ?_⟩
      rw [div_lt_one_of_neg (by linarith)]; linarith
    · refine ⟨div_pos ha (by linarith), ?_⟩
      rw [div_lt_one (by linarith)]; linarith
  · field_simp [hne]; ring
  · rintro t ⟨_, ht⟩
    have hprod : t * (a - b) = a := by linarith
    exact eq_div_of_mul_eq hne hprod

/-- If edge `(0, 1)` undergoes a strict sign change, there is a unique parameter `t ∈ (0, 1)`
where `triBaryInterp L₀ L₁ L₂ t 0 = 0`. -/
theorem triBaryInterp_zero_on_edge (L₀ L₁ L₂ : ℝ) (h : triEdgeCrosses L₀ L₁) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ triBaryInterp L₀ L₁ L₂ t 0 = 0 := by
  convert existsUnique_linear_zero h using 2 with t
  rw [triBaryInterp_def]
  constructor <;> rintro ⟨ht, h0⟩ <;> exact ⟨ht, by linarith⟩

/-- If edge `(0, 2)` undergoes a strict sign change, there is a unique parameter `t ∈ (0, 1)`
where `triBaryInterp L₀ L₁ L₂ 0 t = 0`. -/
theorem triBaryInterp_zero_on_edge_02 (L₀ L₁ L₂ : ℝ) (h : triEdgeCrosses L₀ L₂) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ triBaryInterp L₀ L₁ L₂ 0 t = 0 := by
  convert existsUnique_linear_zero h using 2 with t
  rw [triBaryInterp_def]
  constructor <;> rintro ⟨ht, h0⟩ <;> exact ⟨ht, by linarith⟩

/-- If edge `(1, 2)` undergoes a strict sign change, there is a unique parameter `t ∈ (0, 1)`
where `triBaryInterp L₀ L₁ L₂ (1 - t) t = 0`. -/
theorem triBaryInterp_zero_on_edge_12 (L₀ L₁ L₂ : ℝ) (h : triEdgeCrosses L₁ L₂) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ triBaryInterp L₀ L₁ L₂ (1 - t) t = 0 := by
  convert existsUnique_linear_zero h using 2 with t
  rw [triBaryInterp_def]
  constructor <;> rintro ⟨ht, h0⟩ <;> exact ⟨ht, by linarith⟩

/-- Reference unit triangle `{(u, v) | 0 ≤ u, 0 ≤ v, u + v ≤ 1}` in barycentric coordinates. -/
def unitTriangle : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

/-- Definitional unfolding of `unitTriangle`. -/
theorem unitTriangle_def :
    unitTriangle = {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1} := by rfl

/-- Zero level set of `triBaryInterp L₀ L₁ L₂` inside `unitTriangle`. -/
def triZeroLevelSet (L₀ L₁ L₂ : ℝ) : Set (ℝ × ℝ) :=
  {q ∈ unitTriangle | triBaryInterp L₀ L₁ L₂ q.1 q.2 = 0}

/-- Definitional unfolding of `triZeroLevelSet`. -/
theorem triZeroLevelSet_def (L₀ L₁ L₂ : ℝ) :
    triZeroLevelSet L₀ L₁ L₂ = {q ∈ unitTriangle | triBaryInterp L₀ L₁ L₂ q.1 q.2 = 0} := by rfl

/-- The reference unit triangle is convex. -/
theorem convex_unitTriangle : Convex ℝ unitTriangle := by
  intro x hx y hy a b ha hb hab
  rw [unitTriangle_def] at hx hy ⊢
  rcases hx with ⟨hx1, hx2, hx3⟩
  rcases hy with ⟨hy1, hy2, hy3⟩
  refine ⟨?_, ?_, ?_⟩ <;>
    dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
    nlinarith

/-- The zero level set of `triBaryInterp` inside the unit triangle is convex (a line segment
connecting the boundary crossings). -/
theorem convex_triZeroLevelSet (L₀ L₁ L₂ : ℝ) : Convex ℝ (triZeroLevelSet L₀ L₁ L₂) := by
  intro x hx y hy a b ha hb hab
  rw [triZeroLevelSet_def] at hx hy ⊢
  refine ⟨convex_unitTriangle hx.1 hy.1 ha hb hab, ?_⟩
  have hx0 : (1 - x.1 - x.2) * L₀ + x.1 * L₁ + x.2 * L₂ = 0 := hx.2
  have hy0 : (1 - y.1 - y.2) * L₀ + y.1 * L₁ + y.2 * L₂ = 0 := hy.2
  rw [triBaryInterp_def]
  dsimp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  linear_combination a * hx0 + b * hy0 - L₀ * hab

/-! ### 3. Approach 2: Safe Squares (Section III.C) -/

/-- Index of an elementary grid cell `[m, m+1] × [n, n+1]` in a discrete DTM. -/
abbrev DiscreteDTM.Cell (G : DiscreteDTM) :=
  {c : Fin G.M × Fin G.N // c.1.1 + 1 < G.M ∧ c.2.1 + 1 < G.N}

/-- Closed rectangular grid square `[x_m, x_{m+1}] × [y_n, y_{n+1}]` associated with cell `c`
(Section III.C, Approach 2). -/
def DiscreteDTM.cellSquare (G : DiscreteDTM) (c : G.Cell) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | G.origin 0 + (c.1.1 : ℝ) * G.ΔX ≤ P 0 ∧
       P 0 ≤ G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX ∧
       G.origin 1 + (c.1.2 : ℝ) * G.ΔY ≤ P 1 ∧
       P 1 ≤ G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY}

/-- Definitional unfolding of `DiscreteDTM.cellSquare`. -/
theorem DiscreteDTM.cellSquare_def (G : DiscreteDTM) (c : G.Cell) :
    G.cellSquare c =
      {P | G.origin 0 + (c.1.1 : ℝ) * G.ΔX ≤ P 0 ∧
           P 0 ≤ G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX ∧
           G.origin 1 + (c.1.2 : ℝ) * G.ΔY ≤ P 1 ∧
           P 1 ≤ G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY} := by rfl

/-- Membership characterization of `DiscreteDTM.cellSquare`. -/
@[simp]
theorem DiscreteDTM.mem_cellSquare_iff (G : DiscreteDTM) (c : G.Cell)
    (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ G.cellSquare c ↔
      G.origin 0 + (c.1.1 : ℝ) * G.ΔX ≤ P 0 ∧
      P 0 ≤ G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX ∧
      G.origin 1 + (c.1.2 : ℝ) * G.ΔY ≤ P 1 ∧
      P 1 ≤ G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY := by rfl

/-- A grid cell is safe with respect to `L` if all four corner values are nonnegative
(Section III.C, Approach 2). -/
def DiscreteDTM.IsSafeCell (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) (c : G.Cell) : Prop :=
  0 ≤ L c.1.1 c.1.2 ∧
  0 ≤ L ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2 ∧
  0 ≤ L c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩ ∧
  0 ≤ L ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩

/-- Definitional unfolding of `DiscreteDTM.IsSafeCell`. -/
theorem DiscreteDTM.isSafeCell_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) (c : G.Cell) :
    G.IsSafeCell L c =
      (0 ≤ L c.1.1 c.1.2 ∧
       0 ≤ L ⟨c.1.1.1 + 1, c.2.1⟩ c.1.2 ∧
       0 ≤ L c.1.1 ⟨c.1.2.1 + 1, c.2.2⟩ ∧
       0 ≤ L ⟨c.1.1.1 + 1, c.2.1⟩ ⟨c.1.2.1 + 1, c.2.2⟩) := by rfl

/-- Closed union of all unsafe grid squares (Section III.C, Approach 2). -/
def DiscreteDTM.unsafeUnion (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ (c : G.Cell) (_ : ¬ G.IsSafeCell L c), G.cellSquare c

/-- Definitional unfolding of `DiscreteDTM.unsafeUnion`. -/
theorem DiscreteDTM.unsafeUnion_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    G.unsafeUnion L = ⋃ (c : G.Cell) (_ : ¬ G.IsSafeCell L c), G.cellSquare c := by rfl

/-- Membership characterization of `DiscreteDTM.unsafeUnion`. -/
@[simp]
theorem DiscreteDTM.mem_unsafeUnion_iff (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    P ∈ G.unsafeUnion L ↔ ∃ c : G.Cell, ¬ G.IsSafeCell L c ∧ P ∈ G.cellSquare c := by
  rw [DiscreteDTM.unsafeUnion_def]
  simp only [Set.mem_iUnion, exists_prop]

/-- Open safe-squares obstacle set `OBST = interior (unsafeUnion L)` (Section III.C, Approach 2).
Taking the interior keeps the boundary inside `FREE`. -/
def DiscreteDTM.safeSquaresObst (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  interior (G.unsafeUnion L)

/-- Definitional unfolding of `DiscreteDTM.safeSquaresObst`. -/
theorem DiscreteDTM.safeSquaresObst_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    G.safeSquaresObst L = interior (G.unsafeUnion L) := by rfl

/-- Closed safe-squares free space `FREE = (safeSquaresObst L)ᶜ` (Section III.C, Approach 2). -/
def DiscreteDTM.safeSquaresFree (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  (G.safeSquaresObst L)ᶜ

/-- Definitional unfolding of `DiscreteDTM.safeSquaresFree`. -/
theorem DiscreteDTM.safeSquaresFree_def (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    G.safeSquaresFree L = (G.safeSquaresObst L)ᶜ := by rfl

private noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma dist_mkPt_add_x (P : EuclideanSpace ℝ (Fin 2)) (dx : ℝ) :
    dist (mkPt (P 0 + dx) (P 1)) P = |dx| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, mkPt_zero, mkPt_one, Real.sqrt_sq_eq_abs]

private lemma dist_mkPt_add_y (P : EuclideanSpace ℝ (Fin 2)) (dy : ℝ) :
    dist (mkPt (P 0) (P 1 + dy)) P = |dy| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, mkPt_zero, mkPt_one, Real.sqrt_sq_eq_abs]

private lemma abs_coord_sub_le_dist (P Q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |Q i - P i| ≤ dist Q P := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (Q - P) i

/-- Every grid cell square is closed. -/
theorem DiscreteDTM.isClosed_cellSquare (G : DiscreteDTM) (c : G.Cell) :
    IsClosed (G.cellSquare c) := by
  have hc0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => P 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => P 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  have h1 : IsClosed {P : EuclideanSpace ℝ (Fin 2) | G.origin 0 + (c.1.1 : ℝ) * G.ΔX ≤ P 0} :=
    isClosed_le continuous_const hc0
  have h2 : IsClosed {P : EuclideanSpace ℝ (Fin 2) |
      P 0 ≤ G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX} := isClosed_le hc0 continuous_const
  have h3 : IsClosed {P : EuclideanSpace ℝ (Fin 2) | G.origin 1 + (c.1.2 : ℝ) * G.ΔY ≤ P 1} :=
    isClosed_le continuous_const hc1
  have h4 : IsClosed {P : EuclideanSpace ℝ (Fin 2) |
      P 1 ≤ G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY} := isClosed_le hc1 continuous_const
  have hEq : G.cellSquare c =
      ({P : EuclideanSpace ℝ (Fin 2) | G.origin 0 + (c.1.1 : ℝ) * G.ΔX ≤ P 0} ∩
       {P : EuclideanSpace ℝ (Fin 2) | P 0 ≤ G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX}) ∩
      ({P : EuclideanSpace ℝ (Fin 2) | G.origin 1 + (c.1.2 : ℝ) * G.ΔY ≤ P 1} ∩
       {P : EuclideanSpace ℝ (Fin 2) | P 1 ≤ G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY}) := by
    ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, G.mem_cellSquare_iff, and_assoc]
  rw [hEq]
  exact (h1.inter h2).inter (h3.inter h4)

/-- Explicit characterization of the interior of a grid cell square as the open rectangle. -/
theorem DiscreteDTM.interior_cellSquare (G : DiscreteDTM) (c : G.Cell) :
    interior (G.cellSquare c) =
      {P | G.origin 0 + (c.1.1 : ℝ) * G.ΔX < P 0 ∧
           P 0 < G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX ∧
           G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1 ∧
           P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY} := by
  apply Set.Subset.antisymm
  · intro P hP
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP)
    have hx_lo := hball (show mkPt (P 0 - r / 2) (P 1) ∈ Metric.ball P r by
      rw [Metric.mem_ball, show P 0 - r / 2 = P 0 + (-(r / 2)) by ring, dist_mkPt_add_x,
        abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have hx_hi := hball (show mkPt (P 0 + r / 2) (P 1) ∈ Metric.ball P r by
      rw [Metric.mem_ball, dist_mkPt_add_x, abs_of_pos (half_pos hr)]; linarith)
    have hy_lo := hball (show mkPt (P 0) (P 1 - r / 2) ∈ Metric.ball P r by
      rw [Metric.mem_ball, show P 1 - r / 2 = P 1 + (-(r / 2)) by ring, dist_mkPt_add_y,
        abs_neg, abs_of_pos (half_pos hr)]; linarith)
    have hy_hi := hball (show mkPt (P 0) (P 1 + r / 2) ∈ Metric.ball P r by
      rw [Metric.mem_ball, dist_mkPt_add_y, abs_of_pos (half_pos hr)]; linarith)
    rw [G.mem_cellSquare_iff, mkPt_zero] at hx_lo hx_hi
    rw [G.mem_cellSquare_iff, mkPt_one] at hy_lo hy_hi
    exact ⟨by linarith [hx_lo.1], by linarith [hx_hi.2.1],
      by linarith [hy_lo.2.2.1], by linarith [hy_hi.2.2.2]⟩
  · refine interior_maximal (fun P hP =>
        ⟨le_of_lt hP.1, le_of_lt hP.2.1, le_of_lt hP.2.2.1, le_of_lt hP.2.2.2⟩) ?_
    have hc0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => P 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    have hc1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) => P 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    have h1 : IsOpen {P : EuclideanSpace ℝ (Fin 2) | G.origin 0 + (c.1.1 : ℝ) * G.ΔX < P 0} :=
      isOpen_lt continuous_const hc0
    have h2 : IsOpen {P : EuclideanSpace ℝ (Fin 2) |
        P 0 < G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX} := isOpen_lt hc0 continuous_const
    have h3 : IsOpen {P : EuclideanSpace ℝ (Fin 2) | G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1} :=
      isOpen_lt continuous_const hc1
    have h4 : IsOpen {P : EuclideanSpace ℝ (Fin 2) |
        P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY} := isOpen_lt hc1 continuous_const
    have hEq :
        {P : EuclideanSpace ℝ (Fin 2) |
          G.origin 0 + (c.1.1 : ℝ) * G.ΔX < P 0 ∧
          P 0 < G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX ∧
          G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1 ∧
          P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY} =
        ({P : EuclideanSpace ℝ (Fin 2) | G.origin 0 + (c.1.1 : ℝ) * G.ΔX < P 0} ∩
         {P : EuclideanSpace ℝ (Fin 2) | P 0 < G.origin 0 + ((c.1.1 : ℝ) + 1) * G.ΔX}) ∩
        ({P : EuclideanSpace ℝ (Fin 2) | G.origin 1 + (c.1.2 : ℝ) * G.ΔY < P 1} ∩
         {P : EuclideanSpace ℝ (Fin 2) | P 1 < G.origin 1 + ((c.1.2 : ℝ) + 1) * G.ΔY}) := by
      ext P; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact (h1.inter h2).inter (h3.inter h4)

private lemma closure_interior_cellSquare (G : DiscreteDTM) (c : G.Cell) :
    closure (interior (G.cellSquare c)) = G.cellSquare c := by
  apply Set.Subset.antisymm
  · exact (G.isClosed_cellSquare c).closure_subset_iff.mpr interior_subset
  · intro P hP
    rw [Metric.mem_closure_iff]
    intro ε hε
    set mid := mkPt (G.origin 0 + ((c.1.1 : ℝ) + 1 / 2) * G.ΔX)
      (G.origin 1 + ((c.1.2 : ℝ) + 1 / 2) * G.ΔY)
    set t := min (1 / 2 : ℝ) (ε / (2 * (‖mid - P‖ + 1)))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set Q := (1 - t) • P + t • mid
    have hQ_int : Q ∈ interior (G.cellSquare c) := by
      rw [G.interior_cellSquare]
      rw [G.mem_cellSquare_iff] at hP
      have hQ0 : Q 0 = (1 - t) * P 0 + t * (G.origin 0 + ((c.1.1 : ℝ) + 1 / 2) * G.ΔX) := by
        simp [Q, mid, mkPt_zero]
      have hQ1 : Q 1 = (1 - t) * P 1 + t * (G.origin 1 + ((c.1.2 : ℝ) + 1 / 2) * G.ΔY) := by
        simp [Q, mid, mkPt_one]
      have hΔX := G.hΔX; have hΔY := G.hΔY
      refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hQ0]; rw [hQ0]; rw [hQ1]; rw [hQ1]] <;> nlinarith
    have hdist : dist P Q < ε := by
      rw [dist_comm, dist_eq_norm]
      have hsub : Q - P = t • (mid - P) := by
        simp only [Q, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt ht_pos)]
      have ht_le : t ≤ ε / (2 * (‖mid - P‖ + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (‖mid - P‖ + 1) := by positivity
      calc t * ‖mid - P‖ ≤ (ε / (2 * (‖mid - P‖ + 1))) * ‖mid - P‖ :=
            mul_le_mul_of_nonneg_right ht_le (norm_nonneg _)
        _ < (ε / (2 * (‖mid - P‖ + 1))) * (2 * (‖mid - P‖ + 1)) :=
            mul_lt_mul_of_pos_left (by linarith [norm_nonneg (mid - P)]) (div_pos hε hden_pos)
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hden_pos)
    exact ⟨Q, hQ_int, hdist⟩

/-- The union of all unsafe grid squares is closed. -/
theorem DiscreteDTM.isClosed_unsafeUnion (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    IsClosed (G.unsafeUnion L) := by
  rw [DiscreteDTM.unsafeUnion_def]
  exact isClosed_iUnion_of_finite fun c =>
    isClosed_iUnion_of_finite fun _ => G.isClosed_cellSquare c

/-- The safe-squares obstacle set is open. -/
theorem DiscreteDTM.isOpen_safeSquaresObst (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    IsOpen (G.safeSquaresObst L) :=
  isOpen_interior

/-- The safe-squares free space is closed. -/
theorem DiscreteDTM.isClosed_safeSquaresFree (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ) :
    IsClosed (G.safeSquaresFree L) :=
  (G.isOpen_safeSquaresObst L).isClosed_compl

/-- The frontier of `safeSquaresObst` lies inside `safeSquaresFree`. -/
theorem DiscreteDTM.frontier_safeSquaresObst_subset_safeSquaresFree (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) :
    frontier (G.safeSquaresObst L) ⊆ G.safeSquaresFree L := by
  intro P hP
  rw [G.safeSquaresFree_def]
  have hnot := hP.2
  rwa [(G.isOpen_safeSquaresObst L).interior_eq] at hnot

/-- The interior of any unsafe cell square is contained in `safeSquaresObst`. -/
theorem DiscreteDTM.interior_cellSquare_subset_safeSquaresObst (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) {c : G.Cell} (hunsafe : ¬ G.IsSafeCell L c) :
    interior (G.cellSquare c) ⊆ G.safeSquaresObst L := by
  rw [G.safeSquaresObst_def]
  refine interior_mono fun P hP => ?_
  rw [G.mem_unsafeUnion_iff]
  exact ⟨c, hunsafe, hP⟩

private lemma disjoint_interior_cellSquare_of_ne (G : DiscreteDTM) {c c' : G.Cell}
    (hne : c ≠ c') : Disjoint (interior (G.cellSquare c)) (G.cellSquare c') := by
  rw [Set.disjoint_left]
  intro P hP hP'
  rw [G.interior_cellSquare] at hP
  rw [G.mem_cellSquare_iff] at hP'
  have hΔX := G.hΔX; have hΔY := G.hΔY
  by_cases hm : c.1.1 = c'.1.1
  · have hn : c.1.2 ≠ c'.1.2 := fun hn => hne (Subtype.ext (Prod.ext hm hn))
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hlt | hgt
    · have hle : ((c.1.2 : ℕ) : ℝ) + 1 ≤ (c'.1.2 : ℕ) := by exact_mod_cast hlt
      nlinarith [hP.2.2.2, hP'.2.2.1]
    · have hle : ((c'.1.2 : ℕ) : ℝ) + 1 ≤ (c.1.2 : ℕ) := by exact_mod_cast hgt
      nlinarith [hP.2.2.1, hP'.2.2.2]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm) with hlt | hgt
    · have hle : ((c.1.1 : ℕ) : ℝ) + 1 ≤ (c'.1.1 : ℕ) := by exact_mod_cast hlt
      nlinarith [hP.2.1, hP'.1]
    · have hle : ((c'.1.1 : ℕ) : ℝ) + 1 ≤ (c.1.1 : ℕ) := by exact_mod_cast hgt
      nlinarith [hP.1, hP'.2.1]

/-- The interior of any safe cell square is contained in the interior of `safeSquaresFree`. -/
theorem DiscreteDTM.interior_cellSquare_subset_interior_safeSquaresFree (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) {c : G.Cell} (hsafe : G.IsSafeCell L c) :
    interior (G.cellSquare c) ⊆ interior (G.safeSquaresFree L) := by
  refine interior_maximal (fun P hP => ?_) isOpen_interior
  rw [G.safeSquaresFree_def, G.safeSquaresObst_def]
  intro hmem
  have hu : P ∈ G.unsafeUnion L := interior_subset hmem
  rw [G.mem_unsafeUnion_iff] at hu
  obtain ⟨c', hc'_unsafe, hP'⟩ := hu
  have hne : c ≠ c' := fun hEq => hc'_unsafe (hEq ▸ hsafe)
  exact Set.disjoint_left.mp (disjoint_interior_cellSquare_of_ne G hne) hP hP'

/-- The closure of `safeSquaresObst` recovers `unsafeUnion`. -/
theorem DiscreteDTM.closure_safeSquaresObst_eq_unsafeUnion (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) :
    closure (G.safeSquaresObst L) = G.unsafeUnion L := by
  apply Set.Subset.antisymm
  · exact (G.isClosed_unsafeUnion L).closure_subset_iff.mpr interior_subset
  · intro P hP
    rw [G.mem_unsafeUnion_iff] at hP
    obtain ⟨c, hunsafe, hPc⟩ := hP
    rw [← closure_interior_cellSquare G c] at hPc
    exact closure_mono (G.interior_cellSquare_subset_safeSquaresObst L hunsafe) hPc

/-- The frontier of `safeSquaresFree` coincides with the frontier of `unsafeUnion`. -/
theorem DiscreteDTM.frontier_safeSquaresFree_eq_frontier_unsafeUnion (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) :
    frontier (G.safeSquaresFree L) = frontier (G.unsafeUnion L) := by
  rw [G.safeSquaresFree_def, frontier_compl, frontier, frontier,
    G.closure_safeSquaresObst_eq_unsafeUnion, (G.isClosed_unsafeUnion L).closure_eq,
    G.safeSquaresObst_def, interior_interior]

/-! ### 4. Proposition 1 (`prp:PolygonalFTP`) and Safe-Squares Application -/

/-- A set `FREE ⊆ ℝ²` has polygonal boundary with vertex set `V` if around every boundary point
`P ∈ frontier FREE \ V` there is a ball `B(P, r)` and a nonzero inward normal `ν` separating
`interior FREE`, `FREEᶜ`, and `frontier FREE` by the sign of `⟪ν, Q - P⟫`. -/
def HasPolygonalBoundary (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (V : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ P ∈ frontier FREE, P ∉ V →
    ∃ r > 0, ∃ ν : EuclideanSpace ℝ (Fin 2), ν ≠ 0 ∧
      ∀ Q ∈ Metric.ball P r,
        (0 < inner ℝ ν (Q - P) → Q ∈ interior FREE) ∧
        (inner ℝ ν (Q - P) < 0 → Q ∈ FREEᶜ) ∧
        (inner ℝ ν (Q - P) = 0 → Q ∈ frontier FREE)

/-- Definitional unfolding of `HasPolygonalBoundary`. -/
theorem hasPolygonalBoundary_def (FREE : Set (EuclideanSpace ℝ (Fin 2)))
    (V : Set (EuclideanSpace ℝ (Fin 2))) :
    HasPolygonalBoundary FREE V =
      (∀ P ∈ frontier FREE, P ∉ V →
        ∃ r > 0, ∃ ν : EuclideanSpace ℝ (Fin 2), ν ≠ 0 ∧
          ∀ Q ∈ Metric.ball P r,
            (0 < inner ℝ ν (Q - P) → Q ∈ interior FREE) ∧
            (inner ℝ ν (Q - P) < 0 → Q ∈ FREEᶜ) ∧
            (inner ℝ ν (Q - P) = 0 → Q ∈ frontier FREE)) := by rfl

/-- Proposition 1 (`prp:PolygonalFTP`): for a free space `FREE` with polygonal boundary vertices
`V`, every standard FTP `P_T` from `P_A` belongs to `V`. -/
theorem proposition1_polygonalFTP {FREE V : Set (EuclideanSpace ℝ (Fin 2))}
    {P_A P_T : EuclideanSpace ℝ (Fin 2)}
    (hpoly : HasPolygonalBoundary FREE V) (hFTP : IsStandardFTP FREE P_A P_T) :
    P_T ∈ V := by
  by_contra hnotV
  have hPT_ne : P_T ≠ P_A := hFTP.ne_source
  have hd_pos : 0 < ‖P_T - P_A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPT_ne)
  rw [isStandardFTP_def] at hFTP
  obtain ⟨hreach, hfr, ε, hε, hray⟩ := hFTP
  obtain ⟨r, hr, ν, _, hball⟩ := hpoly P_T hfr hnotV
  have hdiff : ∀ t : ℝ, convexCombFrom P_A P_T t - P_T = (t - 1) • (P_T - P_A) := fun t => by
    rw [convexCombFrom_eq_add_smul, sub_smul, one_smul]; abel
  have hdist : ∀ t : ℝ, dist (convexCombFrom P_A P_T t) P_T = |t - 1| * ‖P_T - P_A‖ := fun t => by
    rw [dist_eq_norm, hdiff t, norm_smul, Real.norm_eq_abs]
  have hinner : ∀ t : ℝ, inner ℝ ν (convexCombFrom P_A P_T t - P_T) =
      (t - 1) * inner ℝ ν (P_T - P_A) := fun t => by
    rw [hdiff t, inner_smul_right]
  rcases lt_trichotomy (inner ℝ ν (P_T - P_A)) 0 with hs_neg | hs_zero | hs_pos
  · -- Case `T_1`: ray crosses into `FREEᶜ` immediately beyond `P_T`
    set δ := min (ε / 2) (r / (2 * ‖P_T - P_A‖))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hr (by positivity))
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_ball : convexCombFrom P_A P_T (1 + δ) ∈ Metric.ball P_T r := by
      rw [Metric.mem_ball, hdist, add_sub_cancel_left, abs_of_pos hδ_pos]
      calc δ * ‖P_T - P_A‖ ≤ (r / (2 * ‖P_T - P_A‖)) * ‖P_T - P_A‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hd_pos)
        _ = r / 2 := by field_simp [ne_of_gt hd_pos]
        _ < r := half_lt_self hr
    have hneg : inner ℝ ν (convexCombFrom P_A P_T (1 + δ) - P_T) < 0 := by
      rw [hinner, add_sub_cancel_left]
      exact mul_neg_of_pos_of_neg hδ_pos hs_neg
    have hnot_free : convexCombFrom P_A P_T (1 + δ) ∉ FREE :=
      (hball _ hδ_ball).2.1 hneg
    have hfree : convexCombFrom P_A P_T (1 + δ) ∈ FREE := by
      have hreach_ext := (hray (1 + δ) ⟨by linarith, by linarith⟩).1
      rw [directlyReachable_def] at hreach_ext
      have h1 := hreach_ext 1 ⟨zero_le_one, le_rfl⟩
      rwa [convexCombFrom_one] at h1
    exact hnot_free hfree
  · -- Collinear case: ray stays on `frontier FREE` beyond `P_T`
    set δ := min (ε / 2) (r / (2 * ‖P_T - P_A‖))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos hr (by positivity))
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hδ_ball : convexCombFrom P_A P_T (1 + δ) ∈ Metric.ball P_T r := by
      rw [Metric.mem_ball, hdist, add_sub_cancel_left, abs_of_pos hδ_pos]
      calc δ * ‖P_T - P_A‖ ≤ (r / (2 * ‖P_T - P_A‖)) * ‖P_T - P_A‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hd_pos)
        _ = r / 2 := by field_simp [ne_of_gt hd_pos]
        _ < r := half_lt_self hr
    have hzero : inner ℝ ν (convexCombFrom P_A P_T (1 + δ) - P_T) = 0 := by
      rw [hinner, hs_zero, mul_zero]
    exact (hray (1 + δ) ⟨by linarith, by linarith⟩).2 ((hball _ hδ_ball).2.2 hzero)
  · -- Case `T_2`: segment `[P_A, P_T]` approaches `P_T` from `FREEᶜ`
    set δ := min (1 / 2 : ℝ) (r / (2 * ‖P_T - P_A‖))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_ball : convexCombFrom P_A P_T (1 - δ) ∈ Metric.ball P_T r := by
      rw [Metric.mem_ball, hdist, show 1 - δ - 1 = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      calc δ * ‖P_T - P_A‖ ≤ (r / (2 * ‖P_T - P_A‖)) * ‖P_T - P_A‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hd_pos)
        _ = r / 2 := by field_simp [ne_of_gt hd_pos]
        _ < r := half_lt_self hr
    have hneg : inner ℝ ν (convexCombFrom P_A P_T (1 - δ) - P_T) < 0 := by
      rw [hinner, show 1 - δ - 1 = -δ by ring]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hδ_pos) hs_pos
    have hnot_free : convexCombFrom P_A P_T (1 - δ) ∉ FREE :=
      (hball _ hδ_ball).2.1 hneg
    rw [directlyReachable_def] at hreach
    exact hnot_free (hreach (1 - δ) ⟨by linarith, by linarith⟩)

private lemma mem_frontier_of_halfBall_sep {S : Set (EuclideanSpace ℝ (Fin 2))}
    {P ν : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hν : ν ≠ 0)
    (hpos : ∀ Q ∈ Metric.ball P r, 0 < inner ℝ ν (Q - P) → Q ∈ interior S)
    (hneg : ∀ Q ∈ Metric.ball P r, inner ℝ ν (Q - P) < 0 → Q ∈ Sᶜ)
    {Q : EuclideanSpace ℝ (Fin 2)} (hQ : Q ∈ Metric.ball P r) (h0 : inner ℝ ν (Q - P) = 0) :
    Q ∈ frontier S := by
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_ball.mem_nhds hQ |> Metric.mem_nhds_iff.mp
  constructor
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set t := min (ρ / 2) (ε / 2) / ‖ν‖
    have ht_pos : 0 < t := div_pos (lt_min (half_pos hρ) (half_pos hε)) hν_pos
    have htν : t * ‖ν‖ = min (ρ / 2) (ε / 2) := div_mul_cancel₀ _ (ne_of_gt hν_pos)
    set Q' := Q + t • ν
    have hd : dist Q' Q = min (ρ / 2) (ε / 2) := by
      rw [dist_eq_norm, show Q' - Q = t • ν by simp [Q'], norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos), htν]
    have hQ'_ball : Q' ∈ Metric.ball P r := hρ_sub (by
      rw [Metric.mem_ball, hd]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))
    have hQ'_pos : 0 < inner ℝ ν (Q' - P) := by
      rw [show Q' - P = (Q - P) + t • ν by dsimp [Q']; abel, inner_add_right, h0, zero_add,
        inner_smul_right, real_inner_self_eq_norm_sq]
      positivity
    exact ⟨Q', interior_subset (hpos Q' hQ'_ball hQ'_pos), by
      rw [dist_comm, hd]; exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)⟩
  · intro hQ_int
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hQ_int)
    set t := min (ρ / 2) (ε / 2) / ‖ν‖
    have ht_pos : 0 < t := div_pos (lt_min (half_pos hρ) (half_pos hε)) hν_pos
    have htν : t * ‖ν‖ = min (ρ / 2) (ε / 2) := div_mul_cancel₀ _ (ne_of_gt hν_pos)
    set Q' := Q - t • ν
    have hd : dist Q' Q = min (ρ / 2) (ε / 2) := by
      rw [dist_eq_norm, show Q' - Q = -(t • ν) by simp [Q'], norm_neg, norm_smul,
        Real.norm_of_nonneg (le_of_lt ht_pos), htν]
    have hQ'_ball : Q' ∈ Metric.ball P r := hρ_sub (by
      rw [Metric.mem_ball, hd]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))
    have hQ'_neg : inner ℝ ν (Q' - P) < 0 := by
      rw [show Q' - P = (Q - P) - t • ν by dsimp [Q']; abel, inner_sub_right, h0, zero_sub,
        inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [mul_pos ht_pos (sq_pos_of_pos hν_pos)]
    have hQ'_mem : Q' ∈ S := hε_sub (by
      rw [Metric.mem_ball, hd]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
    exact hneg Q' hQ'_ball hQ'_neg hQ'_mem

private lemma inner_e0 (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (mkPt 1 0) v = v 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mkPt_zero, mkPt_one]

private lemma inner_e1 (v : EuclideanSpace ℝ (Fin 2)) : inner ℝ (mkPt 0 1) v = v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mkPt_zero, mkPt_one]

private lemma mkPt_one_zero_ne : mkPt 1 0 ≠ 0 := fun h => by
  have h0 : mkPt 1 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v => v 0) h
  simp [mkPt_zero] at h0

private lemma mkPt_zero_one_ne : mkPt 0 1 ≠ 0 := fun h => by
  have h1 : mkPt 0 1 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1 := congrArg (fun v => v 1) h
  simp [mkPt_one] at h1

private lemma half_space_free_of_disjoint_unsafe {G : DiscreteDTM} {L : Fin G.M → Fin G.N → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hdisj : ∀ Q ∈ U, Q ∉ G.unsafeUnion L) :
    U ⊆ interior (G.safeSquaresFree L) := by
  refine interior_maximal (fun Q hQ => ?_) hU
  rw [G.safeSquaresFree_def, G.safeSquaresObst_def]
  exact fun hmem => hdisj Q hQ (interior_subset hmem)

private lemma polygonalBoundary_vertical_edge (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ)
    {P : EuclideanSpace ℝ (Fin 2)} {c₀ : G.Cell} (hc₀_unsafe : ¬ G.IsSafeCell L c₀)
    (hP_not_int : P ∉ interior (G.unsafeUnion L))
    {m : Fin G.M} (hm_eq : P 0 = G.origin 0 + (m : ℝ) * G.ΔX)
    (hm_side : m.1 = c₀.1.1.1 ∨ m.1 = c₀.1.1.1 + 1)
    (hy_lo : G.origin 1 + (c₀.1.2 : ℝ) * G.ΔY < P 1)
    (hy_hi : P 1 < G.origin 1 + ((c₀.1.2 : ℝ) + 1) * G.ΔY) :
    ∃ r > 0, ∃ ν : EuclideanSpace ℝ (Fin 2), ν ≠ 0 ∧
      ∀ Q ∈ Metric.ball P r,
        (0 < inner ℝ ν (Q - P) → Q ∈ interior (G.safeSquaresFree L)) ∧
        (inner ℝ ν (Q - P) < 0 → Q ∈ (G.safeSquaresFree L)ᶜ) ∧
        (inner ℝ ν (Q - P) = 0 → Q ∈ frontier (G.safeSquaresFree L)) := by
  have hΔX := G.hΔX
  set n₀ : Fin G.N := c₀.1.2
  have hn₀_lt : n₀.1 + 1 < G.N := c₀.2.2
  set r := min (min (P 1 - (G.origin 1 + (n₀ : ℝ) * G.ΔY))
    ((G.origin 1 + ((n₀ : ℝ) + 1) * G.ΔY) - P 1)) G.ΔX
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr hy_lo) (sub_pos.mpr hy_hi)) hΔX
  have hball_coords : ∀ Q ∈ Metric.ball P r,
      G.origin 1 + (n₀ : ℝ) * G.ΔY < Q 1 ∧ Q 1 < G.origin 1 + ((n₀ : ℝ) + 1) * G.ΔY ∧
      G.origin 0 + (m : ℝ) * G.ΔX - G.ΔX < Q 0 ∧ Q 0 < G.origin 0 + (m : ℝ) * G.ΔX + G.ΔX := by
    intro Q hQ
    rw [Metric.mem_ball] at hQ
    have h0 := lt_of_le_of_lt (abs_coord_sub_le_dist P Q 0) hQ
    have h1 := lt_of_le_of_lt (abs_coord_sub_le_dist P Q 1) hQ
    rw [abs_lt] at h0 h1
    have hr1 : r ≤ P 1 - (G.origin 1 + (n₀ : ℝ) * G.ΔY) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hr2 : r ≤ G.origin 1 + ((n₀ : ℝ) + 1) * G.ΔY - P 1 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hr3 : r ≤ G.ΔX := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let hcell_L_mk : 0 < m.1 → G.Cell := fun hm_pos =>
    ⟨(⟨m.1 - 1, by have := m.isLt; omega⟩, n₀), ⟨by dsimp; have := m.isLt; omega, hn₀_lt⟩⟩
  by_cases hL : ∃ hm_pos : 0 < m.1, ¬ G.IsSafeCell L (hcell_L_mk hm_pos)
  · obtain ⟨hm_pos, hcL_unsafe⟩ := hL
    set cL := hcell_L_mk hm_pos
    have hm1 : ((cL.1.1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      change ((m.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1
      rw [Nat.cast_sub hm_pos, Nat.cast_one]
    have hL_sub : ∀ Q ∈ Metric.ball P r, Q 0 < P 0 → Q ∈ G.safeSquaresObst L := by
      intro Q hQ hlt
      obtain ⟨hy1, hy2, hx1, _⟩ := hball_coords Q hQ
      have hQ_int : Q ∈ interior (G.cellSquare cL) := by
        rw [G.interior_cellSquare, hm1]
        exact ⟨by nlinarith, by nlinarith, hy1, hy2⟩
      exact G.interior_cellSquare_subset_safeSquaresObst L hcL_unsafe hQ_int
    have hR_free : ∀ Q ∈ Metric.ball P r, P 0 < Q 0 → Q ∈ interior (G.safeSquaresFree L) := by
      by_cases hmR : m.1 + 1 < G.M
      · set cR : G.Cell := ⟨(m, n₀), ⟨hmR, hn₀_lt⟩⟩
        have hcR_safe : G.IsSafeCell L cR := by
          by_contra hcR_unsafe
          apply hP_not_int
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
          refine ⟨r, hr, fun Q hQ => ?_⟩
          obtain ⟨hy1, hy2, hx1, hx2⟩ := hball_coords Q hQ
          rw [G.mem_unsafeUnion_iff]
          by_cases hle : Q 0 ≤ P 0
          · refine ⟨cL, hcL_unsafe, ?_⟩
            rw [G.mem_cellSquare_iff, hm1]
            exact ⟨by nlinarith, by nlinarith, le_of_lt hy1, le_of_lt hy2⟩
          · refine ⟨cR, hcR_unsafe, ?_⟩
            rw [G.mem_cellSquare_iff]
            exact ⟨by dsimp [cR]; linarith, by dsimp [cR]; nlinarith, le_of_lt hy1, le_of_lt hy2⟩
        intro Q hQ hgt
        obtain ⟨hy1, hy2, _, hx2⟩ := hball_coords Q hQ
        have hQ_int : Q ∈ interior (G.cellSquare cR) := by
          rw [G.interior_cellSquare]
          exact ⟨by dsimp [cR]; linarith, by dsimp [cR]; nlinarith, hy1, hy2⟩
        exact G.interior_cellSquare_subset_interior_safeSquaresFree L hcR_safe hQ_int
      · have hU_open : IsOpen (Metric.ball P r ∩ {Q : EuclideanSpace ℝ (Fin 2) | P 0 < Q 0}) :=
          Metric.isOpen_ball.inter
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))
        have hU_sub := half_space_free_of_disjoint_unsafe (G := G) (L := L) hU_open
          (fun Q hQ hu => by
            rw [G.mem_unsafeUnion_iff] at hu
            obtain ⟨c, _, hQc⟩ := hu
            rw [G.mem_cellSquare_iff] at hQc
            have hle : ((c.1.1 : ℕ) : ℝ) + 1 ≤ (m : ℕ) := by
              have hnat : c.1.1.1 + 1 ≤ m.1 := by have := c.2.1; omega
              exact_mod_cast hnat
            have hgt : P 0 < Q 0 := hQ.2
            nlinarith [hQc.2.1])
        exact fun Q hQ hgt => hU_sub ⟨hQ, hgt⟩
    refine ⟨r, hr, mkPt 1 0, mkPt_one_zero_ne, fun Q hQ => ?_⟩
    have hpos_imp : ∀ Q' ∈ Metric.ball P r, 0 < inner ℝ (mkPt 1 0) (Q' - P) →
        Q' ∈ interior (G.safeSquaresFree L) := fun Q' hQ' h =>
      hR_free Q' hQ' (by rw [inner_e0, PiLp.sub_apply] at h; linarith)
    have hneg_imp : ∀ Q' ∈ Metric.ball P r, inner ℝ (mkPt 1 0) (Q' - P) < 0 →
        Q' ∈ (G.safeSquaresFree L)ᶜ := fun Q' hQ' h => by
      rw [G.safeSquaresFree_def, compl_compl]
      exact hL_sub Q' hQ' (by rw [inner_e0, PiLp.sub_apply] at h; linarith)
    exact ⟨hpos_imp Q hQ, hneg_imp Q hQ,
      mem_frontier_of_halfBall_sep mkPt_one_zero_ne hpos_imp hneg_imp hQ⟩
  · have hm_eq_c0 : m.1 = c₀.1.1.1 := by
      rcases hm_side with h0 | h1
      · exact h0
      · exfalso
        have hm_pos : 0 < m.1 := by omega
        refine hL ⟨hm_pos, ?_⟩
        have hc_eq : hcell_L_mk hm_pos = c₀ :=
          Subtype.ext (Prod.ext (Fin.ext (by dsimp [hcell_L_mk]; omega)) rfl)
        rwa [hc_eq]
    have hmR : m.1 + 1 < G.M := by have := c₀.2.1; omega
    set cR : G.Cell := ⟨(m, n₀), ⟨hmR, hn₀_lt⟩⟩
    have hcR_unsafe : ¬ G.IsSafeCell L cR := by
      have hc_eq : cR = c₀ := Subtype.ext (Prod.ext (Fin.ext hm_eq_c0) rfl)
      rwa [hc_eq]
    have hR_sub : ∀ Q ∈ Metric.ball P r, P 0 < Q 0 → Q ∈ G.safeSquaresObst L := by
      intro Q hQ hgt
      obtain ⟨hy1, hy2, _, hx2⟩ := hball_coords Q hQ
      have hQ_int : Q ∈ interior (G.cellSquare cR) := by
        rw [G.interior_cellSquare]
        exact ⟨by dsimp [cR]; linarith, by dsimp [cR]; nlinarith, hy1, hy2⟩
      exact G.interior_cellSquare_subset_safeSquaresObst L hcR_unsafe hQ_int
    have hL_free : ∀ Q ∈ Metric.ball P r, Q 0 < P 0 → Q ∈ interior (G.safeSquaresFree L) := by
      by_cases hm_pos : 0 < m.1
      · set cL := hcell_L_mk hm_pos
        have hcL_safe : G.IsSafeCell L cL := by
          by_contra hcL_unsafe; exact hL ⟨hm_pos, hcL_unsafe⟩
        have hm1 : ((cL.1.1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          change ((m.1 - 1 : ℕ) : ℝ) = (m : ℝ) - 1
          rw [Nat.cast_sub hm_pos, Nat.cast_one]
        intro Q hQ hlt
        obtain ⟨hy1, hy2, hx1, _⟩ := hball_coords Q hQ
        have hQ_int : Q ∈ interior (G.cellSquare cL) := by
          rw [G.interior_cellSquare, hm1]
          exact ⟨by nlinarith, by nlinarith, hy1, hy2⟩
        exact G.interior_cellSquare_subset_interior_safeSquaresFree L hcL_safe hQ_int
      · have hm0 : m.1 = 0 := by omega
        have hU_open : IsOpen (Metric.ball P r ∩ {Q : EuclideanSpace ℝ (Fin 2) | Q 0 < P 0}) :=
          Metric.isOpen_ball.inter
            (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0) continuous_const)
        have hU_sub := half_space_free_of_disjoint_unsafe (G := G) (L := L) hU_open
          (fun Q hQ hu => by
            rw [G.mem_unsafeUnion_iff] at hu
            obtain ⟨c, _, hQc⟩ := hu
            rw [G.mem_cellSquare_iff] at hQc
            have hlt : Q 0 < P 0 := hQ.2
            have hm0r : (m : ℝ) = 0 := by exact_mod_cast hm0
            have hc_nn : (0 : ℝ) ≤ (c.1.1 : ℝ) := Nat.cast_nonneg _
            nlinarith [hQc.1])
        exact fun Q hQ hlt => hU_sub ⟨hQ, hlt⟩
    refine ⟨r, hr, -(mkPt 1 0), neg_ne_zero.mpr mkPt_one_zero_ne, fun Q hQ => ?_⟩
    have hpos_imp : ∀ Q' ∈ Metric.ball P r, 0 < inner ℝ (-(mkPt 1 0)) (Q' - P) →
        Q' ∈ interior (G.safeSquaresFree L) := fun Q' hQ' h =>
      hL_free Q' hQ' (by rw [inner_neg_left, inner_e0, PiLp.sub_apply] at h; linarith)
    have hneg_imp : ∀ Q' ∈ Metric.ball P r, inner ℝ (-(mkPt 1 0)) (Q' - P) < 0 →
        Q' ∈ (G.safeSquaresFree L)ᶜ := fun Q' hQ' h => by
      rw [G.safeSquaresFree_def, compl_compl]
      exact hR_sub Q' hQ' (by rw [inner_neg_left, inner_e0, PiLp.sub_apply] at h; linarith)
    exact ⟨hpos_imp Q hQ, hneg_imp Q hQ,
      mem_frontier_of_halfBall_sep (neg_ne_zero.mpr mkPt_one_zero_ne) hpos_imp hneg_imp hQ⟩

private lemma polygonalBoundary_horizontal_edge (G : DiscreteDTM) (L : Fin G.M → Fin G.N → ℝ)
    {P : EuclideanSpace ℝ (Fin 2)} {c₀ : G.Cell} (hc₀_unsafe : ¬ G.IsSafeCell L c₀)
    (hP_not_int : P ∉ interior (G.unsafeUnion L))
    {n : Fin G.N} (hn_eq : P 1 = G.origin 1 + (n : ℝ) * G.ΔY)
    (hn_side : n.1 = c₀.1.2.1 ∨ n.1 = c₀.1.2.1 + 1)
    (hx_lo : G.origin 0 + (c₀.1.1 : ℝ) * G.ΔX < P 0)
    (hx_hi : P 0 < G.origin 0 + ((c₀.1.1 : ℝ) + 1) * G.ΔX) :
    ∃ r > 0, ∃ ν : EuclideanSpace ℝ (Fin 2), ν ≠ 0 ∧
      ∀ Q ∈ Metric.ball P r,
        (0 < inner ℝ ν (Q - P) → Q ∈ interior (G.safeSquaresFree L)) ∧
        (inner ℝ ν (Q - P) < 0 → Q ∈ (G.safeSquaresFree L)ᶜ) ∧
        (inner ℝ ν (Q - P) = 0 → Q ∈ frontier (G.safeSquaresFree L)) := by
  have hΔY := G.hΔY
  set m₀ : Fin G.M := c₀.1.1
  have hm₀_lt : m₀.1 + 1 < G.M := c₀.2.1
  set r := min (min (P 0 - (G.origin 0 + (m₀ : ℝ) * G.ΔX))
    ((G.origin 0 + ((m₀ : ℝ) + 1) * G.ΔX) - P 0)) G.ΔY
  have hr : 0 < r := lt_min (lt_min (sub_pos.mpr hx_lo) (sub_pos.mpr hx_hi)) hΔY
  have hball_coords : ∀ Q ∈ Metric.ball P r,
      G.origin 0 + (m₀ : ℝ) * G.ΔX < Q 0 ∧ Q 0 < G.origin 0 + ((m₀ : ℝ) + 1) * G.ΔX ∧
      G.origin 1 + (n : ℝ) * G.ΔY - G.ΔY < Q 1 ∧ Q 1 < G.origin 1 + (n : ℝ) * G.ΔY + G.ΔY := by
    intro Q hQ
    rw [Metric.mem_ball] at hQ
    have h0 := lt_of_le_of_lt (abs_coord_sub_le_dist P Q 0) hQ
    have h1 := lt_of_le_of_lt (abs_coord_sub_le_dist P Q 1) hQ
    rw [abs_lt] at h0 h1
    have hr1 : r ≤ P 0 - (G.origin 0 + (m₀ : ℝ) * G.ΔX) :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    have hr2 : r ≤ G.origin 0 + ((m₀ : ℝ) + 1) * G.ΔX - P 0 :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    have hr3 : r ≤ G.ΔY := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  let hcell_D_mk : 0 < n.1 → G.Cell := fun hn_pos =>
    ⟨(m₀, ⟨n.1 - 1, by have := n.isLt; omega⟩), ⟨hm₀_lt, by dsimp; have := n.isLt; omega⟩⟩
  by_cases hD : ∃ hn_pos : 0 < n.1, ¬ G.IsSafeCell L (hcell_D_mk hn_pos)
  · obtain ⟨hn_pos, hcD_unsafe⟩ := hD
    set cD := hcell_D_mk hn_pos
    have hn1 : ((cD.1.2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      change ((n.1 - 1 : ℕ) : ℝ) = (n : ℝ) - 1
      rw [Nat.cast_sub hn_pos, Nat.cast_one]
    have hD_sub : ∀ Q ∈ Metric.ball P r, Q 1 < P 1 → Q ∈ G.safeSquaresObst L := by
      intro Q hQ hlt
      obtain ⟨hx1, hx2, hy1, _⟩ := hball_coords Q hQ
      have hQ_int : Q ∈ interior (G.cellSquare cD) := by
        rw [G.interior_cellSquare, hn1]
        exact ⟨hx1, hx2, by nlinarith, by nlinarith⟩
      exact G.interior_cellSquare_subset_safeSquaresObst L hcD_unsafe hQ_int
    have hU_free : ∀ Q ∈ Metric.ball P r, P 1 < Q 1 → Q ∈ interior (G.safeSquaresFree L) := by
      by_cases hnU : n.1 + 1 < G.N
      · set cU : G.Cell := ⟨(m₀, n), ⟨hm₀_lt, hnU⟩⟩
        have hcU_safe : G.IsSafeCell L cU := by
          by_contra hcU_unsafe
          apply hP_not_int
          rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
          refine ⟨r, hr, fun Q hQ => ?_⟩
          obtain ⟨hx1, hx2, hy1, hy2⟩ := hball_coords Q hQ
          rw [G.mem_unsafeUnion_iff]
          by_cases hle : Q 1 ≤ P 1
          · refine ⟨cD, hcD_unsafe, ?_⟩
            rw [G.mem_cellSquare_iff, hn1]
            exact ⟨le_of_lt hx1, le_of_lt hx2, by nlinarith, by nlinarith⟩
          · refine ⟨cU, hcU_unsafe, ?_⟩
            rw [G.mem_cellSquare_iff]
            exact ⟨le_of_lt hx1, le_of_lt hx2, by dsimp [cU]; linarith, by dsimp [cU]; nlinarith⟩
        intro Q hQ hgt
        obtain ⟨hx1, hx2, _, hy2⟩ := hball_coords Q hQ
        have hQ_int : Q ∈ interior (G.cellSquare cU) := by
          rw [G.interior_cellSquare]
          exact ⟨hx1, hx2, by dsimp [cU]; linarith, by dsimp [cU]; nlinarith⟩
        exact G.interior_cellSquare_subset_interior_safeSquaresFree L hcU_safe hQ_int
      · have hU_open : IsOpen (Metric.ball P r ∩ {Q : EuclideanSpace ℝ (Fin 2) | P 1 < Q 1}) :=
          Metric.isOpen_ball.inter
            (isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))
        have hU_sub := half_space_free_of_disjoint_unsafe (G := G) (L := L) hU_open
          (fun Q hQ hu => by
            rw [G.mem_unsafeUnion_iff] at hu
            obtain ⟨c, _, hQc⟩ := hu
            rw [G.mem_cellSquare_iff] at hQc
            have hle : ((c.1.2 : ℕ) : ℝ) + 1 ≤ (n : ℕ) := by
              have hnat : c.1.2.1 + 1 ≤ n.1 := by have := c.2.2; omega
              exact_mod_cast hnat
            have hgt : P 1 < Q 1 := hQ.2
            nlinarith [hQc.2.2.2])
        exact fun Q hQ hgt => hU_sub ⟨hQ, hgt⟩
    refine ⟨r, hr, mkPt 0 1, mkPt_zero_one_ne, fun Q hQ => ?_⟩
    have hpos_imp : ∀ Q' ∈ Metric.ball P r, 0 < inner ℝ (mkPt 0 1) (Q' - P) →
        Q' ∈ interior (G.safeSquaresFree L) := fun Q' hQ' h =>
      hU_free Q' hQ' (by rw [inner_e1, PiLp.sub_apply] at h; linarith)
    have hneg_imp : ∀ Q' ∈ Metric.ball P r, inner ℝ (mkPt 0 1) (Q' - P) < 0 →
        Q' ∈ (G.safeSquaresFree L)ᶜ := fun Q' hQ' h => by
      rw [G.safeSquaresFree_def, compl_compl]
      exact hD_sub Q' hQ' (by rw [inner_e1, PiLp.sub_apply] at h; linarith)
    exact ⟨hpos_imp Q hQ, hneg_imp Q hQ,
      mem_frontier_of_halfBall_sep mkPt_zero_one_ne hpos_imp hneg_imp hQ⟩
  · have hn_eq_c0 : n.1 = c₀.1.2.1 := by
      rcases hn_side with h0 | h1
      · exact h0
      · exfalso
        have hn_pos : 0 < n.1 := by omega
        refine hD ⟨hn_pos, ?_⟩
        have hc_eq : hcell_D_mk hn_pos = c₀ :=
          Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp [hcell_D_mk]; omega)))
        rwa [hc_eq]
    have hnU : n.1 + 1 < G.N := by have := c₀.2.2; omega
    set cU : G.Cell := ⟨(m₀, n), ⟨hm₀_lt, hnU⟩⟩
    have hcU_unsafe : ¬ G.IsSafeCell L cU := by
      have hc_eq : cU = c₀ := Subtype.ext (Prod.ext rfl (Fin.ext hn_eq_c0))
      rwa [hc_eq]
    have hU_sub : ∀ Q ∈ Metric.ball P r, P 1 < Q 1 → Q ∈ G.safeSquaresObst L := by
      intro Q hQ hgt
      obtain ⟨hx1, hx2, _, hy2⟩ := hball_coords Q hQ
      have hQ_int : Q ∈ interior (G.cellSquare cU) := by
        rw [G.interior_cellSquare]
        exact ⟨hx1, hx2, by dsimp [cU]; linarith, by dsimp [cU]; nlinarith⟩
      exact G.interior_cellSquare_subset_safeSquaresObst L hcU_unsafe hQ_int
    have hD_free : ∀ Q ∈ Metric.ball P r, Q 1 < P 1 → Q ∈ interior (G.safeSquaresFree L) := by
      by_cases hn_pos : 0 < n.1
      · set cD := hcell_D_mk hn_pos
        have hcD_safe : G.IsSafeCell L cD := by
          by_contra hcD_unsafe; exact hD ⟨hn_pos, hcD_unsafe⟩
        have hn1 : ((cD.1.2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          change ((n.1 - 1 : ℕ) : ℝ) = (n : ℝ) - 1
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
        intro Q hQ hlt
        obtain ⟨hx1, hx2, hy1, _⟩ := hball_coords Q hQ
        have hQ_int : Q ∈ interior (G.cellSquare cD) := by
          rw [G.interior_cellSquare, hn1]
          exact ⟨hx1, hx2, by nlinarith, by nlinarith⟩
        exact G.interior_cellSquare_subset_interior_safeSquaresFree L hcD_safe hQ_int
      · have hn0 : n.1 = 0 := by omega
        have hU_open : IsOpen (Metric.ball P r ∩ {Q : EuclideanSpace ℝ (Fin 2) | Q 1 < P 1}) :=
          Metric.isOpen_ball.inter
            (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) continuous_const)
        have hU_sub := half_space_free_of_disjoint_unsafe (G := G) (L := L) hU_open
          (fun Q hQ hu => by
            rw [G.mem_unsafeUnion_iff] at hu
            obtain ⟨c, _, hQc⟩ := hu
            rw [G.mem_cellSquare_iff] at hQc
            have hlt : Q 1 < P 1 := hQ.2
            have hn0r : (n : ℝ) = 0 := by exact_mod_cast hn0
            have hc_nn : (0 : ℝ) ≤ (c.1.2 : ℝ) := Nat.cast_nonneg _
            nlinarith [hQc.2.2.1])
        exact fun Q hQ hlt => hU_sub ⟨hQ, hlt⟩
    refine ⟨r, hr, -(mkPt 0 1), neg_ne_zero.mpr mkPt_zero_one_ne, fun Q hQ => ?_⟩
    have hpos_imp : ∀ Q' ∈ Metric.ball P r, 0 < inner ℝ (-(mkPt 0 1)) (Q' - P) →
        Q' ∈ interior (G.safeSquaresFree L) := fun Q' hQ' h =>
      hD_free Q' hQ' (by rw [inner_neg_left, inner_e1, PiLp.sub_apply] at h; linarith)
    have hneg_imp : ∀ Q' ∈ Metric.ball P r, inner ℝ (-(mkPt 0 1)) (Q' - P) < 0 →
        Q' ∈ (G.safeSquaresFree L)ᶜ := fun Q' hQ' h => by
      rw [G.safeSquaresFree_def, compl_compl]
      exact hU_sub Q' hQ' (by rw [inner_neg_left, inner_e1, PiLp.sub_apply] at h; linarith)
    exact ⟨hpos_imp Q hQ, hneg_imp Q hQ,
      mem_frontier_of_halfBall_sep (neg_ne_zero.mpr mkPt_zero_one_ne) hpos_imp hneg_imp hQ⟩

/-- Safe-squares free space has polygonal boundary with vertex set `G.gridPointsFinset`
(Section III.C, Approach 2). -/
theorem DiscreteDTM.safeSquares_hasPolygonalBoundary (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) :
    HasPolygonalBoundary (G.safeSquaresFree L)
      (G.gridPointsFinset : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro P hP_fr hP_notG
  rw [G.frontier_safeSquaresFree_eq_frontier_unsafeUnion, frontier,
    (G.isClosed_unsafeUnion L).closure_eq] at hP_fr
  obtain ⟨hP_u, hP_not_int⟩ := hP_fr
  rw [G.mem_unsafeUnion_iff] at hP_u
  obtain ⟨c₀, hc₀_unsafe, hP_c₀⟩ := hP_u
  rw [G.mem_cellSquare_iff] at hP_c₀
  have hnot_strict : ¬ (G.origin 0 + (c₀.1.1 : ℝ) * G.ΔX < P 0 ∧
      P 0 < G.origin 0 + ((c₀.1.1 : ℝ) + 1) * G.ΔX ∧
      G.origin 1 + (c₀.1.2 : ℝ) * G.ΔY < P 1 ∧
      P 1 < G.origin 1 + ((c₀.1.2 : ℝ) + 1) * G.ΔY) := by
    intro hstrict
    have hint : P ∈ interior (G.cellSquare c₀) := by rw [G.interior_cellSquare]; exact hstrict
    exact hP_not_int (G.interior_cellSquare_subset_safeSquaresObst L hc₀_unsafe hint)
  have hnot_grid_pair : ∀ (m : Fin G.M) (n : Fin G.N),
      ¬ (P 0 = G.origin 0 + (m : ℝ) * G.ΔX ∧ P 1 = G.origin 1 + (n : ℝ) * G.ΔY) := by
    rintro m n ⟨h0, h1⟩
    apply hP_notG
    rw [Finset.mem_coe, G.mem_gridPointsFinset_iff]
    refine ⟨m, n, ?_⟩
    ext i; fin_cases i
    · simp [G.gridPoint_zero, h0]
    · simp [G.gridPoint_one, h1]
  by_cases hx_edge : P 0 = G.origin 0 + (c₀.1.1 : ℝ) * G.ΔX ∨
      P 0 = G.origin 0 + ((c₀.1.1 : ℝ) + 1) * G.ΔX
  · obtain ⟨m, hm_eq, hm_side⟩ : ∃ m : Fin G.M,
        P 0 = G.origin 0 + (m : ℝ) * G.ΔX ∧ (m.1 = c₀.1.1.1 ∨ m.1 = c₀.1.1.1 + 1) := by
      rcases hx_edge with h0 | h1
      · exact ⟨c₀.1.1, h0, Or.inl rfl⟩
      · exact ⟨⟨c₀.1.1.1 + 1, c₀.2.1⟩, by simpa [Nat.cast_add, Nat.cast_one] using h1, Or.inr rfl⟩
    have hy_lo : G.origin 1 + (c₀.1.2 : ℝ) * G.ΔY < P 1 :=
      lt_of_le_of_ne hP_c₀.2.2.1 fun hEq => hnot_grid_pair m c₀.1.2 ⟨hm_eq, hEq.symm⟩
    have hy_hi : P 1 < G.origin 1 + ((c₀.1.2 : ℝ) + 1) * G.ΔY :=
      lt_of_le_of_ne hP_c₀.2.2.2 fun hEq =>
        hnot_grid_pair m ⟨c₀.1.2.1 + 1, c₀.2.2⟩
          ⟨hm_eq, by simpa [Nat.cast_add, Nat.cast_one] using hEq⟩
    exact polygonalBoundary_vertical_edge G L hc₀_unsafe hP_not_int hm_eq hm_side hy_lo hy_hi
  · push Not at hx_edge
    have hx_lo : G.origin 0 + (c₀.1.1 : ℝ) * G.ΔX < P 0 :=
      lt_of_le_of_ne hP_c₀.1 (Ne.symm hx_edge.1)
    have hx_hi : P 0 < G.origin 0 + ((c₀.1.1 : ℝ) + 1) * G.ΔX :=
      lt_of_le_of_ne hP_c₀.2.1 hx_edge.2
    have hy_edge : P 1 = G.origin 1 + (c₀.1.2 : ℝ) * G.ΔY ∨
        P 1 = G.origin 1 + ((c₀.1.2 : ℝ) + 1) * G.ΔY := by
      by_contra hno
      push Not at hno
      exact hnot_strict ⟨hx_lo, hx_hi,
        lt_of_le_of_ne hP_c₀.2.2.1 (Ne.symm hno.1),
        lt_of_le_of_ne hP_c₀.2.2.2 hno.2⟩
    obtain ⟨n, hn_eq, hn_side⟩ : ∃ n : Fin G.N,
        P 1 = G.origin 1 + (n : ℝ) * G.ΔY ∧ (n.1 = c₀.1.2.1 ∨ n.1 = c₀.1.2.1 + 1) := by
      rcases hy_edge with h0 | h1
      · exact ⟨c₀.1.2, h0, Or.inl rfl⟩
      · exact ⟨⟨c₀.1.2.1 + 1, c₀.2.2⟩, by simpa [Nat.cast_add, Nat.cast_one] using h1, Or.inr rfl⟩
    exact polygonalBoundary_horizontal_edge G L hc₀_unsafe hP_not_int hn_eq hn_side hx_lo hx_hi

/-- Every standard FTP of the safe-squares free space lies on the discrete DTM grid
(Section III.C, Approach 2 + Proposition 1). -/
theorem DiscreteDTM.safeSquares_ftp_subset_grid (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) (P_A P_T : EuclideanSpace ℝ (Fin 2))
    (hFTP : IsStandardFTP (G.safeSquaresFree L) P_A P_T) :
    P_T ∈ G.gridPointsFinset :=
  proposition1_polygonalFTP (G.safeSquares_hasPolygonalBoundary L) hFTP

/-- The set of all standard FTPs of the safe-squares free space is finite with cardinality
at most `G.M * G.N` (Section III.C + Proposition 1). -/
theorem DiscreteDTM.safeSquares_ftp_finite_and_card_le (G : DiscreteDTM)
    (L : Fin G.M → Fin G.N → ℝ) (P_A : EuclideanSpace ℝ (Fin 2)) :
    {P_T | IsStandardFTP (G.safeSquaresFree L) P_A P_T}.Finite ∧
      {P_T | IsStandardFTP (G.safeSquaresFree L) P_A P_T}.ncard ≤ G.M * G.N := by
  have hsub : {P_T | IsStandardFTP (G.safeSquaresFree L) P_A P_T} ⊆
      (G.gridPointsFinset : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun _ hFTP => G.safeSquares_ftp_subset_grid L P_A _ hFTP
  refine ⟨G.gridPointsFinset.finite_toSet.subset hsub, ?_⟩
  calc {P_T | IsStandardFTP (G.safeSquaresFree L) P_A P_T}.ncard
      ≤ (G.gridPointsFinset : Set (EuclideanSpace ℝ (Fin 2))).ncard :=
        Set.ncard_le_ncard hsub G.gridPointsFinset.finite_toSet
    _ = G.gridPointsFinset.card := Set.ncard_coe_finset G.gridPointsFinset
    _ = G.M * G.N := G.card_gridPointsFinset

/-! ### 5. Proposition 2 (`prp:finiteGraph`): Bounded-Altitude Finite Reachability -/

/-- Uniform positive lower bound on the single-step ALO altitude loss between distinct points of
any finite horizontal set `S` when `‖W‖ < V_{max}` (key ingredient of Proposition 2). -/
theorem exists_min_step_altLoss (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (S : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ c_min > 0, ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → c_min ≤ p.aloManifold W (P₂ - P₁) := by
  classical
  let pairs := (S ×ˢ S).filter (fun q => q.1 ≠ q.2)
  by_cases hne : pairs.Nonempty
  · let vals := pairs.image (fun q => p.aloManifold W (q.2 - q.1))
    have hvals_ne : vals.Nonempty := hne.image _
    refine ⟨vals.min' hvals_ne, ?_, ?_⟩
    · obtain ⟨q, hq, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
      rw [← hEq]
      have hq_ne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      exact p.aloManifold_pos hW (sub_ne_zero.mpr hq_ne.symm)
    · intro P₁ hP₁ P₂ hP₂ h12
      apply Finset.min'_le
      refine Finset.mem_image.mpr ⟨(P₁, P₂), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP₁, hP₂⟩, h12⟩
  · refine ⟨1, zero_lt_one, fun P₁ hP₁ P₂ hP₂ h12 => ?_⟩
    exfalso
    exact hne ⟨(P₁, P₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hP₁, hP₂⟩, h12⟩⟩

/-- A valid step chain `[P_0, P_1, ..., P_k]` over a finite horizontal node set `S` is a
non-empty list of points in `S` whose consecutive points are distinct with positive ALO
altitude loss (Proposition 2 `prp:finiteGraph`). -/
def ValidStepChain (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (L : List (EuclideanSpace ℝ (Fin 2))) : Prop :=
  L ≠ [] ∧ (∀ P ∈ L, P ∈ S) ∧ L.IsChain (fun P₁ P₂ => P₁ ≠ P₂ ∧ 0 < p.aloManifold W (P₂ - P₁))

/-- Definitional unfolding of `ValidStepChain`. -/
theorem validStepChain_def (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (L : List (EuclideanSpace ℝ (Fin 2))) :
    ValidStepChain p W S L =
      (L ≠ [] ∧ (∀ P ∈ L, P ∈ S) ∧
        L.IsChain (fun P₁ P₂ => P₁ ≠ P₂ ∧ 0 < p.aloManifold W (P₂ - P₁))) := by rfl

/-- When `‖W‖ < V_{max}`, every step between distinct points has strictly positive ALO altitude
loss, so `ValidStepChain` is equivalent to non-emptiness, membership in `S`, and distinctness
of consecutive nodes. -/
theorem validStepChain_iff_of_wind_lt (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : List (EuclideanSpace ℝ (Fin 2))) :
    ValidStepChain p W S L ↔ L ≠ [] ∧ (∀ P ∈ L, P ∈ S) ∧ L.IsChain (· ≠ ·) := by
  rw [validStepChain_def]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · exact List.IsChain.imp fun _ _ h => h.1
  · exact List.IsChain.imp fun _ _ hne => ⟨hne, p.aloManifold_pos hW (sub_ne_zero.mpr hne.symm)⟩

/-- Cumulative ALO straight-glide altitude loss along a horizontal waypoint chain
`[P_0, P_1, ..., P_k]`. -/
noncomputable def chainAltLoss (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2)) :
    List (EuclideanSpace ℝ (Fin 2)) → ℝ
  | [] => 0
  | [_] => 0
  | P₁ :: P₂ :: rest => p.aloManifold W (P₂ - P₁) + chainAltLoss p W (P₂ :: rest)

/-- Altitude loss of the empty chain is `0`. -/
@[simp]
theorem chainAltLoss_nil (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2)) :
    chainAltLoss p W [] = 0 := by rfl

/-- Altitude loss of a singleton chain is `0`. -/
@[simp]
theorem chainAltLoss_singleton (p : AircraftParams) (W P : EuclideanSpace ℝ (Fin 2)) :
    chainAltLoss p W [P] = 0 := by rfl

/-- Recursive unfolding of `chainAltLoss` on a chain of length at least two. -/
@[simp]
theorem chainAltLoss_cons_cons (p : AircraftParams) (W P₁ P₂ : EuclideanSpace ℝ (Fin 2))
    (rest : List (EuclideanSpace ℝ (Fin 2))) :
    chainAltLoss p W (P₁ :: P₂ :: rest) =
      p.aloManifold W (P₂ - P₁) + chainAltLoss p W (P₂ :: rest) := by rfl

/-- Cumulative ALO altitude loss along any chain is nonnegative when `‖W‖ < V_{max}`. -/
theorem chainAltLoss_nonneg (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (L : List (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ chainAltLoss p W L := by
  induction L with
  | nil => simp
  | cons P₁ tl ih =>
    cases tl with
    | nil => simp
    | cons P₂ rest =>
      rw [chainAltLoss_cons_cons]
      exact add_nonneg (p.aloManifold_nonneg hW (P₂ - P₁)) ih

private lemma chainAltLoss_ge_mul_length (p : AircraftParams) (W : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2))) {c_min : ℝ}
    (hmin : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → c_min ≤ p.aloManifold W (P₂ - P₁))
    (L : List (EuclideanSpace ℝ (Fin 2))) (hchain : ValidStepChain p W S L) :
    ((L.length - 1 : ℕ) : ℝ) * c_min ≤ chainAltLoss p W L := by
  induction L with
  | nil => exact (hchain.1 rfl).elim
  | cons P₁ tl ih =>
    cases tl with
    | nil => simp
    | cons P₂ rest =>
      rw [chainAltLoss_cons_cons]
      obtain ⟨_, hmem, his⟩ := hchain
      rw [List.isChain_cons_cons] at his
      have hstep : c_min ≤ p.aloManifold W (P₂ - P₁) :=
        hmin P₁ (hmem P₁ (by simp)) P₂ (hmem P₂ (by simp)) his.1.1
      have htl : ValidStepChain p W S (P₂ :: rest) :=
        ⟨List.cons_ne_nil _ _, fun P hP => hmem P (List.mem_cons_of_mem _ hP), his.2⟩
      have hih := ih htl
      have hlen : ((P₁ :: P₂ :: rest).length - 1 : ℕ) = ((P₂ :: rest).length - 1) + 1 := by
        simp
      rw [hlen, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- Upper bound on the length of any valid step chain whose cumulative altitude loss does not
exceed `D_max` (Proposition 2 `prp:finiteGraph`). -/
theorem chain_length_bound (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (S : Finset (EuclideanSpace ℝ (Fin 2))) {c_min D_max : ℝ} (hc_min : 0 < c_min)
    (hmin : ∀ P₁ ∈ S, ∀ P₂ ∈ S, P₁ ≠ P₂ → c_min ≤ p.aloManifold W (P₂ - P₁))
    {L : List (EuclideanSpace ℝ (Fin 2))} (hchain : ValidStepChain p W S L)
    (hbound : chainAltLoss p W L ≤ D_max) :
    L.length ≤ Nat.floor (max 0 D_max / c_min) + 1 := by
  have hge := chainAltLoss_ge_mul_length p W S hmin L hchain
  have hle_max : ((L.length - 1 : ℕ) : ℝ) * c_min ≤ max 0 D_max :=
    le_trans hge (le_trans hbound (le_max_right 0 D_max))
  have hdiv : ((L.length - 1 : ℕ) : ℝ) ≤ max 0 D_max / c_min :=
    (le_div_iff₀ hc_min).mpr hle_max
  have hfl : L.length - 1 ≤ Nat.floor (max 0 D_max / c_min) :=
    Nat.le_floor hdiv
  omega

private lemma finite_lists_of_length_le {α : Type*} (S : Finset α) (K : ℕ) :
    {L : List α | (∀ x ∈ L, x ∈ S) ∧ L.length ≤ K}.Finite := by
  have hsub : {L : List α | (∀ x ∈ L, x ∈ S) ∧ L.length ≤ K} ⊆
      ⋃ k ∈ Set.Iic K, {L : List α | (∀ x ∈ L, x ∈ S) ∧ L.length = k} := by
    intro L hL
    exact Set.mem_biUnion hL.2 ⟨hL.1, rfl⟩
  refine ((Set.finite_Iic K).biUnion fun k _ => ?_).subset hsub
  have hrange : {L : List α | (∀ x ∈ L, x ∈ S) ∧ L.length = k} ⊆
      Set.range (fun f : Fin k → {x : α // x ∈ S} => List.ofFn (fun i => (f i).1)) := by
    rintro L ⟨hmem, hlen⟩
    refine ⟨fun i => ⟨L.get (i.cast hlen.symm), hmem _ (List.get_mem _ _)⟩, ?_⟩
    apply List.ext_get (by simp [hlen])
    intro i h1 h2
    simp
  exact (Set.finite_range _).subset hrange

/-- Proposition 2 (`prp:finiteGraph`): when `‖W‖ < V_{max}`, the set of all `(P, d)` nodes
reachable from `P_A` by valid step chains over a finite horizontal node set `S` with cumulative
altitude loss `d ≤ D_max` is finite. -/
theorem proposition2_finite_bounded_nodes (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)}
    (hW : ‖W‖ < p.V_max) (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (P_A : EuclideanSpace ℝ (Fin 2)) (D_max : ℝ) :
    {v : EuclideanSpace ℝ (Fin 2) × ℝ |
      ∃ L, ValidStepChain p W S L ∧ L.head? = some P_A ∧ L.getLast? = some v.1 ∧
        chainAltLoss p W L = v.2 ∧ v.2 ≤ D_max}.Finite := by
  obtain ⟨c_min, hc_min, hmin⟩ := exists_min_step_altLoss p hW S
  set K := Nat.floor (max 0 D_max / c_min) + 1
  let ℒ := {L : List (EuclideanSpace ℝ (Fin 2)) | (∀ P ∈ L, P ∈ S) ∧ L.length ≤ K}
  have hℒ : ℒ.Finite := finite_lists_of_length_le S K
  let φ : List (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) × ℝ :=
    fun L => (L.getLast?.getD P_A, chainAltLoss p W L)
  refine (hℒ.image φ).subset ?_
  rintro ⟨P, d⟩ ⟨L, hchain, _, hlast, hloss, hd⟩
  refine ⟨L, ⟨hchain.2.1, chain_length_bound p S hc_min hmin hchain (hloss.symm ▸ hd)⟩, ?_⟩
  dsimp only [φ]
  rw [hlast]
  exact Prod.ext rfl hloss

/-- Specialization of Proposition 2 (`prp:finiteGraph`) to the discrete DTM grid extended by
the starting point `P_A` and destination `P_B`. -/
theorem DiscreteDTM.proposition2_discrete_grid_finite [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (G : DiscreteDTM) (p : AircraftParams) {W : EuclideanSpace ℝ (Fin 2)} (hW : ‖W‖ < p.V_max)
    (P_A P_B : EuclideanSpace ℝ (Fin 2)) (D_max : ℝ) :
    {v : EuclideanSpace ℝ (Fin 2) × ℝ |
      ∃ L, ValidStepChain p W (insert P_A (insert P_B G.gridPointsFinset)) L ∧
        L.head? = some P_A ∧ L.getLast? = some v.1 ∧
        chainAltLoss p W L = v.2 ∧ v.2 ≤ D_max}.Finite :=
  proposition2_finite_bounded_nodes p hW (insert P_A (insert P_B G.gridPointsFinset)) P_A D_max

end Papers.arxiv_2304_06499
