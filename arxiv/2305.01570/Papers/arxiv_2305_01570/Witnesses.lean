module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01570.Algorithm
public import Papers.arxiv_2305_01570.Defs
public import Papers.arxiv_2305_01570.MainTheorem
public import Papers.arxiv_2305_01570.NACColorings
public import Papers.arxiv_2305_01570.PFrameworks
public import Papers.arxiv_2305_01570.SymmetricFlex
public import Papers.arxiv_2305_01570.TPFrameworks

import Papers.arxiv_2305_01570.CycleBasis
import Papers.arxiv_2305_01570.FlexImpliesAP

/-!
# Concrete Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate planar frameworks verifying that the hypotheses of
the main theorems in `arXiv:2305.01570v2` hold jointly across flexible, rigid, braced, and
rotationally symmetric regimes under standard Lean axioms:

1. **Flexible TP-framework with triangles and parallelograms (`houseGraph`, `housePlacement`)**:
   a 5-vertex, 6-edge graph consisting of a unit square `(0, 1, 2, 3)` with a right triangle
   `(2, 3, 4)` attached along edge `2-3`. It is connected, a TP-framework (with simply connected
   simplicial complex `tpComplex houseGraph`), walk-independent, has exactly two angle-preserving
   classes, is both continuously and infinitesimally flexible, embeds as a non-trivial subgraph of
   a 2-factor Cartesian product, and admits a Cartesian NAC-coloring.
2. **Rigid braced P-framework (`bracedSquareGraph`, `unitSquarePlacement`) and rigid TP-framework
   (`doubleBracedSquareGraph`, `unitSquarePlacement`)**: bracing the unit square with diagonal
   `0-2` yields a connected braced P-framework with a single angle-preserving class that is both
   continuously and infinitesimally rigid; adding both diagonals (`K₄`) yields a rigid framework
   that is simultaneously a braced P-framework and a TP-framework.
3. **$\mathcal{C}_2$-symmetric flexible and $\mathcal{C}_4$-symmetric rigid P- and TP-framework
   (`centeredSquareGraph`, `centeredSquarePlacement`)**: the centered square `0 ↦ (1, 0)`,
   `1 ↦ (0, 1)`, `2 ↦ (-1, 0)`, `3 ↦ (0, -1)` is a connected P-framework and TP-framework that
   admits two $\mathcal{C}_2$-AP-classes (hence is $\mathcal{C}_2$-symmetric continuously and
   infinitesimally flexible) while admitting only one $\mathcal{C}_4$-AP-class (hence is flexible
   yet $\mathcal{C}_4$-symmetric continuously and infinitesimally rigid).
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_01570

/-! ### Shared Simplicial-Complex and Planar-Coordinate Helpers -/

section SharedHelpers

/-- Any reflexive 1-step walk `(c, c)` is homotopic to `trivialClosedWalk X c`. -/
private theorem step_refl_homotopic_trivial {V : Type*} (X : AbstractSimplicialComplex V) (c : V) :
    ComplexWalkHomotopic X (.step (isComplexEdge_refl X c)) (trivialClosedWalk X c) := by
  let S : ComplexWalk X c c := .step (isComplexEdge_refl X c)
  have hST : ComplexWalkHomotopic X (S.append (trivialClosedWalk X c)) (trivialClosedWalk X c) := by
    generalize trivialClosedWalk X c = T
    cases T with
    | step h =>
      rw [ComplexWalk.step_append]
      exact ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_step (isComplexEdge_refl X c) h h (isComplexTriangle_of_edge_left h))
    | cons h W =>
      rw [ComplexWalk.step_append]
      exact ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_cons (isComplexEdge_refl X c) h h
          (isComplexTriangle_of_edge_left h) W)
  exact (ComplexWalkHomotopic.append_trivial S).symm.trans hST

/-- A cone vertex `c` in an abstract simplicial complex `X` — adjacent to every vertex and forming
a 2-face with every complex edge — guarantees that `X` is simply connected. -/
private theorem isSimplyConnectedComplex_of_cone {V : Type*} (X : AbstractSimplicialComplex V)
    (c : V) (hedge : ∀ u : V, IsComplexEdge X c u)
    (htri : ∀ u v : V, IsComplexEdge X u v → IsComplexTriangle X c u v) :
    IsSimplyConnectedComplex X := by
  have : Nonempty V := ⟨c⟩
  have hconn : (oneSkeleton X).Connected := by
    refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
    have hreach : ∀ w : V, (oneSkeleton X).Reachable c w := fun w ↦ by
      by_cases hcw : c = w
      · exact hcw ▸ SimpleGraph.Reachable.refl c
      · exact SimpleGraph.Adj.reachable ((oneSkeleton_adj X c w).mpr ⟨hcw, hedge w⟩)
    exact (hreach u).symm.trans (hreach v)
  rw [isSimplyConnectedComplex_iff_exists_basepoint]
  refine ⟨hconn, c, fun W ↦ ?_⟩
  have hcone : ∀ {u v : V} (P : ComplexWalk X u v),
      ComplexWalkHomotopic X (.cons (hedge u) P) (.step (hedge v)) := by
    intro u v P
    induction P with
    | @step a b hab =>
      exact ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_step (hedge a) hab (hedge b) (htri a b hab))
    | @cons a b d hab Q ih =>
      exact (ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_cons (hedge a) hab (hedge b) (htri a b hab) Q)).trans ih
  have hprefix : ComplexWalkHomotopic X W (.cons (hedge c) W) := by
    cases W with
    | step h =>
      exact (ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_step (hedge c) h h (isComplexTriangle_of_edge_left h))).symm
    | cons h Q =>
      exact (ComplexWalkHomotopic.of_omit
        (ComplexMoveOmit.head_cons (hedge c) h h (isComplexTriangle_of_edge_left h) Q)).symm
  exact hprefix.trans ((hcone W).trans (step_refl_homotopic_trivial X c))

private theorem fin2_vec_ne {a b c d : ℝ} (h : a ≠ c ∨ b ≠ d) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[c, d] := fun heq ↦ by
  rcases h with h | h
  · exact h (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq)
  · exact h (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq)

private theorem sub_fin2 (a b c d : ℝ) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d] = !₂[a - c, b - d] :=
  fin2_ext (by simp) (by simp)

private theorem det2_fin2 (a b c d : ℝ) : det2 !₂[a, b] !₂[c, d] = a * d - b * c := by
  rw [det2_def]; simp

/-- Reversing the orientation of a non-degenerate parallelogram preserves non-degeneracy. -/
private theorem isNonDegenerateParallelogram_rev {V : Type*}
    {ρ : V → EuclideanSpace ℝ (Fin 2)} {u v w z : V}
    (h : IsNonDegenerateParallelogram ρ u v w z) :
    IsNonDegenerateParallelogram ρ u z w v := by
  refine isNonDegenerateParallelogram_def ρ u z w v ▸ ⟨h.other_sides.symm, ?_⟩
  rw [det2_swap]
  exact neg_ne_zero.mpr (isNonDegenerateParallelogram_def ρ u v w z ▸ h).2

private def isSquareCycleBool {n : ℕ} (a b c d u v w z : Fin n) : Bool :=
  (u == a && v == b && w == c && z == d) || (u == b && v == c && w == d && z == a) ||
  (u == c && v == d && w == a && z == b) || (u == d && v == a && w == b && z == c) ||
  (u == a && v == d && w == c && z == b) || (u == d && v == c && w == b && z == a) ||
  (u == c && v == b && w == a && z == d) || (u == b && v == a && w == d && z == c)

private theorem isParallelogramPlacement_of_unique_square {n : ℕ} {G : SimpleGraph (Fin n)}
    {ρ : Fin n → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective ρ) (a b c d : Fin n)
    (hiff : ∀ u v w z : Fin n, IsInducedFourCycle G u v w z →
      isSquareCycleBool a b c d u v w z = true)
    (hbase : IsNonDegenerateParallelogram ρ a b c d) :
    IsParallelogramPlacement G ρ := by
  rw [isParallelogramPlacement_def]
  refine ⟨hinj, fun u v w z h4 ↦ ?_⟩
  have hbr := isNonDegenerateParallelogram_rev hbase
  have hb := hiff u v w z h4
  simp only [isSquareCycleBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
  rcases hb with
    ((((((⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) |
      ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩) | ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  · exact hbase
  · exact hbase.rot
  · exact hbase.rot.rot
  · exact hbase.rot.rot.rot
  · exact hbr
  · exact hbr.rot
  · exact hbr.rot.rot
  · exact hbr.rot.rot.rot

end SharedHelpers

/-! ### Witness 1: Flexible TP-Framework with Triangles and Parallelograms (`houseGraph`) -/

section HouseWitness

/-- Boolean adjacency predicate for `houseGraph`. -/
@[nolint defsWithUnderscore]
def houseAdj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3) ||
  (u == 2 && v == 4) || (u == 4 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3)

/-- The 5-vertex, 6-edge house graph: a 4-cycle `(0, 1, 2, 3)` with a triangle `(2, 3, 4)`
attached along edge `2-3`. -/
@[nolint defsWithUnderscore]
def houseGraph : SimpleGraph (Fin 5) where
  Adj u v := houseAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidable adjacency for `houseGraph`. -/
@[nolint defsWithUnderscore]
local instance instDecidableRelHouseGraphAdj : DecidableRel houseGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (houseAdj u v = true))

theorem houseGraph_adj (u v : Fin 5) :
    houseGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  revert u v; decide

/-- Rational-coordinate placement of `houseGraph`: unit square `(0, 0), (1, 0), (1, 1), (0, 1)`
topped with right triangle vertex `(0, 2)`. -/
@[nolint defsWithUnderscore]
def housePlacement : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[0, 0]
  | ⟨1, _⟩ => !₂[1, 0]
  | ⟨2, _⟩ => !₂[1, 1]
  | ⟨3, _⟩ => !₂[0, 1]
  | ⟨4, _⟩ => !₂[0, 2]

@[simp] theorem housePlacement_zero : housePlacement 0 = !₂[0, 0] := by rfl
@[simp] theorem housePlacement_one : housePlacement 1 = !₂[1, 0] := by rfl
@[simp] theorem housePlacement_two : housePlacement 2 = !₂[1, 1] := by rfl
@[simp] theorem housePlacement_three : housePlacement 3 = !₂[0, 1] := by rfl
@[simp] theorem housePlacement_four : housePlacement 4 = !₂[0, 2] := by rfl

theorem houseGraph_connected : houseGraph.Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 5, houseGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 0 1)
    · exact (SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 0 3)
    · exact (SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : houseGraph.Adj 3 4))
  exact (h0 u).symm.trans (h0 v)

theorem housePlacement_injective : Function.Injective housePlacement := by
  intro u v h; by_contra huv
  fin_cases u <;> fin_cases v <;>
    first | exact huv rfl | exact fin2_vec_ne (by norm_num) h

theorem house_isParallelogramPlacement :
    IsParallelogramPlacement houseGraph housePlacement := by
  refine isParallelogramPlacement_of_unique_square housePlacement_injective 0 1 2 3 ?_ ?_
  · intro u v w z; rw [isInducedFourCycle_def, isFourCycle_def]; revert u v w z; decide
  · rw [isNonDegenerateParallelogram_def]
    refine ⟨?_, ?_⟩
    · dsimp [housePlacement]; rw [sub_fin2, sub_fin2]; exact fin2_ext (by norm_num) (by norm_num)
    · dsimp [housePlacement]; rw [sub_fin2, sub_fin2, det2_fin2]; norm_num

theorem house_threeCycles_nondegenerate (u v w : Fin 5)
    (h3 : IsThreeCycle houseGraph u v w) :
    IsNonDegenerateTriangle housePlacement u v w := by
  have hb : IsNonDegenerateTriangle housePlacement 2 3 4 := by
    rw [isNonDegenerateTriangle_def]
    dsimp [housePlacement]; rw [sub_fin2, sub_fin2, det2_fin2]; norm_num
  have hiff : ∀ u v w : Fin 5, IsThreeCycle houseGraph u v w →
      (u = 2 ∧ v = 3 ∧ w = 4) ∨ (u = 3 ∧ v = 4 ∧ w = 2) ∨ (u = 4 ∧ v = 2 ∧ w = 3) ∨
      (u = 2 ∧ v = 4 ∧ w = 3) ∨ (u = 4 ∧ v = 3 ∧ w = 2) ∨ (u = 3 ∧ v = 2 ∧ w = 4) := by
    intro a b c habc; rw [isThreeCycle_def] at habc; revert a b c habc; decide
  rcases hiff u v w h3 with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hb
  · exact hb.rot
  · exact hb.rot.rot
  · exact hb.swap
  · exact hb.swap.rot
  · exact hb.swap.rot.rot

theorem house_tpComplex_simplyConnected :
    IsSimplyConnectedComplex (tpComplex houseGraph) := by
  have hconeEdge : ∀ u : Fin 5, IsComplexEdge (tpComplex houseGraph) 2 u := fun u ↦ by
    rw [isComplexEdge_tpComplex_iff]
    have hdec : ∀ x : Fin 5, x = 2 ∨ houseGraph.Adj 2 x ∨
        ∃ a b : Fin 5, (2 ≠ x ∧ a ≠ b ∧ houseGraph.Adj 2 a ∧ houseGraph.Adj a x ∧
          houseGraph.Adj x b ∧ houseGraph.Adj b 2) := by decide
    rcases hdec u with rfl | hadj | ⟨a, b, h4⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨a, b, isFourCycle_def houseGraph 2 a u b ▸ h4⟩)
  refine isSimplyConnectedComplex_of_cone (tpComplex houseGraph) 2 hconeEdge (fun u v huv ↦ ?_)
  by_cases hu2 : 2 = u
  · subst hu2; exact isComplexTriangle_of_edge_left huv
  by_cases huv_eq : u = v
  · subst huv_eq; exact isComplexTriangle_of_edge_right (hconeEdge u)
  by_cases hv2 : v = 2
  · subst hv2; exact isComplexTriangle_of_edge_outer (hconeEdge u)
  rw [isComplexTriangle_tpComplex_iff hu2 huv_eq hv2]
  rw [isComplexEdge_tpComplex_iff] at huv
  have hdec : ∀ u v : Fin 5, 2 ≠ u → u ≠ v → v ≠ 2 →
      (u = v ∨ houseGraph.Adj u v ∨
        ∃ a b : Fin 5, (u ≠ v ∧ a ≠ b ∧ houseGraph.Adj u a ∧ houseGraph.Adj a v ∧
          houseGraph.Adj v b ∧ houseGraph.Adj b u)) →
      (houseGraph.Adj 2 u ∧ houseGraph.Adj u v ∧ houseGraph.Adj v 2) ∨
      (∃ z : Fin 5, (2 ≠ v ∧ u ≠ z ∧ houseGraph.Adj 2 u ∧ houseGraph.Adj u v ∧
          houseGraph.Adj v z ∧ houseGraph.Adj z 2) ∧
        ¬houseGraph.Adj 2 v ∧ ¬houseGraph.Adj u z) ∨
      (∃ z : Fin 5, (u ≠ 2 ∧ v ≠ z ∧ houseGraph.Adj u v ∧ houseGraph.Adj v 2 ∧
          houseGraph.Adj 2 z ∧ houseGraph.Adj z u) ∧
        ¬houseGraph.Adj u 2 ∧ ¬houseGraph.Adj v z) ∨
      (∃ z : Fin 5, (v ≠ u ∧ 2 ≠ z ∧ houseGraph.Adj v 2 ∧ houseGraph.Adj 2 u ∧
          houseGraph.Adj u z ∧ houseGraph.Adj z v) ∧
        ¬houseGraph.Adj v u ∧ ¬houseGraph.Adj 2 z) := by decide
  have huv' : u = v ∨ houseGraph.Adj u v ∨
      ∃ a b : Fin 5, (u ≠ v ∧ a ≠ b ∧ houseGraph.Adj u a ∧ houseGraph.Adj a v ∧
        houseGraph.Adj v b ∧ houseGraph.Adj b u) := by
    rcases huv with h | h | ⟨a, b, h4⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨a, b, isFourCycle_def houseGraph u a v b ▸ h4⟩)
  rcases hdec u v hu2 huv_eq hv2 huv' with h3 | ⟨z, h4⟩ | ⟨z, h4⟩ | ⟨z, h4⟩
  · exact Or.inl (isThreeCycle_def houseGraph 2 u v ▸ h3)
  · exact Or.inr (Or.inl ⟨z, isInducedFourCycle_def houseGraph 2 u v z ▸
      ⟨isFourCycle_def houseGraph 2 u v z ▸ h4.1, h4.2.1, h4.2.2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨z, isInducedFourCycle_def houseGraph u v 2 z ▸
      ⟨isFourCycle_def houseGraph u v 2 z ▸ h4.1, h4.2.1, h4.2.2⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z, isInducedFourCycle_def houseGraph v 2 u z ▸
      ⟨isFourCycle_def houseGraph v 2 u z ▸ h4.1, h4.2.1, h4.2.2⟩⟩))

theorem house_isTPFramework : IsTPFramework houseGraph housePlacement := by
  rw [isTPFramework_def]
  exact ⟨house_isParallelogramPlacement, house_threeCycles_nondegenerate,
    house_tpComplex_simplyConnected⟩

theorem house_isWalkIndependent : IsWalkIndependent houseGraph housePlacement :=
  lem_zeroSumAPclass house_isTPFramework

private def houseEdgeColorAux (u v : Fin 5) : Bool :=
  (u == 0 && v == 3) || (u == 3 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1)

private def houseEdgeColor : Sym2 (Fin 5) → Bool :=
  Sym2.lift ⟨houseEdgeColorAux, by decide⟩

private theorem houseEdgeColor_eq_of_apRel {e₁ e₂ : houseGraph.edgeSet}
    (h : APRel houseGraph e₁ e₂) : houseEdgeColor e₁.1 = houseEdgeColor e₂.1 := by
  refine APRel.le_of_equiv (R := fun a b ↦ houseEdgeColor a.1 = houseEdgeColor b.1)
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ ?_ ?_ h
  · intro a b htri; rw [triRel_def] at htri; rcases htri with ⟨u, v, w, h3, ha, hb⟩
    have hcol : ∀ x y z : Fin 5, houseGraph.Adj x y → houseGraph.Adj y z → houseGraph.Adj z x →
        houseEdgeColor s(x, y) = false ∧ houseEdgeColor s(y, z) = false ∧
        houseEdgeColor s(z, x) = false := by decide
    have h3' := isThreeCycle_def houseGraph u v w ▸ h3
    have hc := hcol u v w h3'.1 h3'.2.1 h3'.2.2
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [ha, hb, hc.1, hc.2.1, hc.2.2]
  · intro a b hpar; rw [parRel_def] at hpar; rcases hpar with ⟨u, v, w, z, h4, ha, hb⟩
    have hcol : ∀ u v w z : Fin 5, u ≠ w → v ≠ z → houseGraph.Adj u v → houseGraph.Adj v w →
        houseGraph.Adj w z → houseGraph.Adj z u →
        houseEdgeColor s(u, v) = houseEdgeColor s(w, z) := by decide
    have h4' := isFourCycle_def houseGraph u v w z ▸ h4
    rw [ha, hb]
    exact hcol u v w z h4'.1 h4'.2.1 h4'.2.2.1 h4'.2.2.2.1 h4'.2.2.2.2.1 h4'.2.2.2.2.2

theorem house_apClass_nontrivial : Nontrivial (APClass houseGraph) := by
  have h01 : houseGraph.Adj 0 1 := by decide
  have h03 : houseGraph.Adj 0 3 := by decide
  refine ⟨⟨apClassOfAdj houseGraph h01, apClassOfAdj houseGraph h03, fun heq ↦ ?_⟩⟩
  have hcol := houseEdgeColor_eq_of_apRel ((apClassOfAdj_eq_iff houseGraph h01 h03).mp heq)
  exact (by decide : houseEdgeColor s((0 : Fin 5), 1) ≠ houseEdgeColor s((0 : Fin 5), 3)) hcol

theorem house_apClass_card_eq_two : Nat.card (APClass houseGraph) = 2 := by
  have h01 : houseGraph.Adj 0 1 := by decide
  have h03 : houseGraph.Adj 0 3 := by decide
  have h12 : houseGraph.Adj 1 2 := by decide
  have h23 : houseGraph.Adj 2 3 := by decide
  have h24 : houseGraph.Adj 2 4 := by decide
  have h34 : houseGraph.Adj 3 4 := by decide
  have h4 : IsFourCycle houseGraph 0 1 2 3 := by rw [isFourCycle_def]; decide
  have h3 : IsThreeCycle houseGraph 2 3 4 := by rw [isThreeCycle_def]; decide
  have heq_23 : apClassOfAdj houseGraph h23 = apClassOfAdj houseGraph h01 :=
    (apClassOfAdj_eq_iff houseGraph h23 h01).mpr
      (APRel.of_par (by rw [parRel_def]; exact ⟨0, 1, 2, 3, h4, rfl, rfl⟩)).symm
  have heq_12 : apClassOfAdj houseGraph h12 = apClassOfAdj houseGraph h03 :=
    (apClassOfAdj_eq_iff houseGraph h12 h03).mpr
      (APRel.of_par (by rw [parRel_def]; exact ⟨1, 2, 3, 0, h4.rot, rfl, Sym2.eq_swap⟩))
  have heq_34 : apClassOfAdj houseGraph h34 = apClassOfAdj houseGraph h23 :=
    (apClassOfAdj_eq_iff houseGraph h34 h23).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨2, 3, 4, h3, Or.inr (Or.inl rfl), Or.inl rfl⟩))
  have heq_24 : apClassOfAdj houseGraph h24 = apClassOfAdj houseGraph h23 :=
    (apClassOfAdj_eq_iff houseGraph h24 h23).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨2, 3, 4, h3,
        Or.inr (Or.inr Sym2.eq_swap), Or.inl rfl⟩))
  let toBool : APClass houseGraph → Bool := fun r ↦
    houseEdgeColor (apClassOf_surjective houseGraph r).choose.1
  have htoBool : ∀ e : houseGraph.edgeSet, toBool (apClassOf houseGraph e) = houseEdgeColor e.1 :=
    fun e ↦ houseEdgeColor_eq_of_apRel
      (apClassOf_eq_iff.mp (apClassOf_surjective houseGraph (apClassOf houseGraph e)).choose_spec)
  let ofBool : Bool → APClass houseGraph := fun b ↦
    if b then apClassOfAdj houseGraph h03 else apClassOfAdj houseGraph h01
  have hleft : Function.LeftInverse ofBool toBool := by
    intro r; obtain ⟨⟨e, he⟩, rfl⟩ := apClassOf_surjective houseGraph r
    induction e using Sym2.ind with
    | _ u v =>
      have huv : houseGraph.Adj u v := houseGraph.mem_edgeSet.mp he
      dsimp only [ofBool]
      rw [htoBool ⟨s(u, v), he⟩, ← apClassOfAdj_def houseGraph huv]
      rcases (houseGraph_adj u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (apClassOfAdj_symm houseGraph h01).symm
      · exact heq_12.symm
      · exact (apClassOfAdj_symm houseGraph h12).symm ▸ heq_12.symm
      · exact heq_23.symm
      · exact (apClassOfAdj_symm houseGraph h23).symm ▸ heq_23.symm
      · exact (apClassOfAdj_symm houseGraph h03).symm
      · rfl
      · exact (heq_24.trans heq_23).symm
      · exact (apClassOfAdj_symm houseGraph h24).symm ▸ (heq_24.trans heq_23).symm
      · exact (heq_34.trans heq_23).symm
      · exact (apClassOfAdj_symm houseGraph h34).symm ▸ (heq_34.trans heq_23).symm
  have hright : Function.RightInverse ofBool toBool := fun b ↦ by
    cases b <;> dsimp only [ofBool] <;> simp only [Bool.false_eq_true, ↓reduceIte, apClassOfAdj_def,
      htoBool] <;> decide
  rw [Nat.card_congr ⟨toBool, ofBool, hleft, hright⟩, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem house_isFlexible : IsFlexible houseGraph housePlacement :=
  (thm_main houseGraph_connected house_isWalkIndependent).1.mpr house_apClass_nontrivial

theorem house_isInfinitesimallyFlexible :
    IsInfinitesimallyFlexible houseGraph housePlacement :=
  ((thm_main houseGraph_connected house_isWalkIndependent).2.1
    house_threeCycles_nondegenerate).1.mpr house_apClass_nontrivial

theorem house_exists_cartesianNACColoring :
    ∃ δ : houseGraph.edgeSet → EdgeColor, IsCartesianNACColoring houseGraph δ :=
  ((cor_FlexIffCartNAC houseGraph_connected house_isWalkIndependent).out 1 2).mp house_isFlexible

theorem house_isNontrivialSubgraphOfBoxProd_two :
    IsNontrivialSubgraphOfBoxProd houseGraph 2 := by
  have hbox := (thm_main houseGraph_connected house_isWalkIndependent).2.2
    (by rw [house_apClass_card_eq_two])
  rwa [house_apClass_card_eq_two] at hbox

theorem house_apClass_card_bound :
    Nat.card (APClass houseGraph) + 1 ≤ Fintype.card (Fin 5) :=
  card_APClass_le_card_vertex_sub_one houseGraph_connected house_isWalkIndependent

theorem house_apAlg_iteration_bound :
    ∑ w : Fin 5, (houseGraph.degree w).choose 2 ≤
      (houseGraph.maxDegree - 1) * houseGraph.edgeFinset.card :=
  apAlg_iteration_bound houseGraph

end HouseWitness

/-! ### Witness 2: Rigid Braced P-Framework & Rigid TP-Framework on the Unit Square -/

private def squareAdj (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 0) || (u == 0 && v == 3)

/-- The 4-cycle graph $C_4$ on `Fin 4` with cyclic edges `0-1-2-3-0`. -/
@[nolint defsWithUnderscore]
def squareGraph : SimpleGraph (Fin 4) where
  Adj u v := squareAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelSquareGraphAdj : DecidableRel squareGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (squareAdj u v = true))

theorem squareGraph_adj (u v : Fin 4) :
    squareGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by
  revert u v; decide

/-- Unit-square placement `0 ↦ (0, 0)`, `1 ↦ (1, 0)`, `2 ↦ (1, 1)`, `3 ↦ (0, 1)`. -/
@[nolint defsWithUnderscore]
def unitSquarePlacement : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[0, 0]
  | ⟨1, _⟩ => !₂[1, 0]
  | ⟨2, _⟩ => !₂[1, 1]
  | ⟨3, _⟩ => !₂[0, 1]

@[simp] theorem unitSquarePlacement_zero : unitSquarePlacement 0 = !₂[0, 0] := by rfl
@[simp] theorem unitSquarePlacement_one : unitSquarePlacement 1 = !₂[1, 0] := by rfl
@[simp] theorem unitSquarePlacement_two : unitSquarePlacement 2 = !₂[1, 1] := by rfl
@[simp] theorem unitSquarePlacement_three : unitSquarePlacement 3 = !₂[0, 1] := by rfl

theorem squareGraph_connected : squareGraph.Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have h0 : ∀ w : Fin 4, squareGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide : squareGraph.Adj 0 1)
    · exact (SimpleGraph.Adj.reachable (by decide : squareGraph.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : squareGraph.Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by decide : squareGraph.Adj 0 3)
  exact (h0 u).symm.trans (h0 v)

private theorem squareGraph_no_threeCycle (u v w : Fin 4) : ¬IsThreeCycle squareGraph u v w := by
  rw [isThreeCycle_def]; revert u v w; decide

private def squareEdgeColorAux (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2)

private def squareEdgeColor : Sym2 (Fin 4) → Bool :=
  Sym2.lift ⟨squareEdgeColorAux, by decide⟩

private theorem squareEdgeColor_eq_of_apRel {e₁ e₂ : squareGraph.edgeSet}
    (h : APRel squareGraph e₁ e₂) : squareEdgeColor e₁.1 = squareEdgeColor e₂.1 := by
  refine APRel.le_of_equiv (R := fun a b ↦ squareEdgeColor a.1 = squareEdgeColor b.1)
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ ?_ ?_ h
  · intro _ _ htri; rw [triRel_def] at htri; rcases htri with ⟨u, v, w, h3, _, _⟩
    exact (squareGraph_no_threeCycle u v w h3).elim
  · intro a b hpar; rw [parRel_def] at hpar; rcases hpar with ⟨u, v, w, z, h4, ha, hb⟩
    have hcol : ∀ u v w z : Fin 4, u ≠ w → v ≠ z → squareGraph.Adj u v → squareGraph.Adj v w →
        squareGraph.Adj w z → squareGraph.Adj z u →
        squareEdgeColor s(u, v) = squareEdgeColor s(w, z) := by decide
    have h4' := isFourCycle_def squareGraph u v w z ▸ h4
    rw [ha, hb]
    exact hcol u v w z h4'.1 h4'.2.1 h4'.2.2.1 h4'.2.2.2.1 h4'.2.2.2.2.1 h4'.2.2.2.2.2

private theorem squareGraph_ribbons_are_cuts (rib : Ribbon squareGraph) :
    IsBipartitionEdgeCut squareGraph (ribbonEdges squareGraph rib) := by
  have h01 : squareGraph.Adj 0 1 := by decide
  have h12 : squareGraph.Adj 1 2 := by decide
  have h23 : squareGraph.Adj 2 3 := by decide
  have h30 : squareGraph.Adj 3 0 := by decide
  have h4 : IsFourCycle squareGraph 0 1 2 3 := by rw [isFourCycle_def]; decide
  have hrib_23 : ribbonOfAdj squareGraph h23 = ribbonOfAdj squareGraph h01 :=
    (ribbonOfAdj_eq_iff squareGraph h23 h01).mpr
      (RibbonRel.of_par (by rw [parRel_def]; exact ⟨0, 1, 2, 3, h4, rfl, rfl⟩)).symm
  have hrib_30 : ribbonOfAdj squareGraph h30 = ribbonOfAdj squareGraph h12 :=
    (ribbonOfAdj_eq_iff squareGraph h30 h12).mpr
      (RibbonRel.of_par (by rw [parRel_def]; exact ⟨1, 2, 3, 0, h4.rot, rfl, rfl⟩)).symm
  have hrib_ne : ribbonOfAdj squareGraph h01 ≠ ribbonOfAdj squareGraph h12 := fun heq ↦
    (by decide : squareEdgeColor s((0 : Fin 4), 1) ≠ squareEdgeColor s((1 : Fin 4), 2))
      (squareEdgeColor_eq_of_apRel
        (RibbonRel.le_apRel ((ribbonOfAdj_eq_iff squareGraph h01 h12).mp heq)))
  have hcls : ∀ {x y : Fin 4} (hxy : squareGraph.Adj x y),
      (ribbonOfAdj squareGraph hxy = ribbonOfAdj squareGraph h01 ↔
        (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) ∧
      (ribbonOfAdj squareGraph hxy = ribbonOfAdj squareGraph h12 ↔
        (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3)) := by
    intro x y hxy
    rcases (squareGraph_adj x y).mp hxy with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp, by simp [hrib_ne]⟩
    · rw [ribbonOfAdj_symm squareGraph h01]; exact ⟨by simp, by simp [hrib_ne]⟩
    · exact ⟨by simp [hrib_ne.symm], by simp⟩
    · rw [ribbonOfAdj_symm squareGraph h12]; exact ⟨by simp [hrib_ne.symm], by simp⟩
    · rw [hrib_23]; exact ⟨by simp, by simp [hrib_ne]⟩
    · rw [ribbonOfAdj_symm squareGraph h23, hrib_23]; exact ⟨by simp, by simp [hrib_ne]⟩
    · rw [hrib_30]; exact ⟨by simp [hrib_ne.symm], by simp⟩
    · rw [ribbonOfAdj_symm squareGraph h30, hrib_30]; exact ⟨by simp [hrib_ne.symm], by simp⟩
  obtain ⟨⟨e, he⟩, rfl⟩ := ribbonOf_surjective squareGraph rib
  induction e using Sym2.ind with
  | _ u v =>
    have huv : squareGraph.Adj u v := squareGraph.mem_edgeSet.mp he
    rw [← ribbonOfAdj_def squareGraph huv, isBipartitionEdgeCut_def]
    by_cases hc : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
    · rw [(hcls huv).1.mpr hc]
      refine ⟨{x : Fin 4 | x = 0 ∨ x = 3}, ⟨0, Or.inl rfl⟩, ⟨1, by decide⟩, fun x y hxy ↦ ?_⟩
      rw [mem_ribbonEdges_iff]
      refine ⟨fun ⟨hxy', hr'⟩ ↦ ?_,
        fun hcut ↦ ⟨hxy, (hcls hxy).1.mpr (by revert x y hxy hcut; decide)⟩⟩
      rcases (hcls hxy').1.mp hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have hc2 : (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) := by
        have := (squareGraph_adj u v).mp huv; tauto
      rw [(hcls huv).2.mpr hc2]
      refine ⟨{x : Fin 4 | x = 0 ∨ x = 1}, ⟨0, Or.inl rfl⟩, ⟨2, by decide⟩, fun x y hxy ↦ ?_⟩
      rw [mem_ribbonEdges_iff]
      refine ⟨fun ⟨hxy', hr'⟩ ↦ ?_,
        fun hcut ↦ ⟨hxy, (hcls hxy).2.mpr (by revert x y hxy hcut; decide)⟩⟩
      rcases (hcls hxy').2.mp hr' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem squareGraph_tpComplex_simplyConnected :
    IsSimplyConnectedComplex (tpComplex squareGraph) := by
  have hconeEdge : ∀ u : Fin 4, IsComplexEdge (tpComplex squareGraph) 0 u := fun u ↦ by
    rw [isComplexEdge_tpComplex_iff]
    have hdec : ∀ x : Fin 4, x = 0 ∨ squareGraph.Adj 0 x ∨
        ∃ a b : Fin 4, (0 ≠ x ∧ a ≠ b ∧ squareGraph.Adj 0 a ∧ squareGraph.Adj a x ∧
          squareGraph.Adj x b ∧ squareGraph.Adj b 0) := by decide
    rcases hdec u with rfl | hadj | ⟨a, b, h4⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨a, b, isFourCycle_def squareGraph 0 a u b ▸ h4⟩)
  refine isSimplyConnectedComplex_of_cone (tpComplex squareGraph) 0 hconeEdge (fun u v huv ↦ ?_)
  by_cases hu0 : 0 = u
  · subst hu0; exact isComplexTriangle_of_edge_left huv
  by_cases huv_eq : u = v
  · subst huv_eq; exact isComplexTriangle_of_edge_right (hconeEdge u)
  by_cases hv0 : v = 0
  · subst hv0; exact isComplexTriangle_of_edge_outer (hconeEdge u)
  rw [isComplexTriangle_tpComplex_iff hu0 huv_eq hv0]
  have hdec : ∀ u v : Fin 4, 0 ≠ u → u ≠ v → v ≠ 0 →
      (∃ z : Fin 4, (0 ≠ v ∧ u ≠ z ∧ squareGraph.Adj 0 u ∧ squareGraph.Adj u v ∧
          squareGraph.Adj v z ∧ squareGraph.Adj z 0) ∧
        ¬squareGraph.Adj 0 v ∧ ¬squareGraph.Adj u z) ∨
      (∃ z : Fin 4, (u ≠ 0 ∧ v ≠ z ∧ squareGraph.Adj u v ∧ squareGraph.Adj v 0 ∧
          squareGraph.Adj 0 z ∧ squareGraph.Adj z u) ∧
        ¬squareGraph.Adj u 0 ∧ ¬squareGraph.Adj v z) ∨
      (∃ z : Fin 4, (v ≠ u ∧ 0 ≠ z ∧ squareGraph.Adj v 0 ∧ squareGraph.Adj 0 u ∧
          squareGraph.Adj u z ∧ squareGraph.Adj z v) ∧
        ¬squareGraph.Adj v u ∧ ¬squareGraph.Adj 0 z) := by decide
  rcases hdec u v hu0 huv_eq hv0 with ⟨z, h4⟩ | ⟨z, h4⟩ | ⟨z, h4⟩
  · exact Or.inr (Or.inl ⟨z, isInducedFourCycle_def squareGraph 0 u v z ▸
      ⟨isFourCycle_def squareGraph 0 u v z ▸ h4.1, h4.2.1, h4.2.2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨z, isInducedFourCycle_def squareGraph u v 0 z ▸
      ⟨isFourCycle_def squareGraph u v 0 z ▸ h4.1, h4.2.1, h4.2.2⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨z, isInducedFourCycle_def squareGraph v 0 u z ▸
      ⟨isFourCycle_def squareGraph v 0 u z ▸ h4.1, h4.2.1, h4.2.2⟩⟩))

theorem unitSquarePlacement_injective : Function.Injective unitSquarePlacement := by
  intro u v h; by_contra huv
  fin_cases u <;> fin_cases v <;>
    first | exact huv rfl | exact fin2_vec_ne (by norm_num) h

theorem square_unitSquare_isParallelogramPlacement :
    IsParallelogramPlacement squareGraph unitSquarePlacement := by
  refine isParallelogramPlacement_of_unique_square unitSquarePlacement_injective 0 1 2 3 ?_ ?_
  · intro u v w z; rw [isInducedFourCycle_def, isFourCycle_def]; revert u v w z; decide
  · rw [isNonDegenerateParallelogram_def]
    refine ⟨?_, ?_⟩
    · dsimp [unitSquarePlacement]; rw [sub_fin2, sub_fin2]
      exact fin2_ext (by norm_num) (by norm_num)
    · dsimp [unitSquarePlacement]; rw [sub_fin2, sub_fin2, det2_fin2]; norm_num

theorem square_unitSquare_isPFramework : IsPFramework squareGraph unitSquarePlacement := by
  rw [isPFramework_def]
  exact ⟨squareGraph_connected, square_unitSquare_isParallelogramPlacement,
    squareGraph_ribbons_are_cuts⟩

private def bracedSquareAdj (u v : Fin 4) : Bool :=
  squareAdj u v || (u == 0 && v == 2) || (u == 2 && v == 0)

/-- The 4-vertex, 5-edge braced square graph: unit square `(0, 1, 2, 3)` plus diagonal `0-2`. -/
@[nolint defsWithUnderscore]
def bracedSquareGraph : SimpleGraph (Fin 4) where
  Adj u v := bracedSquareAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private local instance instDecidableRelBracedSquareGraphAdj :
    DecidableRel bracedSquareGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (bracedSquareAdj u v = true))

theorem bracedSquareGraph_adj (u v : Fin 4) :
    bracedSquareGraph.Adj u v ↔
      squareGraph.Adj u v ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  revert u v; decide

theorem bracedSquareGraph_connected : bracedSquareGraph.Connected :=
  squareGraph_connected.mono (fun u v h ↦ (bracedSquareGraph_adj u v).mpr (Or.inl h))

theorem bracedSquare_isBracedPFramework :
    IsBracedPFramework bracedSquareGraph squareGraph unitSquarePlacement := by
  rw [isBracedPFramework_def]
  refine ⟨square_unitSquare_isPFramework,
    fun u v h ↦ (bracedSquareGraph_adj u v).mpr (Or.inl h),
    ⟨s(0, 2), bracedSquareGraph.mem_edgeSet.mpr (by decide),
      fun hm ↦ absurd (squareGraph.mem_edgeSet.mp hm) (by decide)⟩,
    ⟨s(0, 1), squareGraph.mem_edgeSet.mpr (by decide)⟩, fun u v hadj hnadj ↦ ?_⟩
  have hcases : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
    rcases (bracedSquareGraph_adj u v).mp hadj with h | h | h
    · exact (hnadj h).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 3, by rw [isFourCycle_def]; decide⟩
  · exact ⟨3, 1, by rw [isFourCycle_def]; decide⟩

theorem bracedSquare_isWalkIndependent :
    IsWalkIndependent bracedSquareGraph unitSquarePlacement := by
  refine lem_zeroSumPframework_of_parallelogramPlacement bracedSquare_isBracedPFramework ?_
  rw [isParallelogramPlacement_def]
  refine ⟨unitSquarePlacement_injective, fun u v w z h4 ↦ ?_⟩
  exfalso; rw [isInducedFourCycle_def, isFourCycle_def] at h4
  have hno : ∀ a b c d : Fin 4, ¬((a ≠ c ∧ b ≠ d ∧ bracedSquareGraph.Adj a b ∧
      bracedSquareGraph.Adj b c ∧ bracedSquareGraph.Adj c d ∧ bracedSquareGraph.Adj d a) ∧
      ¬bracedSquareGraph.Adj a c ∧ ¬bracedSquareGraph.Adj b d) := by decide
  exact hno u v w z h4

theorem bracedSquare_apClass_subsingleton : Subsingleton (APClass bracedSquareGraph) := by
  have h01 : bracedSquareGraph.Adj 0 1 := by decide
  have h12 : bracedSquareGraph.Adj 1 2 := by decide
  have h23 : bracedSquareGraph.Adj 2 3 := by decide
  have h30 : bracedSquareGraph.Adj 3 0 := by decide
  have h02 : bracedSquareGraph.Adj 0 2 := by decide
  have htri1 : IsThreeCycle bracedSquareGraph 0 1 2 := by rw [isThreeCycle_def]; decide
  have htri2 : IsThreeCycle bracedSquareGraph 0 2 3 := by rw [isThreeCycle_def]; decide
  have e01 : apClassOfAdj bracedSquareGraph h01 = apClassOfAdj bracedSquareGraph h02 :=
    (apClassOfAdj_eq_iff bracedSquareGraph h01 h02).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 1, 2, htri1, Or.inl rfl,
        Or.inr (Or.inr Sym2.eq_swap)⟩))
  have e12 : apClassOfAdj bracedSquareGraph h12 = apClassOfAdj bracedSquareGraph h02 :=
    (apClassOfAdj_eq_iff bracedSquareGraph h12 h02).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 1, 2, htri1, Or.inr (Or.inl rfl),
        Or.inr (Or.inr Sym2.eq_swap)⟩))
  have e23 : apClassOfAdj bracedSquareGraph h23 = apClassOfAdj bracedSquareGraph h02 :=
    (apClassOfAdj_eq_iff bracedSquareGraph h23 h02).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 2, 3, htri2, Or.inr (Or.inl rfl), Or.inl rfl⟩))
  have e30 : apClassOfAdj bracedSquareGraph h30 = apClassOfAdj bracedSquareGraph h02 :=
    (apClassOfAdj_eq_iff bracedSquareGraph h30 h02).mpr
      (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 2, 3, htri2, Or.inr (Or.inr rfl), Or.inl rfl⟩))
  have hall : ∀ r : APClass bracedSquareGraph, r = apClassOfAdj bracedSquareGraph h02 := by
    intro r; obtain ⟨⟨e, he⟩, rfl⟩ := apClassOf_surjective bracedSquareGraph r
    induction e using Sym2.ind with
    | _ u v =>
      have huv : bracedSquareGraph.Adj u v := bracedSquareGraph.mem_edgeSet.mp he
      rw [← apClassOfAdj_def bracedSquareGraph huv]
      have hc : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
          (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
          (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by revert u v huv; decide
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact e01
      · exact (apClassOfAdj_symm bracedSquareGraph h01).trans e01
      · exact e12
      · exact (apClassOfAdj_symm bracedSquareGraph h12).trans e12
      · exact e23
      · exact (apClassOfAdj_symm bracedSquareGraph h23).trans e23
      · exact e30
      · exact (apClassOfAdj_symm bracedSquareGraph h30).trans e30
      · rfl
      · exact apClassOfAdj_symm bracedSquareGraph h02
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

theorem bracedSquare_isRigid : IsRigid bracedSquareGraph unitSquarePlacement := by
  rw [isRigid_def]; intro hflex
  exact (not_nontrivial_iff_subsingleton.mpr bracedSquare_apClass_subsingleton)
    ((cor_Pframeworks bracedSquare_isBracedPFramework).1.mp hflex)

theorem bracedSquare_isInfinitesimallyRigid :
    EuclideanGeometry.IsInfinitesimallyRigid bracedSquareGraph unitSquarePlacement := by
  by_contra hnot
  exact (not_nontrivial_iff_subsingleton.mpr bracedSquare_apClass_subsingleton)
    ((cor_Pframeworks bracedSquare_isBracedPFramework).2.1.mp
      (isInfinitesimallyFlexible_def bracedSquareGraph unitSquarePlacement ▸ hnot))

/-- The doubly-braced unit square ($K_4$ on `Fin 4`): square `(0, 1, 2, 3)` plus both diagonals
`0-2` and `1-3`. It is simultaneously a rigid braced P-framework and a rigid TP-framework. -/
@[nolint defsWithUnderscore]
def doubleBracedSquareGraph : SimpleGraph (Fin 4) := ⊤

private local instance instDecidableRelDoubleBracedSquareGraphAdj :
    DecidableRel doubleBracedSquareGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

theorem doubleBracedSquareGraph_adj (u v : Fin 4) :
    doubleBracedSquareGraph.Adj u v ↔ u ≠ v := by rfl

theorem doubleBracedSquareGraph_connected : doubleBracedSquareGraph.Connected :=
  bracedSquareGraph_connected.mono (fun _ _ h ↦ bracedSquareGraph.ne_of_adj h)

theorem doubleBracedSquare_isBracedPFramework :
    IsBracedPFramework doubleBracedSquareGraph squareGraph unitSquarePlacement := by
  rw [isBracedPFramework_def]
  refine ⟨square_unitSquare_isPFramework, fun _ _ h ↦ squareGraph.ne_of_adj h,
    ⟨s(0, 2), doubleBracedSquareGraph.mem_edgeSet.mpr (by decide),
      fun hm ↦ absurd (squareGraph.mem_edgeSet.mp hm) (by decide)⟩,
    ⟨s(0, 1), squareGraph.mem_edgeSet.mpr (by decide)⟩, fun u v hadj hnadj ↦ ?_⟩
  have hcases : (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
    have hne : u ≠ v := hadj; revert u v hne hnadj; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 3, by rw [isFourCycle_def]; decide⟩
  · exact ⟨3, 1, by rw [isFourCycle_def]; decide⟩
  · exact ⟨2, 0, by rw [isFourCycle_def]; decide⟩
  · exact ⟨0, 2, by rw [isFourCycle_def]; decide⟩

theorem doubleBracedSquare_tpComplex_simplyConnected :
    IsSimplyConnectedComplex (tpComplex doubleBracedSquareGraph) := by
  have hconeEdge : ∀ u : Fin 4, IsComplexEdge (tpComplex doubleBracedSquareGraph) 0 u := fun u ↦ by
    rw [isComplexEdge_tpComplex_iff]
    by_cases h : (0 : Fin 4) = u
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  refine isSimplyConnectedComplex_of_cone (tpComplex doubleBracedSquareGraph) 0 hconeEdge
    (fun u v huv ↦ ?_)
  by_cases hu0 : 0 = u
  · subst hu0; exact isComplexTriangle_of_edge_left huv
  by_cases huv_eq : u = v
  · subst huv_eq; exact isComplexTriangle_of_edge_right (hconeEdge u)
  by_cases hv0 : v = 0
  · subst hv0; exact isComplexTriangle_of_edge_outer (hconeEdge u)
  rw [isComplexTriangle_tpComplex_iff hu0 huv_eq hv0]
  exact Or.inl (isThreeCycle_def doubleBracedSquareGraph 0 u v ▸ ⟨hu0, huv_eq, hv0⟩)

theorem doubleBracedSquare_isTPFramework :
    IsTPFramework doubleBracedSquareGraph unitSquarePlacement := by
  rw [isTPFramework_def]
  refine ⟨?_, fun u v w h3 ↦ ?_, doubleBracedSquare_tpComplex_simplyConnected⟩
  · rw [isParallelogramPlacement_def]
    refine ⟨unitSquarePlacement_injective, fun u v w z h4 ↦ ?_⟩
    rw [isInducedFourCycle_def, isFourCycle_def] at h4
    exact (h4.2.1 h4.1.1).elim
  · rw [isThreeCycle_def] at h3; rw [isNonDegenerateTriangle_def]
    have h1 : u ≠ v := h3.1; have h2 : v ≠ w := h3.2.1; have h3' : w ≠ u := h3.2.2
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact (h1 rfl).elim | exact (h2 rfl).elim | exact (h3' rfl).elim |
        (dsimp [unitSquarePlacement]; rw [sub_fin2, sub_fin2, det2_fin2]; norm_num)

theorem doubleBracedSquare_isWalkIndependent :
    IsWalkIndependent doubleBracedSquareGraph unitSquarePlacement :=
  lem_zeroSumAPclass doubleBracedSquare_isTPFramework

theorem doubleBracedSquare_apClass_subsingleton :
    Subsingleton (APClass doubleBracedSquareGraph) := by
  have h01 : doubleBracedSquareGraph.Adj 0 1 := by decide
  have hall : ∀ r : APClass doubleBracedSquareGraph,
      r = apClassOfAdj doubleBracedSquareGraph h01 := by
    intro r; obtain ⟨⟨e, he⟩, rfl⟩ := apClassOf_surjective doubleBracedSquareGraph r
    induction e using Sym2.ind with
    | _ u v =>
      have huv : doubleBracedSquareGraph.Adj u v := doubleBracedSquareGraph.mem_edgeSet.mp he
      rw [← apClassOfAdj_def doubleBracedSquareGraph huv]
      by_cases h0u : u = 0
      · subst h0u
        by_cases h1v : v = 1
        · subst h1v; rfl
        · exact (apClassOfAdj_eq_iff doubleBracedSquareGraph huv h01).mpr
            (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 1, v,
              isThreeCycle_def doubleBracedSquareGraph 0 1 v ▸
                ⟨by decide, fun h ↦ h1v h.symm, Ne.symm huv⟩,
              Or.inr (Or.inr Sym2.eq_swap), Or.inl rfl⟩))
      · by_cases h0v : v = 0
        · subst h0v
          by_cases h1u : u = 1
          · subst h1u; exact apClassOfAdj_symm doubleBracedSquareGraph h01
          · exact (apClassOfAdj_eq_iff doubleBracedSquareGraph huv h01).mpr
              (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 1, u,
                isThreeCycle_def doubleBracedSquareGraph 0 1 u ▸
                  ⟨by decide, fun h ↦ h1u h.symm, huv⟩,
                Or.inr (Or.inr rfl), Or.inl rfl⟩))
        · have h0u_adj : doubleBracedSquareGraph.Adj 0 u := Ne.symm h0u
          have hstep1 : apClassOfAdj doubleBracedSquareGraph huv =
              apClassOfAdj doubleBracedSquareGraph h0u_adj :=
            (apClassOfAdj_eq_iff doubleBracedSquareGraph huv h0u_adj).mpr
              (APRel.of_tri (by rw [triRel_def]; exact ⟨0, u, v,
                isThreeCycle_def doubleBracedSquareGraph 0 u v ▸ ⟨h0u_adj, huv, h0v⟩,
                Or.inr (Or.inl rfl), Or.inl rfl⟩))
          rw [hstep1]
          by_cases h1u : u = 1
          · subst h1u; rfl
          · exact (apClassOfAdj_eq_iff doubleBracedSquareGraph h0u_adj h01).mpr
              (APRel.of_tri (by rw [triRel_def]; exact ⟨0, 1, u,
                isThreeCycle_def doubleBracedSquareGraph 0 1 u ▸
                  ⟨by decide, fun h ↦ h1u h.symm, h0u⟩,
                Or.inr (Or.inr Sym2.eq_swap), Or.inl rfl⟩))
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

theorem doubleBracedSquare_isRigid :
    IsRigid doubleBracedSquareGraph unitSquarePlacement := by
  rw [isRigid_def]; intro hflex
  exact (not_nontrivial_iff_subsingleton.mpr doubleBracedSquare_apClass_subsingleton)
    ((thm_main doubleBracedSquareGraph_connected doubleBracedSquare_isWalkIndependent).1.mp hflex)

theorem doubleBracedSquare_isInfinitesimallyRigid :
    EuclideanGeometry.IsInfinitesimallyRigid doubleBracedSquareGraph unitSquarePlacement := by
  by_contra hnot
  exact (not_nontrivial_iff_subsingleton.mpr doubleBracedSquare_apClass_subsingleton)
    (((thm_main doubleBracedSquareGraph_connected doubleBracedSquare_isWalkIndependent).2.1
      (isTPFramework_def doubleBracedSquareGraph unitSquarePlacement ▸
        doubleBracedSquare_isTPFramework).2.1).1.mp
      (isInfinitesimallyFlexible_def doubleBracedSquareGraph unitSquarePlacement ▸ hnot))

/-! ### Witnesses 3 & 4: $\mathcal{C}_2$-Symmetric Flexible vs $\mathcal{C}_4$-Symmetric Rigid -/

section CenteredSquareSymmetricWitness

/-- The centered 4-cycle graph (same underlying graph as `squareGraph`). -/
@[nolint defsWithUnderscore]
abbrev centeredSquareGraph : SimpleGraph (Fin 4) := squareGraph

/-- Centered diamond placement of `centeredSquareGraph`: `0 ↦ (1, 0)`, `1 ↦ (0, 1)`,
`2 ↦ (-1, 0)`, `3 ↦ (0, -1)`. -/
@[nolint defsWithUnderscore]
def centeredSquarePlacement : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => !₂[1, 0]
  | ⟨1, _⟩ => !₂[0, 1]
  | ⟨2, _⟩ => !₂[-1, 0]
  | ⟨3, _⟩ => !₂[0, -1]

@[simp] theorem centeredSquarePlacement_zero : centeredSquarePlacement 0 = !₂[1, 0] := by rfl
@[simp] theorem centeredSquarePlacement_one : centeredSquarePlacement 1 = !₂[0, 1] := by rfl
@[simp] theorem centeredSquarePlacement_two : centeredSquarePlacement 2 = !₂[-1, 0] := by rfl
@[simp] theorem centeredSquarePlacement_three : centeredSquarePlacement 3 = !₂[0, -1] := by rfl

theorem centeredSquareGraph_connected : centeredSquareGraph.Connected := squareGraph_connected

theorem centeredSquarePlacement_injective : Function.Injective centeredSquarePlacement := by
  intro u v h; by_contra huv
  fin_cases u <;> fin_cases v <;>
    first | exact huv rfl | exact fin2_vec_ne (by norm_num) h

theorem centeredSquare_isParallelogramPlacement :
    IsParallelogramPlacement centeredSquareGraph centeredSquarePlacement := by
  refine isParallelogramPlacement_of_unique_square centeredSquarePlacement_injective 0 1 2 3 ?_ ?_
  · intro u v w z; rw [isInducedFourCycle_def, isFourCycle_def]; revert u v w z; decide
  · rw [isNonDegenerateParallelogram_def]
    refine ⟨?_, ?_⟩
    · dsimp [centeredSquarePlacement]; rw [sub_fin2, sub_fin2]
      exact fin2_ext (by norm_num) (by norm_num)
    · dsimp [centeredSquarePlacement]; rw [sub_fin2, sub_fin2, det2_fin2]; norm_num

theorem centeredSquare_isPFramework :
    IsPFramework centeredSquareGraph centeredSquarePlacement := by
  rw [isPFramework_def]
  exact ⟨centeredSquareGraph_connected, centeredSquare_isParallelogramPlacement,
    squareGraph_ribbons_are_cuts⟩

theorem centeredSquare_isTPFramework :
    IsTPFramework centeredSquareGraph centeredSquarePlacement := by
  rw [isTPFramework_def]
  exact ⟨centeredSquare_isParallelogramPlacement,
    fun u v w h3 ↦ (squareGraph_no_threeCycle u v w h3).elim,
    squareGraph_tpComplex_simplyConnected⟩

theorem centeredSquare_isWalkIndependent :
    IsWalkIndependent centeredSquareGraph centeredSquarePlacement :=
  lem_zeroSumAPclass centeredSquare_isTPFramework

/-- Half-turn ($\mathcal{C}_2$) rotational symmetry $\omega(i) = i + 2$ on `centeredSquareGraph`. -/
@[nolint defsWithUnderscore]
def centeredSquareC2Sym : CnSymmetry centeredSquareGraph 2 where
  hn := le_rfl
  ω :=
    { toFun := fun i ↦ i + 2
      invFun := fun i ↦ i + 2
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by intro a b; revert a b; decide }
  pow_n := by decide
  order_exact := by
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    exact ⟨0, by decide⟩
  partially_invariant_imp_invariant := by
    intro v k hk1 hk2 hfix
    have hk : k = 1 := by omega
    subst hk
    exact hfix
  invariant_indep := by intro u _ hu; exfalso; revert u hu; decide

theorem centeredSquare_C2_isCnSymmetricFramework :
    IsCnSymmetricFramework centeredSquareC2Sym centeredSquarePlacement := by
  rw [isCnSymmetricFramework_def]
  have hrot : ∀ x : EuclideanSpace ℝ (Fin 2), rotCn 2 x = !₂[-x 0, -x 1] := fun x ↦ by
    apply fin2_ext <;>
      rw [rotCn_def, show (2 : ℝ) * Real.pi / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring] <;>
      simp [Real.cos_pi, Real.sin_pi]
  intro v; rw [hrot]
  fin_cases v <;> apply fin2_ext <;> simp [centeredSquareC2Sym, centeredSquarePlacement]

theorem centeredSquare_C2_cnAPClass_nontrivial :
    Nontrivial (CnAPClass centeredSquareC2Sym) := by
  have hcol_rel : ∀ {e₁ e₂ : centeredSquareGraph.edgeSet},
      CnAPRel centeredSquareC2Sym e₁ e₂ → squareEdgeColor e₁.1 = squareEdgeColor e₂.1 := by
    intro e₁ e₂ hrel
    refine CnAPRel.le_of_equiv (R := fun a b ↦ squareEdgeColor a.1 = squareEdgeColor b.1)
      ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩ ?_ ?_ ?_ hrel
    · intro _ _ htri; rw [triRel_def] at htri; rcases htri with ⟨u, v, w, h3, _, _⟩
      exact (squareGraph_no_threeCycle u v w h3).elim
    · intro a b hpar; exact squareEdgeColor_eq_of_apRel (APRel.of_par hpar)
    · intro e; rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rw [centeredSquareC2Sym.actEdge_mk (centeredSquareGraph.mem_edgeSet.mp he)]
        change squareEdgeColor s(u, v) = squareEdgeColor s(u + 2, v + 2)
        revert u v; decide
  have h01 : centeredSquareGraph.Adj 0 1 := by decide
  have h12 : centeredSquareGraph.Adj 1 2 := by decide
  refine ⟨⟨cnAPClassOfAdj centeredSquareC2Sym h01, cnAPClassOfAdj centeredSquareC2Sym h12,
    fun heq ↦ ?_⟩⟩
  rw [cnAPClassOfAdj_def, cnAPClassOfAdj_def, cnAPClassOf_eq_iff] at heq
  exact (by decide : squareEdgeColor s((0 : Fin 4), 1) ≠ squareEdgeColor s((1 : Fin 4), 2))
    (hcol_rel heq)

theorem centeredSquare_C2_isCnSymmetricFlexible :
    IsCnSymmetricFlexible centeredSquareC2Sym centeredSquarePlacement :=
  prop_twoCnAPclassesImplyCnFlex centeredSquareC2Sym centeredSquareGraph_connected
    centeredSquare_C2_isCnSymmetricFramework centeredSquare_isWalkIndependent
    centeredSquare_C2_cnAPClass_nontrivial

theorem centeredSquare_C2_isCnSymmetricInfFlexible :
    IsCnSymmetricInfFlexible centeredSquareC2Sym centeredSquarePlacement :=
  prop_twoCnAPclassesImplyCnInfFlex centeredSquareC2Sym centeredSquareGraph_connected
    centeredSquare_C2_isCnSymmetricFramework centeredSquare_isWalkIndependent
    centeredSquare_C2_cnAPClass_nontrivial

theorem centeredSquare_isFlexible :
    IsFlexible centeredSquareGraph centeredSquarePlacement := by
  rcases (isCnSymmetricFlexible_def centeredSquareC2Sym centeredSquarePlacement ▸
    centeredSquare_C2_isCnSymmetricFlexible) with ⟨f, hnt, _⟩
  exact isFlexible_def centeredSquareGraph centeredSquarePlacement ▸ ⟨f, hnt⟩

/-- Quarter-turn ($\mathcal{C}_4$) rotational symmetry $\omega(i) = i + 1$ on
`centeredSquareGraph`. -/
@[nolint defsWithUnderscore]
def centeredSquareC4Sym : CnSymmetry centeredSquareGraph 4 where
  hn := by decide
  ω :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i + 3
      left_inv := by decide
      right_inv := by decide
      map_rel_iff' := by intro a b; revert a b; decide }
  pow_n := by decide
  order_exact := by
    intro k hk1 hk2; refine ⟨0, ?_⟩
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  partially_invariant_imp_invariant := by
    intro v k hk1 hk2 hfix; exfalso
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> revert v hfix <;> decide
  invariant_indep := by intro u _ hu; exfalso; revert u hu; decide

theorem centeredSquare_C4_isCnSymmetricFramework :
    IsCnSymmetricFramework centeredSquareC4Sym centeredSquarePlacement := by
  rw [isCnSymmetricFramework_def]
  have hrot : ∀ x : EuclideanSpace ℝ (Fin 2), rotCn 4 x = !₂[-x 1, x 0] := fun x ↦ by
    apply fin2_ext <;>
      rw [rotCn_def, show (2 : ℝ) * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring] <;>
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  intro v; rw [hrot]
  fin_cases v <;> apply fin2_ext <;> simp [centeredSquareC4Sym, centeredSquarePlacement]

theorem centeredSquare_C4_cnAPClass_subsingleton :
    Subsingleton (CnAPClass centeredSquareC4Sym) := by
  have h01 : centeredSquareGraph.Adj 0 1 := by decide
  have h12 : centeredSquareGraph.Adj 1 2 := by decide
  have h23 : centeredSquareGraph.Adj 2 3 := by decide
  have h30 : centeredSquareGraph.Adj 3 0 := by decide
  have e12 : cnAPClassOfAdj centeredSquareC4Sym h12 = cnAPClassOfAdj centeredSquareC4Sym h01 :=
    cnAPClassOfAdj_omega centeredSquareC4Sym h01
  have e23 : cnAPClassOfAdj centeredSquareC4Sym h23 = cnAPClassOfAdj centeredSquareC4Sym h01 :=
    (cnAPClassOfAdj_omega centeredSquareC4Sym h12).trans e12
  have e30 : cnAPClassOfAdj centeredSquareC4Sym h30 = cnAPClassOfAdj centeredSquareC4Sym h01 :=
    (cnAPClassOfAdj_omega centeredSquareC4Sym h23).trans e23
  have hall : ∀ c : CnAPClass centeredSquareC4Sym, c = cnAPClassOfAdj centeredSquareC4Sym h01 := by
    intro c; obtain ⟨⟨e, he⟩, rfl⟩ := cnAPClassOf_surjective centeredSquareC4Sym c
    induction e using Sym2.ind with
    | _ u v =>
      have huv : centeredSquareGraph.Adj u v := centeredSquareGraph.mem_edgeSet.mp he
      rw [← cnAPClassOfAdj_def centeredSquareC4Sym huv]
      rcases (squareGraph_adj u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact cnAPClassOfAdj_symm centeredSquareC4Sym h01
      · exact e12
      · exact (cnAPClassOfAdj_symm centeredSquareC4Sym h12).trans e12
      · exact e23
      · exact (cnAPClassOfAdj_symm centeredSquareC4Sym h23).trans e23
      · exact e30
      · exact (cnAPClassOfAdj_symm centeredSquareC4Sym h30).trans e30
  exact ⟨fun a b ↦ (hall a).trans (hall b).symm⟩

theorem centeredSquare_C4_isCnSymmetricRigid :
    IsCnSymmetricRigid centeredSquareC4Sym centeredSquarePlacement := by
  rw [isCnSymmetricRigid_def]; intro hflex
  exact (not_nontrivial_iff_subsingleton.mpr centeredSquare_C4_cnAPClass_subsingleton)
    (prop_CnFlexImpliesTwoCnAPclasses centeredSquareC4Sym centeredSquareGraph_connected hflex
      (isParallelogramPlacement_def centeredSquareGraph centeredSquarePlacement ▸
        centeredSquare_isParallelogramPlacement).2)

theorem centeredSquare_C4_not_isCnSymmetricInfFlexible :
    ¬IsCnSymmetricInfFlexible centeredSquareC4Sym centeredSquarePlacement := by
  intro hinf
  exact (not_nontrivial_iff_subsingleton.mpr centeredSquare_C4_cnAPClass_subsingleton)
    (prop_CnInfFlexImpliesTwoCnAPclasses centeredSquareC4Sym centeredSquareGraph_connected
      centeredSquare_isParallelogramPlacement.isPlacement centeredSquare_C4_isCnSymmetricFramework
      hinf (isParallelogramPlacement_def centeredSquareGraph centeredSquarePlacement ▸
        centeredSquare_isParallelogramPlacement).2
      (fun u v w h3 ↦ (squareGraph_no_threeCycle u v w h3).elim))

end CenteredSquareSymmetricWitness

end Papers.arxiv_2305_01570
