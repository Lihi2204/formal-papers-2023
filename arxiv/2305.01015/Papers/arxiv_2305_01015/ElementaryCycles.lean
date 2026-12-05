module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
public import Papers.arxiv_2305_01015.DiscreteTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Elementary Cycles and Cycle-Collision Equivalence (Lemma 5)

This module formalizes Section 3.2 (`\label{lem:cycles}`, lines 352–381) of `arXiv:2305.01015`:

* Dual unit-square cells `GridCell`, left/right incident cells `leftCell` / `rightCell`,
  separating edge `dualSepEdge`, dual adjacency `Shape.dualAdj`, bounded faces `IsBoundedFace`,
  and elementary cycles `IsElementaryCycle` (simple cycles tracing the boundary of a bounded face).
* Exact vertical-ray integer winding number `walkWinding` and discrete Green's/Stokes' theorem
  decomposing any closed walk's coupling displacement over bounded faces.
* Eulerian simple-cycle decomposition of every bounded face boundary.
* `lemma5_elementary_cycles`: elementary cycles cannot cause a cycle collision iff no cycle
  (and hence no continuous or discrete schedule) can cause a cycle collision.
-/

namespace Papers.arxiv_2305_01015

public section

/-! ### Dual unit-square grid, bounded faces, and elementary cycles -/

/-- A unit square `[x, x + 1] × [y, y + 1]` in the dual of the integer grid `ℤ²`, indexed by its
bottom-left corner `(x, y)`. -/
abbrev GridCell : Type := GridPos

/-- The unit square immediately to the left of an oriented unit grid step `a → b`. -/
@[expose] def leftCell (a b : GridPos) : GridCell :=
  if b.1 = a.1 + 1 then (a.1, a.2)
  else if a.1 = b.1 + 1 then (b.1, b.2 - 1)
  else if b.2 = a.2 + 1 then (a.1 - 1, a.2)
  else (b.1, b.2)

/-- The unit square immediately to the right of an oriented unit grid step `a → b`. -/
@[expose] def rightCell (a b : GridPos) : GridCell := leftCell b a

/-- The oriented unit grid edge separating two adjacent dual cells `c₁` (on the left) and `c₂`
(on the right). -/
@[expose] def dualSepEdge (c₁ c₂ : GridCell) : GridPos × GridPos :=
  if c₂.2 + 1 = c₁.2 then ((c₁.1, c₁.2), (c₁.1 + 1, c₁.2))
  else if c₂.1 = c₁.1 + 1 then ((c₁.1 + 1, c₁.2), (c₁.1 + 1, c₁.2 + 1))
  else if c₂.2 = c₁.2 + 1 then ((c₁.1 + 1, c₁.2 + 1), (c₁.1, c₁.2 + 1))
  else ((c₁.1, c₁.2 + 1), (c₁.1, c₁.2))

private theorem leftCell_rightCell_adj {a b : GridPos} (h : GridAdj a b) :
    GridAdj (leftCell a b) (rightCell a b) ∧
    dualSepEdge (leftCell a b) (rightCell a b) = (a, b) := by
  rcases a with ⟨ax, ay⟩
  rcases b with ⟨bx, by'⟩
  rcases gridAdj_cases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hbx : bx = ax + 1 := by dsimp only at hx; omega
    have hby : by' = ay := by dsimp only at hy; omega
    rw [hbx, hby]
    have hl : leftCell (ax, ay) (ax + 1, ay) = (ax, ay) := by
      unfold leftCell; dsimp only; split_ifs <;> first | omega | rfl
    have hr : rightCell (ax, ay) (ax + 1, ay) = (ax, ay - 1) := by
      unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    rw [hl, hr]
    refine ⟨by rw [gridAdj_iff]; dsimp only; omega, ?_⟩
    unfold dualSepEdge; dsimp only
    split_ifs <;> first | omega | rfl
  · have hax : ax = bx + 1 := by dsimp only at hx; omega
    have hay : ay = by' := by dsimp only at hy; omega
    rw [hax, hay]
    have hl : leftCell (bx + 1, by') (bx, by') = (bx, by' - 1) := by
      unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    have hr : rightCell (bx + 1, by') (bx, by') = (bx, by') := by
      unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    rw [hl, hr]
    refine ⟨by rw [gridAdj_iff]; dsimp only; omega, ?_⟩
    unfold dualSepEdge; dsimp only
    split_ifs <;> first
      | omega
      | (refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (first | rfl | (dsimp only; omega)))
  · have hbx : bx = ax := by dsimp only at hx; omega
    have hby : by' = ay + 1 := by dsimp only at hy; omega
    rw [hbx, hby]
    have hl : leftCell (ax, ay) (ax, ay + 1) = (ax - 1, ay) := by
      unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    have hr : rightCell (ax, ay) (ax, ay + 1) = (ax, ay) := by
      unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    rw [hl, hr]
    refine ⟨by rw [gridAdj_iff]; dsimp only; omega, ?_⟩
    unfold dualSepEdge; dsimp only
    split_ifs <;> first
      | omega
      | (refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> (first | rfl | (dsimp only; omega)))
  · have hax : ax = bx := by dsimp only at hx; omega
    have hay : ay = by' + 1 := by dsimp only at hy; omega
    rw [hax, hay]
    have hl : leftCell (bx, by' + 1) (bx, by') = (bx, by') := by
      unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    have hr : rightCell (bx, by' + 1) (bx, by') = (bx - 1, by') := by
      unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)
    rw [hl, hr]
    refine ⟨by rw [gridAdj_iff]; dsimp only; omega, ?_⟩
    unfold dualSepEdge; dsimp only
    split_ifs <;> first | omega | rfl

private theorem dualSepEdge_symm {c₁ c₂ : GridCell} (h : GridAdj c₁ c₂) :
    dualSepEdge c₂ c₁ = ((dualSepEdge c₁ c₂).2, (dualSepEdge c₁ c₂).1) ∧
    GridAdj (dualSepEdge c₁ c₂).1 (dualSepEdge c₁ c₂).2 ∧
    leftCell (dualSepEdge c₁ c₂).1 (dualSepEdge c₁ c₂).2 = c₁ ∧
    rightCell (dualSepEdge c₁ c₂).1 (dualSepEdge c₁ c₂).2 = c₂ := by
  rcases c₁ with ⟨x1, y1⟩
  rcases c₂ with ⟨x2, y2⟩
  rcases gridAdj_cases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx2 : x2 = x1 + 1 := by dsimp only at hx; omega
    have hy2 : y2 = y1 := by dsimp only at hy; omega
    rw [hx2, hy2]
    have h1 : dualSepEdge (x1, y1) (x1 + 1, y1) = ((x1 + 1, y1), (x1 + 1, y1 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have h1' : dualSepEdge (x1 + 1, y1) (x1, y1) = ((x1 + 1, y1 + 1), (x1 + 1, y1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    rw [h1, h1']; dsimp only
    exact ⟨rfl, by rw [gridAdj_iff]; dsimp only; omega,
      by unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega),
      by unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)⟩
  · have hx1 : x1 = x2 + 1 := by dsimp only at hx; omega
    have hy1 : y1 = y2 := by dsimp only at hy; omega
    rw [hx1, hy1]
    have h2 : dualSepEdge (x2 + 1, y2) (x2, y2) = ((x2 + 1, y2 + 1), (x2 + 1, y2)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have h2' : dualSepEdge (x2, y2) (x2 + 1, y2) = ((x2 + 1, y2), (x2 + 1, y2 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    rw [h2, h2']; dsimp only
    exact ⟨rfl, by rw [gridAdj_iff]; dsimp only; omega,
      by unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega),
      by unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)⟩
  · have hx2 : x2 = x1 := by dsimp only at hx; omega
    have hy2 : y2 = y1 + 1 := by dsimp only at hy; omega
    rw [hx2, hy2]
    have h3 : dualSepEdge (x1, y1) (x1, y1 + 1) = ((x1 + 1, y1 + 1), (x1, y1 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have h3' : dualSepEdge (x1, y1 + 1) (x1, y1) = ((x1, y1 + 1), (x1 + 1, y1 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    rw [h3, h3']; dsimp only
    exact ⟨rfl, by rw [gridAdj_iff]; dsimp only; omega,
      by unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega),
      by unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)⟩
  · have hx1 : x1 = x2 := by dsimp only at hx; omega
    have hy1 : y1 = y2 + 1 := by dsimp only at hy; omega
    rw [hx1, hy1]
    have h4 : dualSepEdge (x2, y2 + 1) (x2, y2) = ((x2, y2 + 1), (x2 + 1, y2 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have h4' : dualSepEdge (x2, y2) (x2, y2 + 1) = ((x2 + 1, y2 + 1), (x2, y2 + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    rw [h4, h4']; dsimp only
    exact ⟨rfl, by rw [gridAdj_iff]; dsimp only; omega,
      by unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega),
      by unfold rightCell; unfold leftCell; dsimp only; split_ifs <;>
        first | omega | exact Prod.ext (by omega) (by omega)⟩

/-- Whether the grid shape `S` contains a graph edge between grid positions `p` and `q`. -/
@[expose] def Shape.hasGridEdge (S : Shape) (p q : GridPos) : Prop :=
  ∃ u v : Fin S.n, S.adj.Adj u v ∧ S.pos u = p ∧ S.pos v = q

private theorem Shape.hasGridEdge_symm {S : Shape} {p q : GridPos} (h : S.hasGridEdge p q) :
    S.hasGridEdge q p := by
  rcases h with ⟨u, v, huv, hp, hq⟩
  exact ⟨v, u, huv.symm, hq, hp⟩

/-- Dual adjacency between unit squares of `ℤ²`: two adjacent unit squares are dual-adjacent iff
their shared grid edge does not belong to `S`. -/
@[expose] def Shape.dualAdj (S : Shape) (c₁ c₂ : GridCell) : Prop :=
  GridAdj c₁ c₂ ∧ ¬ S.hasGridEdge (dualSepEdge c₁ c₂).1 (dualSepEdge c₁ c₂).2

private theorem Shape.dualAdj_symm {S : Shape} {c₁ c₂ : GridCell} (h : S.dualAdj c₁ c₂) :
    S.dualAdj c₂ c₁ := by
  have hsep := dualSepEdge_symm h.1
  have hg := h.1
  refine ⟨by rw [gridAdj_iff] at hg ⊢; omega, fun he => h.2 ?_⟩
  rw [hsep.1] at he
  exact S.hasGridEdge_symm he

/-- A bounded face of the planar grid embedding of `S`: a finite nonempty `dualAdj`-closed and
`dualAdj`-connected set of unit squares. -/
@[expose] def IsBoundedFace (S : Shape) (F : Finset GridCell) : Prop :=
  F.Nonempty ∧
  (∀ c₁ ∈ F, ∀ c₂, S.dualAdj c₁ c₂ → c₂ ∈ F) ∧
  (∀ c₁ ∈ F, ∀ c₂ ∈ F,
    Relation.ReflTransGen (fun a b => a ∈ F ∧ b ∈ F ∧ S.dualAdj a b) c₁ c₂)

/-- An oriented edge `(u, v)` of `S` lies on the counterclockwise boundary `∂F` of a bounded face
`F` iff `F` lies on its left and `¬ F` lies on its right. -/
@[expose] def IsFaceBdryEdge (S : Shape) (F : Finset GridCell) (u v : Fin S.n) : Prop :=
  S.adj.Adj u v ∧ leftCell (S.pos u) (S.pos v) ∈ F ∧ rightCell (S.pos u) (S.pos v) ∉ F

/-- An **elementary cycle** of a connected grid shape `S` (`arXiv:2305.01015`, Section 3.2,
line 352): a simple cycle of `S` tracing a boundary component of a bounded face `F` of `S`
(oriented either counterclockwise or clockwise around `F`). -/
@[expose] def IsElementaryCycle (S : Shape) {u : Fin S.n} (p : S.adj.Walk u u) : Prop :=
  p.IsCycle ∧ ∃ F : Finset GridCell, IsBoundedFace S F ∧
    ((∀ e ∈ walkEdges p, IsFaceBdryEdge S F e.1 e.2) ∨
     (∀ e ∈ walkEdges p.reverse, IsFaceBdryEdge S F e.1 e.2))

/-! ### Exact vertical-ray winding number and discrete Green's/Stokes' theorem -/

/-- Contribution of a single directed unit step `a → b` to the vertical-ray winding number around
unit square `q`. -/
@[expose] def stepWinding (a b q : GridPos) : ℤ :=
  if a.2 = b.2 ∧ min a.1 b.1 = q.1 ∧ q.2 < a.2 then a.1 - b.1 else 0

/-- Exact vertical-ray integer winding number of a walk `p` in `S` around unit square `q`. -/
@[expose] def walkWinding {S : Shape} : ∀ {u v : Fin S.n}, S.adj.Walk u v → GridCell → ℤ
  | _, _, .nil, _ => 0
  | u, _, .cons (v := w) _ rest, q => stepWinding (S.pos u) (S.pos w) q + walkWinding rest q

private def stepSignedCount (p₁ p₂ a b : GridPos) : ℤ :=
  if a = p₁ ∧ b = p₂ then 1 else if a = p₂ ∧ b = p₁ then -1 else 0

private def walkSignedCount {S : Shape} (p₁ p₂ : GridPos) :
    ∀ {u v : Fin S.n}, S.adj.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ rest =>
    stepSignedCount p₁ p₂ (S.pos u) (S.pos w) + walkSignedCount p₁ p₂ rest

private theorem step_horiz_jump {a b : GridPos} (h : GridAdj a b) (x y : ℤ) :
    stepWinding a b (x, y) - stepWinding a b (x, y - 1) =
      stepSignedCount (x, y) (x + 1, y) a b := by
  rcases gridAdj_cases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    unfold stepWinding stepSignedCount <;>
    split_ifs <;> simp only [Prod.ext_iff] at * <;> omega

private theorem walkWinding_horiz_jump {S : Shape} {u v : Fin S.n} (p : S.adj.Walk u v)
    (x y : ℤ) :
    walkWinding p (x, y) - walkWinding p (x, y - 1) = walkSignedCount (x, y) (x + 1, y) p := by
  induction p with
  | nil => simp [walkWinding, walkSignedCount]
  | @cons a b d hab rest ih =>
    simp only [walkWinding, walkSignedCount]
    have hstep := step_horiz_jump (S.adj_grid hab) x y
    omega

private def vertRayPot (x y : ℤ) (p : GridPos) : ℤ :=
  if p.1 = x ∧ y < p.2 then 1 else 0

private theorem step_vert_jump {a b : GridPos} (h : GridAdj a b) (x y : ℤ) :
    stepWinding a b (x - 1, y) - stepWinding a b (x, y) -
      stepSignedCount (x, y) (x, y + 1) a b = vertRayPot x y a - vertRayPot x y b := by
  rcases gridAdj_cases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
    unfold stepWinding stepSignedCount vertRayPot <;>
    split_ifs <;> simp only [Prod.ext_iff] at * <;> omega

private theorem walkWinding_vert_jump_aux {S : Shape} {u v : Fin S.n} (p : S.adj.Walk u v)
    (x y : ℤ) :
    walkWinding p (x - 1, y) - walkWinding p (x, y) - walkSignedCount (x, y) (x, y + 1) p =
      vertRayPot x y (S.pos u) - vertRayPot x y (S.pos v) := by
  induction p with
  | nil => simp [walkWinding, walkSignedCount]
  | @cons a b d hab rest ih =>
    simp only [walkWinding, walkSignedCount]
    have hstep := step_vert_jump (S.adj_grid hab) x y
    omega

private theorem walkWinding_vert_jump {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u) (x y : ℤ) :
    walkWinding p (x - 1, y) - walkWinding p (x, y) = walkSignedCount (x, y) (x, y + 1) p := by
  have h := walkWinding_vert_jump_aux p x y
  omega

private def halfPlanePot (x : ℤ) (p : GridPos) : ℤ :=
  if p.1 ≤ x then 0 else 1

private theorem step_halfPlane {a b : GridPos} (h : GridAdj a b) (x y : ℤ)
    (hy : y < a.2) :
    stepWinding a b (x, y) = halfPlanePot x a - halfPlanePot x b := by
  rcases gridAdj_cases h with ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ | ⟨hx, hy'⟩ <;>
    unfold stepWinding halfPlanePot <;>
    split_ifs <;> omega

private theorem walkWinding_eq_zero_of_lt_all_y {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u)
    (x y : ℤ) (hy : ∀ v : Fin S.n, y < (S.pos v).2) :
    walkWinding p (x, y) = 0 := by
  have haux : ∀ {a b : Fin S.n} (w : S.adj.Walk a b),
      walkWinding w (x, y) = halfPlanePot x (S.pos a) - halfPlanePot x (S.pos b) := by
    intro a b w
    induction w with
    | nil => simp [walkWinding]
    | @cons a' b' d hab rest ih =>
      simp only [walkWinding, step_halfPlane (S.adj_grid hab) x y (hy a'), ih]
      omega
  have := haux p
  omega

private theorem walkWinding_eq_zero_of_out {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u)
    (xMin xMax yMin yMax : ℤ)
    (hbd : ∀ v : Fin S.n, xMin ≤ (S.pos v).1 ∧ (S.pos v).1 ≤ xMax ∧
      yMin ≤ (S.pos v).2 ∧ (S.pos v).2 ≤ yMax)
    (q : GridCell) (hout : q.1 < xMin ∨ xMax ≤ q.1 ∨ q.2 < yMin ∨ yMax ≤ q.2) :
    walkWinding p q = 0 := by
  rcases q with ⟨x, y⟩
  dsimp only at hout
  rcases hout with hxlo | hxhi | hylo | hyhi
  · have hzero : ∀ {a b : Fin S.n} (w : S.adj.Walk a b), walkWinding w (x, y) = 0 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons a' b' _ _ rest ih =>
        have ha := (hbd a').1; have hb := (hbd b').1
        simp only [walkWinding, stepWinding, ih, add_zero]
        split_ifs <;> omega
    exact hzero p
  · have hzero : ∀ {a b : Fin S.n} (w : S.adj.Walk a b), walkWinding w (x, y) = 0 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons a' b' _ hab rest ih =>
        have ha := (hbd a').2.1; have hb := (hbd b').2.1
        have hga := S.adj_grid hab
        rw [gridAdj_iff] at hga
        simp only [walkWinding, stepWinding, ih, add_zero]
        split_ifs <;> omega
    exact hzero p
  · exact walkWinding_eq_zero_of_lt_all_y p x y fun v => by have := (hbd v).2.2.1; omega
  · have hzero : ∀ {a b : Fin S.n} (w : S.adj.Walk a b), walkWinding w (x, y) = 0 := by
      intro a b w
      induction w with
      | nil => rfl
      | @cons a' b' _ _ rest ih =>
        have ha := (hbd a').2.2.2
        simp only [walkWinding, stepWinding, ih, add_zero]
        split_ifs <;> omega
    exact hzero p

private theorem walkSignedCount_eq_zero_of_not_edge {S : Shape} {u v : Fin S.n}
    (p : S.adj.Walk u v) {p₁ p₂ : GridPos} (hnot : ¬ S.hasGridEdge p₁ p₂) :
    walkSignedCount p₁ p₂ p = 0 := by
  induction p with
  | nil => rfl
  | @cons a b _ hab rest ih =>
    simp only [walkSignedCount, stepSignedCount, ih, add_zero]
    split_ifs with h1 h2
    · exact absurd ⟨a, b, hab, h1.1, h1.2⟩ hnot
    · exact absurd ⟨b, a, hab.symm, h2.2, h2.1⟩ hnot
    · rfl

private theorem walkWinding_dualAdj_eq {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u)
    {c₁ c₂ : GridCell} (hd : S.dualAdj c₁ c₂) :
    walkWinding p c₁ = walkWinding p c₂ := by
  rcases c₁ with ⟨x₁, y₁⟩
  rcases c₂ with ⟨x₂, y₂⟩
  rcases gridAdj_cases hd.1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hsep : dualSepEdge (x₁, y₁) (x₂, y₂) = ((x₁ + 1, y₁), (x₁ + 1, y₁ + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have hnot : ¬ S.hasGridEdge (x₁ + 1, y₁) (x₁ + 1, y₁ + 1) := by
      have := hd.2; rwa [hsep] at this
    have hv := walkWinding_vert_jump p (x₁ + 1) y₁
    rw [walkSignedCount_eq_zero_of_not_edge p hnot] at hv
    have hc1 : (x₁ + 1 - 1, y₁) = (x₁, y₁) := Prod.ext (by omega) rfl
    have hc2 : (x₁ + 1, y₁) = (x₂, y₂) := Prod.ext (by omega) (by omega)
    rw [hc1, hc2] at hv; omega
  · have hsep : dualSepEdge (x₁, y₁) (x₂, y₂) = ((x₁, y₁ + 1), (x₁, y₁)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have hnot : ¬ S.hasGridEdge (x₁, y₁) (x₁, y₁ + 1) := by
      intro he; apply hd.2; rw [hsep]; exact S.hasGridEdge_symm he
    have hv := walkWinding_vert_jump p x₁ y₁
    rw [walkSignedCount_eq_zero_of_not_edge p hnot] at hv
    have hc2 : (x₁ - 1, y₁) = (x₂, y₂) := Prod.ext (by omega) (by omega)
    rw [hc2] at hv; omega
  · have hsep : dualSepEdge (x₁, y₁) (x₂, y₂) = ((x₁ + 1, y₁ + 1), (x₁, y₁ + 1)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have hnot : ¬ S.hasGridEdge (x₁, y₁ + 1) (x₁ + 1, y₁ + 1) := by
      intro he; apply hd.2; rw [hsep]; exact S.hasGridEdge_symm he
    have hh := walkWinding_horiz_jump p x₁ (y₁ + 1)
    rw [walkSignedCount_eq_zero_of_not_edge p hnot] at hh
    have hc1 : (x₁, y₁ + 1 - 1) = (x₁, y₁) := Prod.ext rfl (by omega)
    have hc2 : (x₁, y₁ + 1) = (x₂, y₂) := Prod.ext (by omega) (by omega)
    rw [hc1, hc2] at hh; omega
  · have hsep : dualSepEdge (x₁, y₁) (x₂, y₂) = ((x₁, y₁), (x₁ + 1, y₁)) := by
      unfold dualSepEdge; split_ifs <;> first | omega | rfl
    have hnot : ¬ S.hasGridEdge (x₁, y₁) (x₁ + 1, y₁) := by
      have := hd.2; rwa [hsep] at this
    have hh := walkWinding_horiz_jump p x₁ y₁
    rw [walkSignedCount_eq_zero_of_not_edge p hnot] at hh
    have hc2 : (x₁, y₁ - 1) = (x₂, y₂) := Prod.ext (by omega) (by omega)
    rw [hc2] at hh; omega

private theorem walkWinding_dualReachable_eq {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u)
    {c₁ c₂ : GridCell} (hr : Relation.ReflTransGen S.dualAdj c₁ c₂) :
    walkWinding p c₁ = walkWinding p c₂ := by
  induction hr with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (walkWinding_dualAdj_eq p hstep)

/-! ### Positive-oriented graph edges and discrete Stokes sum over bounded faces -/

private noncomputable def posEdges (S : Shape) : Finset (Fin S.n × Fin S.n) := by
  classical
  exact Finset.univ.filter fun e => S.adj.Adj e.1 e.2 ∧
    ((S.pos e.2).1 = (S.pos e.1).1 + 1 ∨ (S.pos e.2).2 = (S.pos e.1).2 + 1)

private theorem mem_posEdges {S : Shape} {e : Fin S.n × Fin S.n} :
    e ∈ posEdges S ↔ S.adj.Adj e.1 e.2 ∧
      ((S.pos e.2).1 = (S.pos e.1).1 + 1 ∨ (S.pos e.2).2 = (S.pos e.1).2 + 1) := by
  classical
  simp [posEdges]

private theorem walkSignedCount_posEdge_eq {S : Shape} {u : Fin S.n} (p : S.adj.Walk u u)
    {e : Fin S.n × Fin S.n} (he : e ∈ posEdges S) :
    walkSignedCount (S.pos e.1) (S.pos e.2) p =
      walkWinding p (leftCell (S.pos e.1) (S.pos e.2)) -
        walkWinding p (rightCell (S.pos e.1) (S.pos e.2)) := by
  rcases mem_posEdges.mp he with ⟨hadj, hdir⟩
  rcases gridAdj_cases (S.adj_grid hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hl : leftCell (S.pos e.1) (S.pos e.2) = S.pos e.1 := by
      unfold leftCell; split_ifs <;> first | omega | rfl
    have hr : rightCell (S.pos e.1) (S.pos e.2) = ((S.pos e.1).1, (S.pos e.1).2 - 1) := by
      unfold rightCell; unfold leftCell
      split_ifs <;> first | omega | exact Prod.ext (by omega) (by omega)
    have hp2 : S.pos e.2 = ((S.pos e.1).1 + 1, (S.pos e.1).2) :=
      Prod.ext (by omega) (by omega)
    rw [hl, hr, hp2]
    exact (walkWinding_horiz_jump p (S.pos e.1).1 (S.pos e.1).2).symm
  · omega
  · have hl : leftCell (S.pos e.1) (S.pos e.2) = ((S.pos e.1).1 - 1, (S.pos e.1).2) := by
      unfold leftCell; split_ifs <;> first | omega | exact Prod.ext (by omega) (by omega)
    have hr : rightCell (S.pos e.1) (S.pos e.2) = S.pos e.1 := by
      unfold rightCell; unfold leftCell
      split_ifs <;> first | omega | exact Prod.ext (by omega) (by omega)
    have hp2 : S.pos e.2 = ((S.pos e.1).1, (S.pos e.1).2 + 1) :=
      Prod.ext (by omega) (by omega)
    rw [hl, hr, hp2]
    exact (walkWinding_vert_jump p (S.pos e.1).1 (S.pos e.1).2).symm
  · omega

private theorem walkCouplingDelta_eq_sum_posEdges {S : Shape} (ops : OpSystem S)
    (c : Fin ops.numCouplings) {u v : Fin S.n} (p : S.adj.Walk u v) :
    (ops.walkCouplingDelta c p).1 =
      ∑ e ∈ posEdges S, walkSignedCount (S.pos e.1) (S.pos e.2) p *
        (ops.couplingEdgeDelta c e.1 e.2).1 ∧
    (ops.walkCouplingDelta c p).2 =
      ∑ e ∈ posEdges S, walkSignedCount (S.pos e.1) (S.pos e.2) p *
        (ops.couplingEdgeDelta c e.1 e.2).2 := by
  induction p with
  | nil => simp [walkSignedCount]
  | @cons a b d hab rest ih =>
    have hstep_sum : ∀ coord : GridPos → ℤ, (∀ x, coord (vecNeg x) = -coord x) →
        coord (ops.couplingEdgeDelta c a b) =
        ∑ e ∈ posEdges S, stepSignedCount (S.pos e.1) (S.pos e.2) (S.pos a) (S.pos b) *
          coord (ops.couplingEdgeDelta c e.1 e.2) := by
      intro coord hneg
      have hga := S.adj_grid hab
      rcases gridAdj_cases hga with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hab_in : (a, b) ∈ posEdges S := mem_posEdges.mpr ⟨hab, Or.inl (by dsimp only; omega)⟩
        rw [Finset.sum_eq_single (a, b)]
        · simp [stepSignedCount]
        · intro e he hne
          unfold stepSignedCount
          split_ifs with h1 h2
          · exact absurd (Prod.ext (S.pos_injective h1.1).symm (S.pos_injective h1.2).symm) hne
          · have : a = e.2 ∧ b = e.1 := ⟨S.pos_injective h2.1, S.pos_injective h2.2⟩
            rcases this with ⟨rfl, rfl⟩
            have he' := (mem_posEdges.mp he).2
            omega
          · simp
        · intro h; exact absurd hab_in h
      · have hba_in : (b, a) ∈ posEdges S :=
          mem_posEdges.mpr ⟨hab.symm, Or.inl (by dsimp only; omega)⟩
        rw [Finset.sum_eq_single (b, a)]
        · have hne_ab : S.pos a ≠ S.pos b := fun h => hab.ne (S.pos_injective h)
          simp only [stepSignedCount, hne_ab, false_and, ↓reduceIte, and_self]
          rw [ops.couplingEdgeDelta_symm c b a, hneg]; ring
        · intro e he hne
          unfold stepSignedCount
          split_ifs with h1 h2
          · have : a = e.1 ∧ b = e.2 := ⟨S.pos_injective h1.1, S.pos_injective h1.2⟩
            rcases this with ⟨rfl, rfl⟩
            have he' := (mem_posEdges.mp he).2
            omega
          · exact absurd (Prod.ext (S.pos_injective h2.2).symm (S.pos_injective h2.1).symm) hne
          · simp
        · intro h; exact absurd hba_in h
      · have hab_in : (a, b) ∈ posEdges S := mem_posEdges.mpr ⟨hab, Or.inr (by dsimp only; omega)⟩
        rw [Finset.sum_eq_single (a, b)]
        · simp [stepSignedCount]
        · intro e he hne
          unfold stepSignedCount
          split_ifs with h1 h2
          · exact absurd (Prod.ext (S.pos_injective h1.1).symm (S.pos_injective h1.2).symm) hne
          · have : a = e.2 ∧ b = e.1 := ⟨S.pos_injective h2.1, S.pos_injective h2.2⟩
            rcases this with ⟨rfl, rfl⟩
            have he' := (mem_posEdges.mp he).2
            omega
          · simp
        · intro h; exact absurd hab_in h
      · have hba_in : (b, a) ∈ posEdges S :=
          mem_posEdges.mpr ⟨hab.symm, Or.inr (by dsimp only; omega)⟩
        rw [Finset.sum_eq_single (b, a)]
        · have hne_ab : S.pos a ≠ S.pos b := fun h => hab.ne (S.pos_injective h)
          simp only [stepSignedCount, hne_ab, false_and, ↓reduceIte, and_self]
          rw [ops.couplingEdgeDelta_symm c b a, hneg]; ring
        · intro e he hne
          unfold stepSignedCount
          split_ifs with h1 h2
          · have : a = e.1 ∧ b = e.2 := ⟨S.pos_injective h1.1, S.pos_injective h1.2⟩
            rcases this with ⟨rfl, rfl⟩
            have he' := (mem_posEdges.mp he).2
            omega
          · exact absurd (Prod.ext (S.pos_injective h2.2).symm (S.pos_injective h2.1).symm) hne
          · simp
        · intro h; exact absurd hba_in h
    constructor
    · simp only [OpSystem.walkCouplingDelta_cons, vecAdd_fst, walkSignedCount]
      rw [hstep_sum Prod.fst (fun _ => rfl), ih.1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    · simp only [OpSystem.walkCouplingDelta_cons, vecAdd_snd, walkSignedCount]
      rw [hstep_sum Prod.snd (fun _ => rfl), ih.2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring

/-! ### Eulerian simple-cycle decomposition of a bounded face boundary -/

private noncomputable def faceBdryEdges (S : Shape) (F : Finset GridCell) :
    Finset (Fin S.n × Fin S.n) := by
  classical
  exact Finset.univ.filter fun e => IsFaceBdryEdge S F e.1 e.2

private theorem mem_faceBdryEdges {S : Shape} {F : Finset GridCell} {e : Fin S.n × Fin S.n} :
    e ∈ faceBdryEdges S F ↔ IsFaceBdryEdge S F e.1 e.2 := by
  classical
  simp [faceBdryEdges]

private theorem faceBdryEdges_asym {S : Shape} {F : Finset GridCell} {u v : Fin S.n}
    (h : (u, v) ∈ faceBdryEdges S F) : (v, u) ∉ faceBdryEdges S F := by
  rw [mem_faceBdryEdges] at h ⊢
  intro hrev
  exact h.2.2 hrev.2.1

private theorem faceBdryEdges_eulerian {S : Shape} {F : Finset GridCell}
    (hF : IsBoundedFace S F) (v : Fin S.n) :
    ((faceBdryEdges S F).filter (fun e => e.1 = v)).card =
    ((faceBdryEdges S F).filter (fun e => e.2 = v)).card := by
  classical
  set p := S.pos v
  let c : Fin 4 → GridCell := fun i => match i with
    | ⟨0, _⟩ => p
    | ⟨1, _⟩ => (p.1 - 1, p.2)
    | ⟨2, _⟩ => (p.1 - 1, p.2 - 1)
    | ⟨3, _⟩ => (p.1, p.2 - 1)
  let b : Fin 4 → Bool := fun i => decide (c i ∈ F)
  let dirPos : Fin 4 → GridPos := fun i => match i with
    | ⟨0, _⟩ => (p.1 + 1, p.2)
    | ⟨1, _⟩ => (p.1, p.2 + 1)
    | ⟨2, _⟩ => (p.1 - 1, p.2)
    | ⟨3, _⟩ => (p.1, p.2 - 1)
  let nxt : Fin 4 → Fin 4 := fun i => match i with
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2
  have hdir_cells : ∀ i : Fin 4,
      GridAdj p (dirPos i) ∧ leftCell p (dirPos i) = c i ∧ rightCell p (dirPos i) = c (nxt i) := by
    intro i; fin_cases i <;>
      (dsimp only [dirPos, c, nxt]; rw [gridAdj_iff]; unfold rightCell leftCell;
       split_ifs <;>
       first | omega | exact ⟨by omega, Prod.ext (by omega) (by omega),
         Prod.ext (by omega) (by omega)⟩)
  have hsep_edge : ∀ i : Fin 4, b i ≠ b (nxt i) → S.hasGridEdge p (dirPos i) := by
    intro i hne
    have hadj_c := (leftCell_rightCell_adj (hdir_cells i).1).1
    have hsep_c := (leftCell_rightCell_adj (hdir_cells i).1).2
    rw [(hdir_cells i).2.1, (hdir_cells i).2.2] at hadj_c hsep_c
    by_contra hnot
    have hda : S.dualAdj (c i) (c (nxt i)) := ⟨hadj_c, by rwa [hsep_c]⟩
    by_cases hm : c i ∈ F
    · have hm' : c (nxt i) ∈ F := hF.2.1 (c i) hm (c (nxt i)) hda
      exact hne (by simp [b, hm, hm'])
    · have hm' : c (nxt i) ∉ F := fun h2 => hm (hF.2.1 (c (nxt i)) h2 (c i) (S.dualAdj_symm hda))
      exact hne (by simp [b, hm, hm'])
  have hdir_inj : Function.Injective dirPos := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (dsimp only [dirPos] at hij; rw [Prod.ext_iff] at hij; omega)
  have hgrid_dir : ∀ q : GridPos, GridAdj p q → ∃ i : Fin 4, q = dirPos i := by
    intro q hq
    rcases gridAdj_cases hq with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨0, Prod.ext (by dsimp [dirPos]; omega) (by dsimp [dirPos]; omega)⟩
    · exact ⟨2, Prod.ext (by dsimp [dirPos]; omega) (by dsimp [dirPos]; omega)⟩
    · exact ⟨1, Prod.ext (by dsimp [dirPos]; omega) (by dsimp [dirPos]; omega)⟩
    · exact ⟨3, Prod.ext (by dsimp [dirPos]; omega) (by dsimp [dirPos]; omega)⟩
  have hout_img :
      ((faceBdryEdges S F).filter (fun e => e.1 = v)).image (fun e => S.pos e.2) =
      (Finset.univ.filter (fun i : Fin 4 => b i = true ∧ b (nxt i) = false)).image dirPos := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, mem_faceBdryEdges, IsFaceBdryEdge,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, w⟩, ⟨⟨hadj, hl, hr⟩, rfl⟩, rfl⟩
      rcases hgrid_dir (S.pos w) (S.adj_grid hadj) with ⟨i, hi⟩
      refine ⟨i, ?_, hi.symm⟩
      change leftCell p (S.pos w) ∈ F at hl
      change rightCell p (S.pos w) ∉ F at hr
      rw [hi, (hdir_cells i).2.1] at hl
      rw [hi, (hdir_cells i).2.2] at hr
      simp [b, hl, hr]
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      rcases hsep_edge i (by rw [hi1, hi2]; decide) with ⟨u', w', huw, hpu, hpw⟩
      have huv : u' = v := S.pos_injective hpu
      subst huv
      refine ⟨(u', w'), ⟨⟨huw, ?_, ?_⟩, rfl⟩, hpw⟩
      · rw [hpu, hpw, (hdir_cells i).2.1]; simpa [b] using hi1
      · rw [hpu, hpw, (hdir_cells i).2.2]; simpa [b] using hi2
  have hin_img :
      ((faceBdryEdges S F).filter (fun e => e.2 = v)).image (fun e => S.pos e.1) =
      (Finset.univ.filter (fun i : Fin 4 => b i = false ∧ b (nxt i) = true)).image dirPos := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, mem_faceBdryEdges, IsFaceBdryEdge,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, w⟩, ⟨⟨hadj, hl, hr⟩, rfl⟩, rfl⟩
      rcases hgrid_dir (S.pos u) (S.adj_grid hadj.symm) with ⟨i, hi⟩
      refine ⟨i, ?_, hi.symm⟩
      have hl' : rightCell p (S.pos u) ∈ F := by simpa [rightCell] using hl
      have hr' : leftCell p (S.pos u) ∉ F := by simpa [rightCell] using hr
      rw [hi, (hdir_cells i).2.2] at hl'
      rw [hi, (hdir_cells i).2.1] at hr'
      simp [b, hl', hr']
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      rcases hsep_edge i (by rw [hi1, hi2]; decide) with ⟨u', w', huw, hpu, hpw⟩
      have huv : u' = v := S.pos_injective hpu
      subst huv
      refine ⟨(w', u'), ⟨⟨huw.symm, ?_, ?_⟩, rfl⟩, hpw⟩
      · change rightCell (S.pos u') (S.pos w') ∈ F
        rw [hpu, hpw, (hdir_cells i).2.2]; simpa [b] using hi2
      · change leftCell (S.pos u') (S.pos w') ∉ F
        rw [hpu, hpw, (hdir_cells i).2.1]; simpa [b] using hi1
  have hout_card : ((faceBdryEdges S F).filter (fun e => e.1 = v)).card =
      (Finset.univ.filter (fun i : Fin 4 => b i = true ∧ b (nxt i) = false)).card := by
    have hinj : Set.InjOn (fun e : Fin S.n × Fin S.n => S.pos e.2)
        (((faceBdryEdges S F).filter (fun e => e.1 = v)) : Set _) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact Prod.ext (by rw [he₁.2, he₂.2]) (S.pos_injective heq)
    rw [← Finset.card_image_of_injOn hinj, hout_img, Finset.card_image_of_injective _ hdir_inj]
  have hin_card : ((faceBdryEdges S F).filter (fun e => e.2 = v)).card =
      (Finset.univ.filter (fun i : Fin 4 => b i = false ∧ b (nxt i) = true)).card := by
    have hinj : Set.InjOn (fun e : Fin S.n × Fin S.n => S.pos e.1)
        (((faceBdryEdges S F).filter (fun e => e.2 = v)) : Set _) := by
      intro e₁ he₁ e₂ he₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      exact Prod.ext (S.pos_injective heq) (by rw [he₁.2, he₂.2])
    rw [← Finset.card_image_of_injOn hinj, hin_img, Finset.card_image_of_injective _ hdir_inj]
  rw [hout_card, hin_card]
  have hbool4 : ∀ (b0 b1 b2 b3 : Bool),
      let bf : Fin 4 → Bool := fun i => match i with
        | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3
      (Finset.univ.filter (fun i : Fin 4 => bf i = true ∧ bf (nxt i) = false)).card =
      (Finset.univ.filter (fun i : Fin 4 => bf i = false ∧ bf (nxt i) = true)).card := by
    intro b0 b1 b2 b3; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hb_eq : b = (fun i : Fin 4 => match i with
      | ⟨0, _⟩ => b 0 | ⟨1, _⟩ => b 1 | ⟨2, _⟩ => b 2 | ⟨3, _⟩ => b 3) := by
    ext i; fin_cases i <;> rfl
  rw [hb_eq]
  exact hbool4 (b 0) (b 1) (b 2) (b 3)

private theorem exists_simple_cycle_in_eulerian {S : Shape}
    (E : Finset (Fin S.n × Fin S.n))
    (hE_adj : ∀ e ∈ E, S.adj.Adj e.1 e.2)
    (hE_asym : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (hE_eul : ∀ v : Fin S.n, (E.filter (fun e => e.1 = v)).card =
      (E.filter (fun e => e.2 = v)).card)
    (hne : E.Nonempty) :
    ∃ (u : Fin S.n) (C : S.adj.Walk u u),
      C.IsCycle ∧ ∀ e ∈ walkEdges C, e ∈ E := by
  classical
  -- Grow a path inside `E` starting from any edge until a vertex repeats!
  have hstep_out : ∀ v : Fin S.n, (∃ u, (u, v) ∈ E) → ∃ w, (v, w) ∈ E := by
    rintro v ⟨u, huv⟩
    have hpos : 0 < (E.filter (fun e => e.2 = v)).card :=
      Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
    rw [← hE_eul v] at hpos
    rcases Finset.card_pos.mp hpos with ⟨⟨v', w⟩, hw⟩
    simp only [Finset.mem_filter] at hw
    have hv' : v' = v := hw.2
    subst hv'
    exact ⟨w, hw.1⟩
  -- Build a simple path `p` inside `E` of maximal length (or hit a vertex already in `p.support`).
  have hgrow : ∀ (k : ℕ) {a b : Fin S.n} (p : S.adj.Walk a b),
      p.IsPath → (∀ e ∈ walkEdges p, e ∈ E) → (∃ prev, (prev, b) ∈ E) →
      S.n - p.length ≤ k →
      ∃ (u : Fin S.n) (C : S.adj.Walk u u), C.IsCycle ∧ ∀ e ∈ walkEdges C, e ∈ E := by
    intro k
    induction k with
    | zero =>
      intro a b p hp hmem hin hlen
      rcases hstep_out b hin with ⟨w, hbw⟩
      have hsup_len : p.support.length = S.n := by
        have h1 : p.support.length ≤ S.n := by
          simpa using List.Nodup.length_le_card hp.support_nodup
        rw [SimpleGraph.Walk.length_support] at h1 ⊢
        omega
      have hw_in : w ∈ p.support := by
        have huniv : p.support.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hp.support_nodup, hsup_len,
            Fintype.card_fin])
        exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)
      let tail := p.dropUntil w hw_in
      have htail_path : tail.IsPath := hp.dropUntil hw_in
      have htail_edges : ∀ e ∈ walkEdges tail, e ∈ E := by
        intro e he
        have hspec := SimpleGraph.Walk.take_spec p hw_in
        have hsub : ∀ {x y z : Fin S.n} (p₁ : S.adj.Walk x y) (p₂ : S.adj.Walk y z),
            walkEdges (p₁.append p₂) = walkEdges p₁ ++ walkEdges p₂ := by
          intro x y z p₁ p₂
          induction p₁ with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        have hmem_app : e ∈ walkEdges ((p.takeUntil w hw_in).append tail) := by
          rw [hsub]; exact List.mem_append_right _ he
        rw [hspec] at hmem_app
        exact hmem e hmem_app
      let C : S.adj.Walk b b := .cons (hE_adj (b, w) hbw) tail
      refine ⟨b, C, ?_, ?_⟩
      · rw [SimpleGraph.Walk.isCycle_def]
        refine ⟨⟨?_⟩, by simp [C], by simpa [C] using htail_path.support_nodup⟩
        simp only [C, SimpleGraph.Walk.edges_cons, List.nodup_cons]
        refine ⟨?_, htail_path.edges_nodup⟩
        intro hmem_e
        -- Every undirected edge `s(b, w)` in `tail.edges` corresponds to `(b, w)` or `(w, b)` in
        -- `walkEdges tail`.
        have hedge_mem : ∀ {x y : Fin S.n} (q : S.adj.Walk x y) {u₁ u₂ : Fin S.n},
            s(u₁, u₂) ∈ q.edges → (u₁, u₂) ∈ walkEdges q ∨ (u₂, u₁) ∈ walkEdges q := by
          intro x y q u₁ u₂ hq
          induction q with
          | nil => simp at hq
          | @cons x' y' _ _ rest' ih' =>
            simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq, Sym2.rel_iff',
              Prod.mk.injEq, walkEdges_cons] at hq ⊢
            rcases hq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq'
            · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
            · rcases ih' hq' with h' | h'
              · exact Or.inl (Or.inr h')
              · exact Or.inr (Or.inr h')
        rcases hedge_mem tail hmem_e with hbw_t | hwb_t
        · -- `(b, w) ∈ walkEdges tail`, so `b` appears before the final vertex of `tail`!
          have hfirst : ∀ {x y : Fin S.n} (q : S.adj.Walk x y) {u₁ u₂ : Fin S.n},
              (u₁, u₂) ∈ walkEdges q → u₁ ∈ q.support.dropLast := by
            intro x y q u₁ u₂ hq
            induction q with
            | nil => simp at hq
            | @cons x' y' _ _ rest' ih' =>
              simp only [walkEdges_cons, List.mem_cons] at hq
              have hne_sup : rest'.support ≠ [] := SimpleGraph.Walk.support_ne_nil rest'
              rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hne_sup,
                List.mem_cons]
              rcases hq with hEq | hq'
              · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact Or.inl rfl
              · exact Or.inr (ih' hq')
          have hb_dl := hfirst tail hbw_t
          have hnd_t := htail_path.support_nodup
          have hlast : tail.support.getLast (SimpleGraph.Walk.support_ne_nil tail) = b :=
            SimpleGraph.Walk.getLast_support tail
          have hsplit : tail.support = tail.support.dropLast ++ [b] := by
            calc tail.support
                = tail.support.dropLast ++
                    [tail.support.getLast (SimpleGraph.Walk.support_ne_nil tail)] :=
                  (List.dropLast_append_getLast _).symm
              _ = tail.support.dropLast ++ [b] := by rw [hlast]
          rw [hsplit, List.nodup_append] at hnd_t
          exact hnd_t.2.2 b hb_dl b (List.mem_singleton_self b) rfl
        · exact hE_asym (b, w) hbw (htail_edges (w, b) hwb_t)
      · intro e he
        simp only [C, walkEdges_cons, List.mem_cons] at he
        rcases he with rfl | he'
        · exact hbw
        · exact htail_edges e he'
    | succ k' ih =>
      intro a b p hp hmem hin hlen
      rcases hstep_out b hin with ⟨w, hbw⟩
      by_cases hw_in : w ∈ p.support
      · let tail := p.dropUntil w hw_in
        have htail_path : tail.IsPath := hp.dropUntil hw_in
        have htail_edges : ∀ e ∈ walkEdges tail, e ∈ E := by
          intro e he
          have hspec := SimpleGraph.Walk.take_spec p hw_in
          have hsub : ∀ {x y z : Fin S.n} (p₁ : S.adj.Walk x y) (p₂ : S.adj.Walk y z),
              walkEdges (p₁.append p₂) = walkEdges p₁ ++ walkEdges p₂ := by
            intro x y z p₁ p₂
            induction p₁ with
            | nil => rfl
            | cons _ _ ih' => simp [ih']
          have hmem_app : e ∈ walkEdges ((p.takeUntil w hw_in).append tail) := by
            rw [hsub]; exact List.mem_append_right _ he
          rw [hspec] at hmem_app
          exact hmem e hmem_app
        let C : S.adj.Walk b b := .cons (hE_adj (b, w) hbw) tail
        refine ⟨b, C, ?_, ?_⟩
        · rw [SimpleGraph.Walk.isCycle_def]
          refine ⟨⟨?_⟩, by simp [C], by simpa [C] using htail_path.support_nodup⟩
          simp only [C, SimpleGraph.Walk.edges_cons, List.nodup_cons]
          refine ⟨?_, htail_path.edges_nodup⟩
          intro hmem_e
          have hedge_mem : ∀ {x y : Fin S.n} (q : S.adj.Walk x y) {u₁ u₂ : Fin S.n},
              s(u₁, u₂) ∈ q.edges → (u₁, u₂) ∈ walkEdges q ∨ (u₂, u₁) ∈ walkEdges q := by
            intro x y q u₁ u₂ hq
            induction q with
            | nil => simp at hq
            | @cons x' y' _ _ rest' ih' =>
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, Sym2.eq, Sym2.rel_iff',
                Prod.mk.injEq, walkEdges_cons] at hq ⊢
              rcases hq with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hq'
              · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · rcases ih' hq' with h' | h'
                · exact Or.inl (Or.inr h')
                · exact Or.inr (Or.inr h')
          rcases hedge_mem tail hmem_e with hbw_t | hwb_t
          · have hfirst : ∀ {x y : Fin S.n} (q : S.adj.Walk x y) {u₁ u₂ : Fin S.n},
                (u₁, u₂) ∈ walkEdges q → u₁ ∈ q.support.dropLast := by
              intro x y q u₁ u₂ hq
              induction q with
              | nil => simp at hq
              | @cons x' y' _ _ rest' ih' =>
                simp only [walkEdges_cons, List.mem_cons] at hq
                have hne_sup : rest'.support ≠ [] := SimpleGraph.Walk.support_ne_nil rest'
                rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil hne_sup,
                  List.mem_cons]
                rcases hq with hEq | hq'
                · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; exact Or.inl rfl
                · exact Or.inr (ih' hq')
            have hb_dl := hfirst tail hbw_t
            have hnd_t := htail_path.support_nodup
            have hlast : tail.support.getLast (SimpleGraph.Walk.support_ne_nil tail) = b :=
              SimpleGraph.Walk.getLast_support tail
            have hsplit : tail.support = tail.support.dropLast ++ [b] := by
              calc tail.support
                  = tail.support.dropLast ++
                      [tail.support.getLast (SimpleGraph.Walk.support_ne_nil tail)] :=
                    (List.dropLast_append_getLast _).symm
                _ = tail.support.dropLast ++ [b] := by rw [hlast]
            rw [hsplit, List.nodup_append] at hnd_t
            exact hnd_t.2.2 b hb_dl b (List.mem_singleton_self b) rfl
          · exact hE_asym (b, w) hbw (htail_edges (w, b) hwb_t)
        · intro e he
          simp only [C, walkEdges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact hbw
          · exact htail_edges e he'
      · let p' : S.adj.Walk a w := p.append (.cons (hE_adj (b, w) hbw) .nil)
        have hp'_path : p'.IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
            List.nodup_append, List.nodup_singleton, true_and]
          refine ⟨hp.support_nodup, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hw_in hx
        have hp'_edges : ∀ e ∈ walkEdges p', e ∈ E := by
          intro e he
          have hsub : ∀ {x y z : Fin S.n} (p₁ : S.adj.Walk x y) (p₂ : S.adj.Walk y z),
              walkEdges (p₁.append p₂) = walkEdges p₁ ++ walkEdges p₂ := by
            intro x y z p₁ p₂
            induction p₁ with
            | nil => rfl
            | cons _ _ ih' => simp [ih']
          rw [hsub] at he
          rcases List.mem_append.mp he with h1 | h2
          · exact hmem e h1
          · simp only [walkEdges_cons, walkEdges_nil, List.mem_cons, List.not_mem_nil,
              or_false] at h2
            subst h2; exact hbw
        have hp'_len : p'.length = p.length + 1 := by simp [p']
        exact ih p' hp'_path hp'_edges ⟨b, hbw⟩ (by omega)
  rcases hne with ⟨⟨u₀, u₁⟩, hu01⟩
  let p₀ : S.adj.Walk u₀ u₁ := .cons (hE_adj (u₀, u₁) hu01) .nil
  have hp₀_path : p₀.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [p₀, (hE_adj (u₀, u₁) hu01).ne]
  have hp₀_edges : ∀ e ∈ walkEdges p₀, e ∈ E := by
    intro e he
    simp only [p₀, walkEdges_cons, walkEdges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he; exact hu01
  exact hgrow S.n p₀ hp₀_path hp₀_edges ⟨u₀, hu01⟩ (by omega)

private theorem walkEdges_nodup_of_isCycle {S : Shape} {u : Fin S.n} {C : S.adj.Walk u u}
    (hC : C.IsCycle) : (walkEdges C).Nodup := by
  have hmap : ∀ {a b : Fin S.n} (q : S.adj.Walk a b),
      (walkEdges q).map (fun e => s(e.1, e.2)) = q.edges := by
    intro a b q
    induction q with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  exact List.Nodup.of_map (fun e : Fin S.n × Fin S.n => s(e.1, e.2))
    (by rw [hmap]; exact hC.edges_nodup)

private theorem walkEdges_eulerian {S : Shape} {u : Fin S.n} {C : S.adj.Walk u u}
    (hC : C.IsCycle) (v : Fin S.n) :
    ((walkEdges C).toFinset.filter (fun e => e.1 = v)).card =
    ((walkEdges C).toFinset.filter (fun e => e.2 = v)).card := by
  have hnd := walkEdges_nodup_of_isCycle hC
  have hcount : ∀ {a b : Fin S.n} (q : S.adj.Walk a b),
      ((walkEdges q).filter (fun e => decide (e.1 = v))).length + (if b = v then 1 else 0) =
      ((walkEdges q).filter (fun e => decide (e.2 = v))).length + (if a = v then 1 else 0) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a' b' _ _ rest ih =>
      simp only [walkEdges_cons, List.filter_cons]
      by_cases ha : a' = v <;> by_cases hb : b' = v <;> simp [ha, hb] at ih ⊢ <;> omega
  have h1 : ((walkEdges C).toFinset.filter (fun e => e.1 = v)).card =
      ((walkEdges C).filter (fun e => decide (e.1 = v))).length := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext e; simp
  have h2 : ((walkEdges C).toFinset.filter (fun e => e.2 = v)).card =
      ((walkEdges C).filter (fun e => decide (e.2 = v))).length := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1; ext e; simp
  rw [h1, h2]
  have := hcount C
  omega

private theorem walkCouplingDelta_eq_sum_walkEdges {S : Shape} (ops : OpSystem S)
    (c : Fin ops.numCouplings) {u v : Fin S.n} (p : S.adj.Walk u v) (hnd : (walkEdges p).Nodup) :
    (ops.walkCouplingDelta c p).1 =
      ∑ e ∈ (walkEdges p).toFinset, (ops.couplingEdgeDelta c e.1 e.2).1 ∧
    (ops.walkCouplingDelta c p).2 =
      ∑ e ∈ (walkEdges p).toFinset, (ops.couplingEdgeDelta c e.1 e.2).2 := by
  induction p with
  | nil => simp
  | @cons a b d _ rest ih =>
    simp only [walkEdges_cons, List.nodup_cons] at hnd
    rcases ih hnd.2 with ⟨ih1, ih2⟩
    simp only [OpSystem.walkCouplingDelta_cons, vecAdd_fst, vecAdd_snd, walkEdges_cons,
      List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), Finset.sum_insert (by simpa using hnd.1),
      ih1, ih2]
    exact ⟨rfl, rfl⟩

private theorem faceBdryEdges_sum_zero {S : Shape} (ops : OpSystem S)
    (hElem : ∀ (u : Fin S.n) (p : S.adj.Walk u u),
      IsElementaryCycle S p → ¬ CycleCanCauseCollision ops p)
    {F : Finset GridCell} (hF : IsBoundedFace S F) (c : Fin ops.numCouplings) :
    (∑ e ∈ faceBdryEdges S F, (ops.couplingEdgeDelta c e.1 e.2).1) = 0 ∧
    (∑ e ∈ faceBdryEdges S F, (ops.couplingEdgeDelta c e.1 e.2).2) = 0 := by
  classical
  have hstrong : ∀ (m : ℕ) (E : Finset (Fin S.n × Fin S.n)),
      E.card ≤ m → E ⊆ faceBdryEdges S F →
      (∀ v : Fin S.n, (E.filter (fun e => e.1 = v)).card =
        (E.filter (fun e => e.2 = v)).card) →
      (∑ e ∈ E, (ops.couplingEdgeDelta c e.1 e.2).1) = 0 ∧
      (∑ e ∈ E, (ops.couplingEdgeDelta c e.1 e.2).2) = 0 := by
    intro m
    induction m with
    | zero =>
      intro E hcard _ _
      have h0 : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst h0; simp
    | succ m' ih =>
      intro E hcard hsub heul
      by_cases hne : E.Nonempty
      · have hE_adj : ∀ e ∈ E, S.adj.Adj e.1 e.2 := fun e he =>
          (mem_faceBdryEdges.mp (hsub he)).1
        have hE_asym : ∀ e ∈ E, (e.2, e.1) ∉ E := fun e he hrev =>
          faceBdryEdges_asym (hsub he) (hsub hrev)
        rcases exists_simple_cycle_in_eulerian E hE_adj hE_asym heul hne with ⟨u, C, hC, hCE⟩
        have hC_elem : IsElementaryCycle S C :=
          ⟨hC, F, hF, Or.inl fun e he => mem_faceBdryEdges.mp (hsub (hCE e he))⟩
        have hC_zero : ops.walkCouplingDelta c C = (0, 0) := by
          by_contra hnz; exact hElem u C hC_elem ⟨c, hnz⟩
        set S_C := (walkEdges C).toFinset
        have hSC_sub : S_C ⊆ E := fun e he => hCE e (List.mem_toFinset.mp he)
        have hSC_ne : S_C.Nonempty := by
          cases C with
          | nil => exact absurd rfl hC.ne_nil
          | @cons _ w _ _ _ => exact ⟨(u, w), List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
        have hSC_sum := walkCouplingDelta_eq_sum_walkEdges ops c C (walkEdges_nodup_of_isCycle hC)
        have hSC_0 : (∑ e ∈ S_C, (ops.couplingEdgeDelta c e.1 e.2).1) = 0 ∧
            (∑ e ∈ S_C, (ops.couplingEdgeDelta c e.1 e.2).2) = 0 := by
          rw [hC_zero] at hSC_sum
          exact ⟨hSC_sum.1.symm, hSC_sum.2.symm⟩
        let E' := E \ S_C
        have hE'_card : E'.card ≤ m' := by
          have h1 : E'.card + S_C.card = E.card := Finset.card_sdiff_add_card_eq_card hSC_sub
          have h2 : 0 < S_C.card := Finset.card_pos.mpr hSC_ne
          omega
        have hE'_eul : ∀ v : Fin S.n, (E'.filter (fun e => e.1 = v)).card =
            (E'.filter (fun e => e.2 = v)).card := by
          intro v
          have h1 : E'.filter (fun e => e.1 = v) =
              (E.filter (fun e => e.1 = v)) \ (S_C.filter (fun e => e.1 = v)) := by
            ext e; simp [E']; tauto
          have h2 : E'.filter (fun e => e.2 = v) =
              (E.filter (fun e => e.2 = v)) \ (S_C.filter (fun e => e.2 = v)) := by
            ext e; simp [E']; tauto
          have hs1 : S_C.filter (fun e => e.1 = v) ⊆ E.filter (fun e => e.1 = v) :=
            Finset.filter_subset_filter _ hSC_sub
          have hs2 : S_C.filter (fun e => e.2 = v) ⊆ E.filter (fun e => e.2 = v) :=
            Finset.filter_subset_filter _ hSC_sub
          have hc1 := Finset.card_sdiff_add_card_eq_card hs1
          have hc2 := Finset.card_sdiff_add_card_eq_card hs2
          have hce : (S_C.filter (fun e => e.1 = v)).card =
              (S_C.filter (fun e => e.2 = v)).card := walkEdges_eulerian hC v
          have hev := heul v
          rw [h1, h2]; omega
        rcases ih E' hE'_card (Finset.sdiff_subset.trans hsub) hE'_eul with ⟨hE'1, hE'2⟩
        have hunion : E = E' ∪ S_C := (Finset.sdiff_union_of_subset hSC_sub).symm
        have hdisj : Disjoint E' S_C := disjoint_sdiff_self_left
        rw [hunion, Finset.sum_union hdisj, Finset.sum_union hdisj, hE'1, hE'2, hSC_0.1, hSC_0.2]
        exact ⟨rfl, rfl⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp
  exact hstrong (faceBdryEdges S F).card (faceBdryEdges S F) (le_refl _) (Finset.Subset.refl _)
    (faceBdryEdges_eulerian hF)

/-! ### Lemma 5 (`arXiv:2305.01015`, Section 3.2, lines 354–381) -/

/-- **Lemma 5 (`arXiv:2305.01015`, Section 3.2)**:
For any connected grid shape `S`, the elementary cycles of `S` cannot cause a cycle collision
if and only if no cycle of `S` can cause a cycle collision. -/
theorem lemma5_elementary_cycles {S : Shape} (ops : OpSystem S) :
    (∀ (u : Fin S.n) (p : S.adj.Walk u u),
      IsElementaryCycle S p → ¬ CycleCanCauseCollision ops p) ↔
    (∀ (u : Fin S.n) (p : S.adj.Walk u u), ¬ CycleCanCauseCollision ops p) := by
  classical
  constructor
  · intro hElem u p ⟨c, hne⟩
    apply hne
    -- Bounding box of `S`
    have hne_u : (Finset.univ : Finset (Fin S.n)).Nonempty := ⟨S.anchor, Finset.mem_univ _⟩
    let xMin : ℤ := Finset.univ.inf' hne_u fun v => (S.pos v).1
    let xMax : ℤ := Finset.univ.sup' hne_u fun v => (S.pos v).1
    let yMin : ℤ := Finset.univ.inf' hne_u fun v => (S.pos v).2
    let yMax : ℤ := Finset.univ.sup' hne_u fun v => (S.pos v).2
    have hbd : ∀ v : Fin S.n, xMin ≤ (S.pos v).1 ∧ (S.pos v).1 ≤ xMax ∧
        yMin ≤ (S.pos v).2 ∧ (S.pos v).2 ≤ yMax := fun v =>
      ⟨Finset.inf'_le (fun w => (S.pos w).1) (Finset.mem_univ v),
       Finset.le_sup' (fun w => (S.pos w).1) (Finset.mem_univ v),
       Finset.inf'_le (fun w => (S.pos w).2) (Finset.mem_univ v),
       Finset.le_sup' (fun w => (S.pos w).2) (Finset.mem_univ v)⟩
    let box : Finset GridCell := (Finset.Icc xMin xMax) ×ˢ (Finset.Icc yMin yMax)
    have hzero_out : ∀ q : GridCell, q ∉ box → walkWinding p q = 0 := by
      intro q hq
      apply walkWinding_eq_zero_of_out p xMin xMax yMin yMax hbd q
      simp only [box, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hq
      rcases hq with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    have hwind_sum : ∀ q : GridCell,
        walkWinding p q = ∑ cell ∈ box, if cell = q then walkWinding p cell else 0 := by
      intro q
      by_cases hq : q ∈ box
      · rw [Finset.sum_ite_eq' box q (walkWinding p)]; simp [hq]
      · rw [Finset.sum_ite_eq' box q (walkWinding p), hzero_out q hq]; simp [hq]
    -- Equivalence classes of `Relation.ReflTransGen S.dualAdj` inside `box`
    let comp : GridCell → Finset GridCell := fun q =>
      box.filter fun q' => Relation.ReflTransGen S.dualAdj q q'
    have hsymm : ∀ {a b : GridCell}, Relation.ReflTransGen S.dualAdj a b →
        Relation.ReflTransGen S.dualAdj b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact Relation.ReflTransGen.head (S.dualAdj_symm hstep) ih
    have hcomp_eq : ∀ q₁ q₂, Relation.ReflTransGen S.dualAdj q₁ q₂ → comp q₁ = comp q₂ := by
      intro q₁ q₂ h12
      ext x
      simp only [comp, Finset.mem_filter]
      exact ⟨fun ⟨hx, h⟩ => ⟨hx, (hsymm h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩
    let comps : Finset (Finset GridCell) := box.image comp
    have hdisj : Set.PairwiseDisjoint (comps : Set (Finset GridCell)) id := by
      intro F₁ hF₁ F₂ hF₂ hneF
      simp only [Finset.mem_coe, comps, Finset.mem_image] at hF₁ hF₂
      rcases hF₁ with ⟨q₁, _, rfl⟩
      rcases hF₂ with ⟨q₂, _, rfl⟩
      change Disjoint (comp q₁) (comp q₂)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [comp, Finset.mem_filter] at hx1 hx2
      exact hneF (hcomp_eq q₁ q₂ (hx1.2.trans (hsymm hx2.2)))
    have hbiUnion : comps.biUnion id = box := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1
      · intro hx; exact ⟨comp x, ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, .refl⟩⟩
    -- Prove both coordinates vanish
    have hcoord_zero : ∀ coord : GridPos → ℤ, (∀ x, coord (vecNeg x) = -coord x) →
        (∀ F : Finset GridCell, IsBoundedFace S F →
          (∑ e ∈ faceBdryEdges S F, coord (ops.couplingEdgeDelta c e.1 e.2)) = 0) →
        (∑ e ∈ posEdges S, walkSignedCount (S.pos e.1) (S.pos e.2) p *
          coord (ops.couplingEdgeDelta c e.1 e.2)) = 0 := by
      intro coord hneg hface0
      let w : Fin S.n × Fin S.n → ℤ := fun e => coord (ops.couplingEdgeDelta c e.1 e.2)
      let cellDelta : GridCell → ℤ := fun cell =>
        ∑ e ∈ posEdges S,
          ((if cell = leftCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0) -
           (if cell = rightCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0)) * w e
      have hstokes :
          (∑ e ∈ posEdges S, walkSignedCount (S.pos e.1) (S.pos e.2) p * w e) =
          ∑ cell ∈ box, walkWinding p cell * cellDelta cell := by
        calc (∑ e ∈ posEdges S, walkSignedCount (S.pos e.1) (S.pos e.2) p * w e)
            = ∑ e ∈ posEdges S,
                (walkWinding p (leftCell (S.pos e.1) (S.pos e.2)) -
                 walkWinding p (rightCell (S.pos e.1) (S.pos e.2))) * w e :=
              Finset.sum_congr rfl fun e he => by rw [walkSignedCount_posEdge_eq p he]
          _ = ∑ e ∈ posEdges S, ∑ cell ∈ box,
                walkWinding p cell *
                  (((if cell = leftCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0) -
                    (if cell = rightCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0)) * w e) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hwind_sum (leftCell (S.pos e.1) (S.pos e.2)),
                hwind_sum (rightCell (S.pos e.1) (S.pos e.2)),
                ← Finset.sum_sub_distrib, Finset.sum_mul]
              refine Finset.sum_congr rfl fun cell _ => ?_
              split_ifs <;> ring
          _ = ∑ cell ∈ box, ∑ e ∈ posEdges S,
                walkWinding p cell *
                  (((if cell = leftCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0) -
                    (if cell = rightCell (S.pos e.1) (S.pos e.2) then (1 : ℤ) else 0)) * w e) :=
              Finset.sum_comm
          _ = ∑ cell ∈ box, walkWinding p cell * cellDelta cell :=
              Finset.sum_congr rfl fun cell _ => (Finset.mul_sum ..).symm
      rw [hstokes, ← hbiUnion, Finset.sum_biUnion hdisj]
      refine Finset.sum_eq_zero fun F hF => ?_
      simp only [comps, Finset.mem_image] at hF
      rcases hF with ⟨q₀, hq₀, rfl⟩
      have hconst : ∀ cell ∈ comp q₀, walkWinding p cell = walkWinding p q₀ := fun cell hc =>
        (walkWinding_dualReachable_eq p (Finset.mem_filter.mp hc).2).symm
      have hfactor : (∑ cell ∈ comp q₀, walkWinding p cell * cellDelta cell) =
          walkWinding p q₀ * (∑ cell ∈ comp q₀, cellDelta cell) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun cell hc => by rw [hconst cell hc]
      dsimp only [id_eq]
      rw [hfactor]
      by_cases hexit : ∃ q₁ ∈ comp q₀, ∃ q₂, q₂ ∉ box ∧ S.dualAdj q₁ q₂
      · rcases hexit with ⟨q₁, hq₁, q₂, hq₂, hd12⟩
        have hw0 : walkWinding p q₀ = 0 := by
          rw [← hconst q₁ hq₁, walkWinding_dualAdj_eq p hd12, hzero_out q₂ hq₂]
        rw [hw0, zero_mul]
      · push Not at hexit
        have hclosed : ∀ c₁ ∈ comp q₀, ∀ c₂, S.dualAdj c₁ c₂ → c₂ ∈ comp q₀ := by
          intro c₁ hc₁ c₂ hda
          have hc₂_box : c₂ ∈ box := by by_contra hnot; exact hexit c₁ hc₁ c₂ hnot hda
          exact Finset.mem_filter.mpr
            ⟨hc₂_box, (Finset.mem_filter.mp hc₁).2.tail hda⟩
        have hconn : ∀ c₁ ∈ comp q₀, ∀ c₂ ∈ comp q₀,
            Relation.ReflTransGen (fun a b => a ∈ comp q₀ ∧ b ∈ comp q₀ ∧ S.dualAdj a b) c₁ c₂ := by
          intro c₁ hc₁ c₂ hc₂
          have hreach : Relation.ReflTransGen S.dualAdj c₁ c₂ :=
            (hsymm (Finset.mem_filter.mp hc₁).2).trans (Finset.mem_filter.mp hc₂).2
          have hstay : ∀ {x y : GridCell}, x ∈ comp q₀ → Relation.ReflTransGen S.dualAdj x y →
              Relation.ReflTransGen (fun a b => a ∈ comp q₀ ∧ b ∈ comp q₀ ∧ S.dualAdj a b) x y := by
            intro x y hx hr
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | @tail b d _ hbd ih =>
              have hb : b ∈ comp q₀ := by
                have haux : ∀ {a z}, a ∈ comp q₀ →
                    Relation.ReflTransGen
                      (fun u v => u ∈ comp q₀ ∧ v ∈ comp q₀ ∧ S.dualAdj u v) a z →
                    z ∈ comp q₀ := by
                  intro a z ha hrz
                  induction hrz with
                  | refl => exact ha
                  | tail _ hstep _ => exact hstep.2.1
                exact haux hx ih
              exact ih.tail ⟨hb, hclosed b hb d hbd, hbd⟩
          exact hstay hc₁ hreach
        have hBF : IsBoundedFace S (comp q₀) :=
          ⟨⟨q₀, Finset.mem_filter.mpr ⟨hq₀, Relation.ReflTransGen.refl⟩⟩, hclosed, hconn⟩
        -- Show `∑ cell ∈ comp q₀, cellDelta cell = ∑ e ∈ faceBdryEdges S (comp q₀), w e`
        have hsum_face : (∑ cell ∈ comp q₀, cellDelta cell) =
            ∑ e ∈ faceBdryEdges S (comp q₀), w e := by
          have hswap : (∑ cell ∈ comp q₀, cellDelta cell) =
              ∑ e ∈ posEdges S,
                ((if leftCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ then (1 : ℤ) else 0) -
                 (if rightCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ then (1 : ℤ) else 0)) * w e := by
            dsimp only [cellDelta]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          rw [hswap]
          -- Partition `faceBdryEdges S (comp q₀)` into forward (`e ∈ posEdges S`) and
          -- backward (`(e.2, e.1) ∈ posEdges S`) edges.
          let Ffwd := (posEdges S).filter fun e =>
            leftCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ ∧
            rightCell (S.pos e.1) (S.pos e.2) ∉ comp q₀
          let Fbwd := (posEdges S).filter fun e =>
            leftCell (S.pos e.1) (S.pos e.2) ∉ comp q₀ ∧
            rightCell (S.pos e.1) (S.pos e.2) ∈ comp q₀
          have hsplit_pos :
              (∑ e ∈ posEdges S,
                ((if leftCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ then (1 : ℤ) else 0) -
                 (if rightCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ then (1 : ℤ) else 0)) * w e) =
              (∑ e ∈ Ffwd, w e) + (∑ e ∈ Fbwd, -w e) := by
            have hdisj_fb : Disjoint Ffwd Fbwd := by
              rw [Finset.disjoint_left]
              intro e h1 h2
              exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
            have hsub_u : Ffwd ∪ Fbwd ⊆ posEdges S :=
              Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            rw [← Finset.sum_subset hsub_u]
            · rw [Finset.sum_union hdisj_fb]
              congr 1
              · refine Finset.sum_congr rfl fun e he => ?_
                rcases (Finset.mem_filter.mp he).2 with ⟨hl, hr⟩
                simp [hl, hr]
              · refine Finset.sum_congr rfl fun e he => ?_
                rcases (Finset.mem_filter.mp he).2 with ⟨hl, hr⟩
                simp [hl, hr]
            · intro e he hnot
              by_cases hl : leftCell (S.pos e.1) (S.pos e.2) ∈ comp q₀ <;>
              by_cases hr : rightCell (S.pos e.1) (S.pos e.2) ∈ comp q₀
              · simp [hl, hr]
              · exact absurd (Finset.mem_union_left Fbwd (Finset.mem_filter.mpr ⟨he, hl, hr⟩)) hnot
              · exact absurd (Finset.mem_union_right Ffwd (Finset.mem_filter.mpr ⟨he, hl, hr⟩)) hnot
              · simp [hl, hr]
          have hbdry_part : faceBdryEdges S (comp q₀) = Ffwd ∪ Fbwd.image Prod.swap := by
            ext ⟨a, b⟩
            simp only [mem_faceBdryEdges, IsFaceBdryEdge, Finset.mem_union, Ffwd, Fbwd,
              Finset.mem_filter, Finset.mem_image, mem_posEdges, Prod.exists, Prod.swap_prod_mk,
              Prod.mk.injEq]
            constructor
            · rintro ⟨hadj, hl, hr⟩
              rcases gridAdj_cases (S.adj_grid hadj) with
                ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
              · exact Or.inl ⟨⟨hadj, Or.inl (by omega)⟩, hl, hr⟩
              · exact Or.inr ⟨b, a, ⟨⟨hadj.symm, Or.inl (by omega)⟩,
                  by simpa [rightCell] using hr, by simpa [rightCell] using hl⟩, rfl, rfl⟩
              · exact Or.inl ⟨⟨hadj, Or.inr (by omega)⟩, hl, hr⟩
              · exact Or.inr ⟨b, a, ⟨⟨hadj.symm, Or.inr (by omega)⟩,
                  by simpa [rightCell] using hr, by simpa [rightCell] using hl⟩, rfl, rfl⟩
            · rintro (⟨⟨hadj, _⟩, hl, hr⟩ | ⟨a', b', ⟨⟨hadj, _⟩, hl, hr⟩, rfl, rfl⟩)
              · exact ⟨hadj, hl, hr⟩
              · exact ⟨hadj.symm, by simpa [rightCell] using hr,
                  by simpa [rightCell] using hl⟩
          have hdisj_img : Disjoint Ffwd (Fbwd.image Prod.swap) := by
            rw [Finset.disjoint_left]
            intro e he1 he2
            rcases Finset.mem_image.mp he2 with ⟨⟨a', b'⟩, he', rfl⟩
            have h1 := (mem_posEdges.mp (Finset.mem_filter.mp he1).1).2
            have h2 := mem_posEdges.mp (Finset.mem_filter.mp he').1
            have hga := S.adj_grid h2.1
            rw [gridAdj_iff] at hga
            dsimp only [Prod.swap] at h1 h2 hga
            rcases h1 with h1' | h1' <;> rcases h2.2 with h2' | h2' <;> omega
          have hbwd_sum : (∑ e ∈ Fbwd.image Prod.swap, w e) = ∑ e ∈ Fbwd, -w e := by
            rw [Finset.sum_image (fun a _ b _ h => Prod.swap_injective h)]
            refine Finset.sum_congr rfl fun e _ => ?_
            dsimp only [w, Prod.swap]
            rw [ops.couplingEdgeDelta_symm c e.1 e.2, hneg]
          rw [hsplit_pos, hbdry_part, Finset.sum_union hdisj_img, hbwd_sum]
        rw [hsum_face, hface0 (comp q₀) hBF, mul_zero]
    have hdelta := walkCouplingDelta_eq_sum_posEdges ops c p
    refine Prod.ext ?_ ?_
    · rw [hdelta.1]
      exact hcoord_zero Prod.fst (fun _ => rfl) fun F hF =>
        (faceBdryEdges_sum_zero ops hElem hF c).1
    · rw [hdelta.2]
      exact hcoord_zero Prod.snd (fun _ => rfl) fun F hF =>
        (faceBdryEdges_sum_zero ops hElem hF c).2
  · intro hAll u p _
    exact hAll u p

/-- Corollary of Lemma 5: no elementary cycle can cause a cycle collision iff no continuous
schedule (equivalently, no discrete schedule) can cause a cycle collision. -/
theorem lemma5_no_cycle_collision_iff {S : Shape} (ops : OpSystem S) :
    (∀ (u : Fin S.n) (p : S.adj.Walk u u),
      IsElementaryCycle S p → ¬ CycleCanCauseCollision ops p) ↔
    (¬ ∃ t₀ : ContinuousSchedule ops.numCouplings, HasCycleCollision ops t₀) ∧
    (¬ ∃ d : DiscreteSchedule ops.numCouplings, HasCycleCollision ops d.toContinuous) := by
  rw [lemma5_elementary_cycles ops, hasCycleCollision_exists_iff ops,
    hasCycleCollision_exists_discrete_iff ops]
  push Not
  exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩

end

end Papers.arxiv_2305_01015
