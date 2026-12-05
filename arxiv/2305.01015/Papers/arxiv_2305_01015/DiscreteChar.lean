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
public import Papers.arxiv_2305_01015.ContinuousReduction
public import Papers.arxiv_2305_01015.DiscreteVecs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Entity Collision Characterization on Trees

This module proves the exact equivalence (`discrete_tree_hasColliding_iff`) between
`HasDiscreteCollidingSchedule` on a tree shape `S` and direction-grouped subset-sum + segment
intersection (`DiscretePairCollides`) over pairs of entities `Entity ops` (covering both original
modules and expansion modules).
-/

namespace Papers.arxiv_2305_01015

public section

/-- Base node associated to an entity `e : Entity ops`. -/
@[expose] def Entity.base {S : Shape} {ops : OpSystem S} : Entity ops → Fin S.n
  | .orig v => v
  | .exp u _ _ _ => u

/-- Integer offset of an entity's completed unit square relative to its base node. -/
@[expose] def Entity.offset {S : Shape} {ops : OpSystem S} : Entity ops → GridPos
  | .orig _ => (0, 0)
  | .exp u v _ _ => ((S.pos v).1 - (S.pos u).1, (S.pos v).2 - (S.pos u).2)

/-- Prerequisite coupling group that must complete before an expansion entity occupies its full unit
square (`none` for original modules). -/
@[expose] def Entity.req {S : Shape} {ops : OpSystem S} : Entity ops → Option (Fin ops.numCouplings)
  | .orig _ => none
  | .exp u v _ _ => ops.coupling u v

/-- Finset of prerequisite coupling groups for a pair of entities `(e₁, e₂)`. -/
@[expose] def pairReqSet {S : Shape} {ops : OpSystem S} (e₁ e₂ : Entity ops) :
    Finset (Fin ops.numCouplings) :=
  (e₁.req.toList ++ e₂.req.toList).toFinset

/-- Direction-grouped discrete-collision condition for a given coupling-displacement vector family
`vec`, base grid positions `pos₁, pos₂`, offsets `off₁, off₂`, and prerequisite couplings
`req₁, req₂`. -/
@[expose] def DiscreteVecCollides {k : ℕ} (vec : Fin k → GridPos)
    (pos₁ off₁ : GridPos) (req₁ : Option (Fin k))
    (pos₂ off₂ : GridPos) (req₂ : Option (Fin k)) : Prop :=
  let reqSet := (req₁.toList ++ req₂.toList).toFinset
  let baseOff : GridPos := vecSub (vecAdd pos₂ off₂) (vecAdd pos₁ off₁)
  let reqDisp : GridPos := (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
  let qOf : Finset (Fin k) → GridPos := fun A =>
    vecAdd baseOff (vecAdd reqDisp (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2))
  (∃ A : Finset (Fin k), Disjoint A reqSet ∧ qOf A = (0, 0)) ∨
  (∃ dir : GridPos,
    (∃ c, c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir) ∧
    ∃ A : Finset (Fin k), Disjoint A reqSet ∧
      (∀ c ∈ A, vec c ≠ (0, 0) → posDirOf (vec c) ≠ dir) ∧
      segHitsUnitSquare (qOf A) dir
        (∑ c ∈ Finset.univ.filter (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir),
          posMultOf (vec c)) = true)

/-- Characterization of `DiscreteVecCollides`. -/
theorem discreteVecCollides_iff {k : ℕ} (vec : Fin k → GridPos)
    (pos₁ off₁ : GridPos) (req₁ : Option (Fin k))
    (pos₂ off₂ : GridPos) (req₂ : Option (Fin k)) :
    DiscreteVecCollides vec pos₁ off₁ req₁ pos₂ off₂ req₂ ↔
      let reqSet := (req₁.toList ++ req₂.toList).toFinset
      let baseOff : GridPos := vecSub (vecAdd pos₂ off₂) (vecAdd pos₁ off₁)
      let reqDisp : GridPos := (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
      let qOf : Finset (Fin k) → GridPos := fun A =>
        vecAdd baseOff (vecAdd reqDisp (∑ c ∈ A, (vec c).1, ∑ c ∈ A, (vec c).2))
      (∃ A : Finset (Fin k), Disjoint A reqSet ∧ qOf A = (0, 0)) ∨
      (∃ dir : GridPos,
        (∃ c, c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir) ∧
        ∃ A : Finset (Fin k), Disjoint A reqSet ∧
          (∀ c ∈ A, vec c ≠ (0, 0) → posDirOf (vec c) ≠ dir) ∧
          segHitsUnitSquare (qOf A) dir
            (∑ c ∈ Finset.univ.filter
              (fun c => c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir),
              posMultOf (vec c)) = true) := Iff.rfl

/-- Direction-grouped discrete-collision condition for a raw pair `(b₁, off₁, req₁)` and
`(b₂, off₂, req₂)` evaluated along the spanning tree `S`. -/
@[expose] def DiscreteRawCollides {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (b₁ : Fin S.n) (off₁ : GridPos) (req₁ : Option (Fin ops.numCouplings))
    (b₂ : Fin S.n) (off₂ : GridPos) (req₂ : Option (Fin ops.numCouplings)) : Prop :=
  DiscreteVecCollides (treePathVecs hT ops b₁ b₂) (S.pos b₁) off₁ req₁ (S.pos b₂) off₂ req₂

/-- Equivalence expanding `DiscreteRawCollides` into `DiscreteVecCollides`. -/
theorem discreteRawCollides_iff {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (b₁ : Fin S.n) (off₁ : GridPos) (req₁ : Option (Fin ops.numCouplings))
    (b₂ : Fin S.n) (off₂ : GridPos) (req₂ : Option (Fin ops.numCouplings)) :
    DiscreteRawCollides hT ops b₁ off₁ req₁ b₂ off₂ req₂ ↔
      DiscreteVecCollides (treePathVecs hT ops b₁ b₂) (S.pos b₁) off₁ req₁ (S.pos b₂) off₂ req₂ :=
  Iff.rfl

/-- Direction-grouped discrete-collision condition for a pair of entities `(e₁, e₂)` on a tree. -/
@[expose] def DiscretePairCollides {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (e₁ e₂ : Entity ops) : Prop :=
  DiscreteRawCollides hT ops e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req

/-- Equivalence expanding `DiscretePairCollides` into `DiscreteRawCollides`. -/
theorem discretePairCollides_iff {S : Shape} (hT : S.IsTree) (ops : OpSystem S)
    (e₁ e₂ : Entity ops) :
    DiscretePairCollides hT ops e₁ e₂ ↔
      DiscreteRawCollides hT ops e₁.base e₁.offset e₁.req e₂.base e₂.offset e₂.req := Iff.rfl

private theorem expansionBox_at_progress {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t)
    {u v : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand)
    {c_e : Fin ops.numCouplings} (hc : ops.coupling u v = some c_e) :
    let pu := nodePosAt ops t₀ t S.anchor u
    let pv := nodePosAt ops t₀ t S.anchor v
    let α := progress (t₀ c_e) t
    (pv.1 = pu.1 + (1 + α) * (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) ∧
     pv.2 = pu.2 + (1 + α) * (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ)) ∧
    (α = 1 → entityBox ops t₀ t S.anchor (.exp u v hlt hexp) =
      Box.unitSquare (pu.1 + (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ),
                      pu.2 + (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ))) := by
  have hadj : S.adj.Adj u v := ops.op_adj u v (by simp [hexp])
  have hsub := nodePosAt_sub_eq ops t₀ t hnc S.anchor u v (.cons hadj .nil)
  have hdisp1 : (walkDisp ops t₀ t (.cons hadj .nil)).1 =
      progress (t₀ c_e) t * (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) := by
    rw [walkDisp_fst, Finset.sum_eq_single c_e]
    · simp [OpSystem.couplingEdgeDelta_of_eq hc, OpSystem.edgeDelta_of_expand hexp]
    · intro c _ hne
      simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
    · intro h; exact absurd (Finset.mem_univ c_e) h
  have hdisp2 : (walkDisp ops t₀ t (.cons hadj .nil)).2 =
      progress (t₀ c_e) t * (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) := by
    rw [walkDisp_snd, Finset.sum_eq_single c_e]
    · simp [OpSystem.couplingEdgeDelta_of_eq hc, OpSystem.edgeDelta_of_expand hexp]
    · intro c _ hne
      simp [OpSystem.couplingEdgeDelta_eq, hc, hne.symm]
    · intro h; exact absurd (Finset.mem_univ c_e) h
  rw [hdisp1, hdisp2] at hsub
  have hpv1 : (nodePosAt ops t₀ t S.anchor v).1 =
      (nodePosAt ops t₀ t S.anchor u).1 +
        (1 + progress (t₀ c_e) t) * (((S.pos v).1 - (S.pos u).1 : ℤ) : ℝ) := by
    linarith [hsub.1]
  have hpv2 : (nodePosAt ops t₀ t S.anchor v).2 =
      (nodePosAt ops t₀ t S.anchor u).2 +
        (1 + progress (t₀ c_e) t) * (((S.pos v).2 - (S.pos u).2 : ℤ) : ℝ) := by
    linarith [hsub.2]
  refine ⟨⟨hpv1, hpv2⟩, fun hα => ?_⟩
  rw [entityBox_exp, expansionBox_eq]
  rcases gridAdj_cases (S.adj_grid hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
    simp only [h1, ↓reduceIte]
    exact Box.ext (by simp) (by rw [Box.unitSquare_xMax]; rw [hpv1, hα]; simp [hx]; ring)
      (by simp [hy]) (by simp [hy])
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
    simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
    exact Box.ext (by rw [Box.unitSquare_xMin]; rw [hpv1, hα]; simp [hx]; ring) (by simp)
      (by simp [hy]) (by simp [hy])
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
    exact Box.ext (by simp [hx]) (by simp [hx])
      (by simp) (by rw [Box.unitSquare_yMax]; rw [hpv2, hα]; simp [hy]; ring)
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
    exact Box.ext (by simp [hx]) (by simp [hx])
      (by rw [Box.unitSquare_yMin]; rw [hpv2, hα]; simp [hy]; ring)
      (by simp only [Box.unitSquare_yMax]; rw [hy]; norm_num)

private theorem unitSquare_overlaps_expanding_imp_endpoint {S : Shape}
    (ops : OpSystem S) (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t)
    {u v : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand)
    {c_e : Fin ops.numCouplings} (hc : ops.coupling u v = some c_e)
    (hα_lt : progress (t₀ c_e) t < 1) (p : ℝ × ℝ)
    (hov : (Box.unitSquare p).Overlaps (entityBox ops t₀ t S.anchor (.exp u v hlt hexp))) :
    (Box.unitSquare p).Overlaps (Box.unitSquare (nodePosAt ops t₀ t S.anchor u)) ∨
    (Box.unitSquare p).Overlaps (Box.unitSquare (nodePosAt ops t₀ t S.anchor v)) := by
  have hadj : S.adj.Adj u v := ops.op_adj u v (by simp [hexp])
  have ⟨⟨hpv1, hpv2⟩, _⟩ := expansionBox_at_progress ops t₀ t hnc hlt hexp hc
  rw [entityBox_exp, expansionBox_eq] at hov
  simp only [Box.overlaps_iff, Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
    Box.unitSquare_yMax] at hov ⊢
  rcases gridAdj_cases (S.adj_grid hadj) with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov
    have hvx : (nodePosAt ops t₀ t S.anchor v).1 =
        (nodePosAt ops t₀ t S.anchor u).1 + 1 + progress (t₀ c_e) t := by
      rw [hpv1]; simp [hx]; ring
    have hvy : (nodePosAt ops t₀ t S.anchor v).2 = (nodePosAt ops t₀ t S.anchor u).2 := by
      rw [hpv2]; simp [hy]
    by_cases hcmp : p.1 < (nodePosAt ops t₀ t S.anchor u).1 + 1
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
    · right; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith,
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    have hvx : (nodePosAt ops t₀ t S.anchor v).1 =
        (nodePosAt ops t₀ t S.anchor u).1 - 1 - progress (t₀ c_e) t := by
      rw [hpv1]; simp [hx]; ring
    have hvy : (nodePosAt ops t₀ t S.anchor v).2 = (nodePosAt ops t₀ t S.anchor u).2 := by
      rw [hpv2]; simp [hy]
    by_cases hcmp : p.1 + 1 ≤ (nodePosAt ops t₀ t S.anchor u).1
    · right; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith,
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    simp only [h3, ↓reduceIte] at hov
    have hvx : (nodePosAt ops t₀ t S.anchor v).1 = (nodePosAt ops t₀ t S.anchor u).1 := by
      rw [hpv1]; simp [hx]
    have hvy : (nodePosAt ops t₀ t S.anchor v).2 =
        (nodePosAt ops t₀ t S.anchor u).2 + 1 + progress (t₀ c_e) t := by
      rw [hpv2]; simp [hy]; ring
    by_cases hcmp : p.2 < (nodePosAt ops t₀ t S.anchor u).2 + 1
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith, by linarith [hov.2.2.2.2.2.2.2]⟩
    · right; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith⟩
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    simp only [h3, ↓reduceIte] at hov
    have hvx : (nodePosAt ops t₀ t S.anchor v).1 = (nodePosAt ops t₀ t S.anchor u).1 := by
      rw [hpv1]; simp [hx]
    have hvy : (nodePosAt ops t₀ t S.anchor v).2 =
        (nodePosAt ops t₀ t S.anchor u).2 - 1 - progress (t₀ c_e) t := by
      rw [hpv2]; simp [hy]; ring
    by_cases hcmp : p.2 + 1 ≤ (nodePosAt ops t₀ t S.anchor u).2
    · right; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩
    · left; refine ⟨by linarith, by linarith, by linarith, by linarith,
        by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1],
        by linarith [hov.2.2.2.2.2.2.1], by linarith⟩

private theorem two_expanding_overlaps_imp_orig {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t)
    {u₁ v₁ u₂ v₂ : Fin S.n} (hlt₁ : u₁ < v₁) (hexp₁ : ops.op u₁ v₁ = some .expand)
    (hlt₂ : u₂ < v₂) (hexp₂ : ops.op u₂ v₂ = some .expand)
    {c_e : Fin ops.numCouplings}
    (hc₁ : ops.coupling u₁ v₁ = some c_e) (hc₂ : ops.coupling u₂ v₂ = some c_e)
    (hα_lt : progress (t₀ c_e) t < 1)
    (hov : (entityBox ops t₀ t S.anchor (.exp u₁ v₁ hlt₁ hexp₁)).Overlaps
      (entityBox ops t₀ t S.anchor (.exp u₂ v₂ hlt₂ hexp₂))) :
    ∃ a ∈ ({u₁, v₁} : Finset (Fin S.n)), ∃ b ∈ ({u₂, v₂} : Finset (Fin S.n)),
      (Box.unitSquare (nodePosAt ops t₀ t S.anchor a)).Overlaps
        (Box.unitSquare (nodePosAt ops t₀ t S.anchor b)) := by
  set α := progress (t₀ c_e) t
  have hcanon : ∀ (u v : Fin S.n) (hlt : u < v) (hexp : ops.op u v = some .expand),
      ops.coupling u v = some c_e →
      ∃ lo hi : Fin S.n, lo ∈ ({u, v} : Finset (Fin S.n)) ∧ hi ∈ ({u, v} : Finset (Fin S.n)) ∧
        let b := entityBox ops t₀ t S.anchor (.exp u v hlt hexp)
        let plo := nodePosAt ops t₀ t S.anchor lo
        let phi := nodePosAt ops t₀ t S.anchor hi
        (b = ⟨plo.1 + 1, plo.1 + 1 + α, plo.2, plo.2 + 1⟩ ∧
          phi = (plo.1 + 1 + α, plo.2)) ∨
        (b = ⟨plo.1, plo.1 + 1, plo.2 + 1, plo.2 + 1 + α⟩ ∧
          phi = (plo.1, plo.2 + 1 + α)) := by
    intro u v hlt hexp hc
    have hadj := S.adj_grid (ops.op_adj u v (by simp [hexp]))
    have ⟨⟨hvx, hvy⟩, _⟩ := expansionBox_at_progress ops t₀ t hnc hlt hexp hc
    rcases gridAdj_cases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨u, v, by simp, by simp, Or.inl ⟨?_, ?_⟩⟩
      · rw [entityBox_exp, expansionBox_eq]
        have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
        simp only [h1, ↓reduceIte]
        exact Box.ext rfl (by dsimp [α]; rw [hvx]; simp [hx]; ring) rfl rfl
      · exact Prod.ext (by dsimp [α]; rw [hvx]; simp [hx]; ring)
          (by dsimp [α]; rw [hvy]; simp [hy])
    · refine ⟨v, u, by simp, by simp, Or.inl ⟨?_, ?_⟩⟩
      · rw [entityBox_exp, expansionBox_eq]
        have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
        have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]
        exact Box.ext rfl (by dsimp [α]; rw [hvx]; simp [hx]; ring)
          (by rw [hvy]; simp [hy]) (by rw [hvy]; simp [hy])
      · exact Prod.ext (by dsimp [α]; rw [hvx]; simp [hx]; ring)
          (by rw [hvy]; simp [hy])
    · refine ⟨u, v, by simp, by simp, Or.inr ⟨?_, ?_⟩⟩
      · rw [entityBox_exp, expansionBox_eq]
        have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
        have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
        have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        exact Box.ext rfl rfl rfl (by dsimp [α]; rw [hvy]; simp [hy]; ring)
      · exact Prod.ext (by rw [hvx]; simp [hx])
          (by dsimp [α]; rw [hvy]; simp [hy]; ring)
    · refine ⟨v, u, by simp, by simp, Or.inr ⟨?_, ?_⟩⟩
      · rw [entityBox_exp, expansionBox_eq]
        have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
        have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
        have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
        simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceIte]; simp only [h3, ↓reduceIte]
        exact Box.ext (by rw [hvx]; simp [hx]) (by rw [hvx]; simp [hx]) rfl
          (by dsimp [α]; rw [hvy]; simp [hy]; ring)
      · exact Prod.ext (by rw [hvx]; simp [hx])
          (by dsimp [α]; rw [hvy]; simp [hy]; ring)
  rcases hcanon u₁ v₁ hlt₁ hexp₁ hc₁ with ⟨lo₁, hi₁, hlo₁, hhi₁, h1⟩
  rcases hcanon u₂ v₂ hlt₂ hexp₂ hc₂ with ⟨lo₂, hi₂, hlo₂, hhi₂, h2⟩
  rcases h1 with ⟨hb₁, hphi₁⟩ | ⟨hb₁, hphi₁⟩ <;> rcases h2 with ⟨hb₂, hphi₂⟩ | ⟨hb₂, hphi₂⟩
  · rw [hb₁, hb₂, Box.overlaps_iff] at hov
    refine ⟨lo₁, hlo₁, lo₂, hlo₂, ?_⟩
    rw [Box.unitSquare_overlaps_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1]⟩,
      ⟨by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩⟩
  · rw [hb₁, hb₂, Box.overlaps_iff] at hov
    have hchooseX : ∃ a ∈ ({u₁, v₁} : Finset (Fin S.n)),
        |(nodePosAt ops t₀ t S.anchor a).1 - (nodePosAt ops t₀ t S.anchor lo₂).1| < 1 ∧
        (nodePosAt ops t₀ t S.anchor a).2 = (nodePosAt ops t₀ t S.anchor lo₁).2 := by
      by_cases hx : (nodePosAt ops t₀ t S.anchor lo₂).1 < (nodePosAt ops t₀ t S.anchor lo₁).1 + 1
      · exact ⟨lo₁, hlo₁, abs_lt.mpr ⟨by linarith [hov.2.2.2.2.2.1], by linarith⟩, rfl⟩
      · exact ⟨hi₁, hhi₁, abs_lt.mpr ⟨by rw [hphi₁]; dsimp; linarith [hov.2.2.2.2.1],
          by rw [hphi₁]; dsimp; linarith⟩, by rw [hphi₁]⟩
    have hchooseY : ∃ b ∈ ({u₂, v₂} : Finset (Fin S.n)),
        |(nodePosAt ops t₀ t S.anchor lo₁).2 - (nodePosAt ops t₀ t S.anchor b).2| < 1 ∧
        (nodePosAt ops t₀ t S.anchor b).1 = (nodePosAt ops t₀ t S.anchor lo₂).1 := by
      by_cases hy : (nodePosAt ops t₀ t S.anchor lo₁).2 < (nodePosAt ops t₀ t S.anchor lo₂).2 + 1
      · exact ⟨lo₂, hlo₂, abs_lt.mpr ⟨by linarith, by linarith [hov.2.2.2.2.2.2.1]⟩, rfl⟩
      · exact ⟨hi₂, hhi₂, abs_lt.mpr ⟨by rw [hphi₂]; dsimp; linarith [hov.2.2.2.2.2.2.2],
          by rw [hphi₂]; dsimp; linarith⟩, by rw [hphi₂]⟩
    rcases hchooseX with ⟨a, ha, hax, hay⟩
    rcases hchooseY with ⟨b, hb, hby, hbx⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [Box.unitSquare_overlaps_iff, hbx, hay]
    exact ⟨hax, hby⟩
  · rw [hb₁, hb₂, Box.overlaps_iff] at hov
    have hchooseY : ∃ a ∈ ({u₁, v₁} : Finset (Fin S.n)),
        |(nodePosAt ops t₀ t S.anchor a).2 - (nodePosAt ops t₀ t S.anchor lo₂).2| < 1 ∧
        (nodePosAt ops t₀ t S.anchor a).1 = (nodePosAt ops t₀ t S.anchor lo₁).1 := by
      by_cases hy : (nodePosAt ops t₀ t S.anchor lo₂).2 < (nodePosAt ops t₀ t S.anchor lo₁).2 + 1
      · exact ⟨lo₁, hlo₁, abs_lt.mpr ⟨by linarith [hov.2.2.2.2.2.2.2], by linarith⟩, rfl⟩
      · exact ⟨hi₁, hhi₁, abs_lt.mpr ⟨by rw [hphi₁]; dsimp; linarith [hov.2.2.2.2.2.2.1],
          by rw [hphi₁]; dsimp; linarith⟩, by rw [hphi₁]⟩
    have hchooseX : ∃ b ∈ ({u₂, v₂} : Finset (Fin S.n)),
        |(nodePosAt ops t₀ t S.anchor lo₁).1 - (nodePosAt ops t₀ t S.anchor b).1| < 1 ∧
        (nodePosAt ops t₀ t S.anchor b).2 = (nodePosAt ops t₀ t S.anchor lo₂).2 := by
      by_cases hx : (nodePosAt ops t₀ t S.anchor lo₁).1 < (nodePosAt ops t₀ t S.anchor lo₂).1 + 1
      · exact ⟨lo₂, hlo₂, abs_lt.mpr ⟨by linarith, by linarith [hov.2.2.2.2.1]⟩, rfl⟩
      · exact ⟨hi₂, hhi₂, abs_lt.mpr ⟨by rw [hphi₂]; dsimp; linarith [hov.2.2.2.2.2.1],
          by rw [hphi₂]; dsimp; linarith⟩, by rw [hphi₂]⟩
    rcases hchooseY with ⟨a, ha, hay, hax⟩
    rcases hchooseX with ⟨b, hb, hbx, hby⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [Box.unitSquare_overlaps_iff, hax, hby]
    exact ⟨hbx, hay⟩
  · rw [hb₁, hb₂, Box.overlaps_iff] at hov
    refine ⟨lo₁, hlo₁, lo₂, hlo₂, ?_⟩
    rw [Box.unitSquare_overlaps_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hov.2.2.2.2.1], by linarith [hov.2.2.2.2.2.1]⟩,
      ⟨by linarith [hov.2.2.2.2.2.2.1], by linarith [hov.2.2.2.2.2.2.2]⟩⟩

private theorem expansionBox_not_overlaps_of_progress_zero {S : Shape}
    (ops : OpSystem S) (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    (hnc : ¬ HasCycleCollisionAt ops t₀ t)
    {u v : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand)
    {c_e : Fin ops.numCouplings} (hc : ops.coupling u v = some c_e)
    (h0 : progress (t₀ c_e) t = 0) (B : Box) :
    ¬ (entityBox ops t₀ t S.anchor (.exp u v hlt hexp)).Overlaps B := by
  intro hov
  have hadj := S.adj_grid (ops.op_adj u v (by simp [hexp]))
  have ⟨⟨hpv1, hpv2⟩, _⟩ := expansionBox_at_progress ops t₀ t hnc hlt hexp hc
  rw [h0] at hpv1 hpv2
  rw [entityBox_exp, expansionBox_eq, Box.overlaps_iff] at hov
  rcases gridAdj_cases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; rw [hpv1] at hov; simp [hx] at hov
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    rw [hpv1] at hov; simp [hx] at hov
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    simp only [h3, ↓reduceIte] at hov; rw [hpv2] at hov; simp [hy] at hov
  · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
    have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
    have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
    simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
    simp only [h3, ↓reduceIte] at hov; rw [hpv2] at hov; simp [hy] at hov

private theorem expansionBox_not_overlaps_endpoints {S : Shape} (ops : OpSystem S)
    (t₀ : ContinuousSchedule ops.numCouplings) (t : ℝ)
    {u v : Fin S.n} (hlt : u < v) (hexp : ops.op u v = some .expand) :
    ¬ (Box.unitSquare (nodePosAt ops t₀ t S.anchor u)).Overlaps
        (entityBox ops t₀ t S.anchor (.exp u v hlt hexp)) ∧
    ¬ (Box.unitSquare (nodePosAt ops t₀ t S.anchor v)).Overlaps
        (entityBox ops t₀ t S.anchor (.exp u v hlt hexp)) := by
  have hadj := S.adj_grid (ops.op_adj u v (by simp [hexp]))
  constructor
  · intro hov
    rw [entityBox_exp, expansionBox_eq, Box.overlaps_iff] at hov
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
      Box.unitSquare_yMax] at hov
    rcases gridAdj_cases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; linarith [hov.2.2.2.2.2.1]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      linarith [hov.2.2.2.2.1]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
      have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      simp only [h3, ↓reduceIte] at hov; linarith [hov.2.2.2.2.2.2.2]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
      have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      simp only [h3, ↓reduceIte] at hov; linarith [hov.2.2.2.2.2.2.1]
  · intro hov
    rw [entityBox_exp, expansionBox_eq, Box.overlaps_iff] at hov
    simp only [Box.unitSquare_xMin, Box.unitSquare_xMax, Box.unitSquare_yMin,
      Box.unitSquare_yMax] at hov
    rcases gridAdj_cases hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · have h1 : (S.pos v).1 = (S.pos u).1 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; linarith [hov.2.2.2.2.1]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 = (S.pos v).1 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      linarith [hov.2.2.2.2.2.1]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
      have h3 : (S.pos v).2 = (S.pos u).2 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      simp only [h3, ↓reduceIte] at hov; linarith [hov.2.2.2.2.2.2.1]
    · have h1 : (S.pos v).1 ≠ (S.pos u).1 + 1 := by omega
      have h2 : (S.pos u).1 ≠ (S.pos v).1 + 1 := by omega
      have h3 : (S.pos v).2 ≠ (S.pos u).2 + 1 := by omega
      simp only [h1, ↓reduceIte] at hov; simp only [h2, ↓reduceIte] at hov
      simp only [h3, ↓reduceIte] at hov; linarith [hov.2.2.2.2.2.2.2]

private theorem exp_not_contract_with_endpoint {S : Shape} (ops : OpSystem S)
    {u v : Fin S.n} (hexp : ops.op u v = some .expand) (w : Fin S.n) :
    ops.op u w ≠ some .contract ∧ ops.op v w ≠ some .contract := by
  constructor <;> intro hcon
  · have hvw := ops.node_disjoint u v w (by simp [hexp]) (by simp [hcon])
    subst hvw; rw [hexp] at hcon; cases hcon
  · have huw := ops.node_disjoint v u w (by rw [ops.op_symm]; simp [hexp]) (by simp [hcon])
    subst huw; rw [ops.op_symm, hexp] at hcon; cases hcon

private theorem discrete_prefix_realize_dir {k : ℕ} (f : Fin k → ℕ)
    (L : List (Fin k)) (hnd : L.Nodup) (lam : ℝ)
    (h0 : 0 ≤ lam) (hhi : lam ≤ ((L.map f).sum : ℝ)) :
    (∃ A : Finset (Fin k), (∀ c ∈ A, c ∈ L) ∧ (∑ c ∈ A, (f c : ℝ)) = lam) ∨
    (∃ A : Finset (Fin k), ∃ c' ∈ L, c' ∉ A ∧ 0 < f c' ∧ (∀ c ∈ A, c ∈ L) ∧
      ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (∑ c ∈ A, (f c : ℝ)) + α * (f c' : ℝ) = lam) := by
  induction L generalizing lam with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero] at hhi
    left; refine ⟨∅, by simp, by simp; linarith⟩
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, Nat.cast_add] at hhi
    by_cases hle : lam ≤ (f a : ℝ)
    · by_cases hzero : lam = 0
      · left; exact ⟨∅, by simp, by simp [hzero]⟩
      · by_cases heq : lam = (f a : ℝ)
        · left; exact ⟨{a}, by simp, by simp [heq]⟩
        · right
          have hlam_pos : 0 < lam := lt_of_le_of_ne h0 (Ne.symm hzero)
          have hlam_lt : lam < (f a : ℝ) := lt_of_le_of_ne hle heq
          have hpos : (0 : ℝ) < (f a : ℝ) := lt_trans hlam_pos hlam_lt
          have hf_pos : 0 < f a := by exact_mod_cast hpos
          refine ⟨∅, a, List.mem_cons_self .., by simp, hf_pos, by simp, lam / (f a : ℝ),
            div_pos hlam_pos hpos, (div_lt_one hpos).mpr hlam_lt, ?_⟩
          simp [div_mul_cancel₀ _ (ne_of_gt hpos)]
    · push Not at hle
      rcases ih hnd.2 (lam - (f a : ℝ)) (by linarith) (by linarith) with
        ⟨A, hA, hsum⟩ | ⟨A, c', hc', hnot, hfpos, hA, α, hα0, hα1, hsum⟩
      · left
        have ha_not : a ∉ A := fun hm => hnd.1 (hA a hm)
        refine ⟨insert a A, fun c hc => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hA c hc')
        · rw [Finset.sum_insert ha_not]; linarith
      · right
        have ha_not : a ∉ A := fun hm => hnd.1 (hA a hm)
        have hac' : c' ≠ a := fun h => hnd.1 (h ▸ hc')
        refine ⟨insert a A, c', List.mem_cons_of_mem _ hc',
          by simp [hac', hnot], hfpos, fun c hc => ?_, α, hα0, hα1, ?_⟩
        · rcases Finset.mem_insert.mp hc with rfl | hc''
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hA c hc'')
        · rw [Finset.sum_insert ha_not]; linarith

/-- **General Discrete-Time Collision Characterization (Cycle-Collision-Free Shapes)**:
for any connected shape `S` whose operations cannot cause a cycle collision and any family of walks
`pOf u v`, `HasDiscreteCollidingSchedule ops` holds iff some non-contracting pair of distinct
entities `(e₁, e₂)` satisfies `DiscreteVecCollides` along `pOf e₁.base e₂.base`. -/
theorem discrete_general_hasColliding_iff {S : Shape} (ops : OpSystem S)
    (hnc_all : ∀ t₀ t, ¬ HasCycleCollisionAt ops t₀ t)
    (pOf : ∀ u v : Fin S.n, S.adj.Walk u v) :
    HasDiscreteCollidingSchedule ops ↔
      ∃ e₁ e₂ : Entity ops, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
        DiscreteVecCollides (fun c => ops.walkCouplingDelta c (pOf e₁.base e₂.base))
          (S.pos e₁.base) e₁.offset e₁.req (S.pos e₂.base) e₂.offset e₂.req := by
  classical
  constructor
  · rintro ⟨d, t, hcyc | ⟨e₁, e₂, hne, hncp, hov⟩⟩
    · exact absurd hcyc (hnc_all d.toContinuous t)
    have hnc := hnc_all d.toContinuous t
    let A_t : Finset (Fin ops.numCouplings) :=
      Finset.univ.filter fun c => (d.1 c : ℝ) + 1 ≤ t
    have hprog_done : ∀ c ∈ A_t, progress (d.toContinuous c) t = 1 := by
      intro c hc
      have h1 : (d.1 c : ℝ) + 1 ≤ t := (Finset.mem_filter.mp hc).2
      rw [progress_eq_max, DiscreteSchedule.toContinuous_apply]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    have hactive_uniq : ∀ c₁ c₂ : Fin ops.numCouplings,
        0 < progress (d.toContinuous c₁) t → progress (d.toContinuous c₁) t < 1 →
        0 < progress (d.toContinuous c₂) t → progress (d.toContinuous c₂) t < 1 →
        c₁ = c₂ := by
      intro c₁ c₂ hp1_0 hp1_1 hp2_0 hp2_1
      rw [progress_eq_max, DiscreteSchedule.toContinuous_apply] at hp1_0 hp1_1 hp2_0 hp2_1
      have h1a : (d.1 c₁ : ℝ) < t := by
        by_contra hle; push Not at hle
        have : min 1 (t - (d.1 c₁ : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
        linarith [max_le (le_refl (0 : ℝ)) this]
      have h1b : t < (d.1 c₁ : ℝ) + 1 := by
        by_contra hge; push Not at hge
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)] at hp1_1; linarith
      have h2a : (d.1 c₂ : ℝ) < t := by
        by_contra hle; push Not at hle
        have : min 1 (t - (d.1 c₂ : ℝ)) ≤ 0 := le_trans (min_le_right _ _) (by linarith)
        linarith [max_le (le_refl (0 : ℝ)) this]
      have h2b : t < (d.1 c₂ : ℝ) + 1 := by
        by_contra hge; push Not at hge
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)] at hp2_1; linarith
      have hz1 : d.1 c₁ < d.1 c₂ + 1 := by
        exact_mod_cast (by linarith : (d.1 c₁ : ℝ) < (d.1 c₂ : ℝ) + 1)
      have hz2 : d.1 c₂ < d.1 c₁ + 1 := by
        exact_mod_cast (by linarith : (d.1 c₂ : ℝ) < (d.1 c₁ : ℝ) + 1)
      exact d.2 (by omega)
    have hprog_lt_one_not_mem : ∀ c, progress (d.toContinuous c) t < 1 → c ∉ A_t := by
      intro c hlt hm; linarith [hprog_done c hm]
    have hprog_eq_one_mem : ∀ c, progress (d.toContinuous c) t = 1 → c ∈ A_t := by
      intro c h1
      simp only [A_t, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [progress_eq_max, DiscreteSchedule.toContinuous_apply] at h1
      by_contra hlt; push Not at hlt
      have hmin : min 1 (t - (d.1 c : ℝ)) < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hmax : max 0 (min 1 (t - (d.1 c : ℝ))) < 1 := max_lt (by norm_num) hmin
      linarith
    have hred : ∃ f₁ f₂ : Entity ops, f₁ ≠ f₂ ∧ ¬ f₁.IsContractingPair f₂ ∧
        pairReqSet f₁ f₂ ⊆ A_t ∧
        (Box.unitSquare ((nodePosAt ops d.toContinuous t S.anchor f₁.base).1 + (f₁.offset.1 : ℝ),
          (nodePosAt ops d.toContinuous t S.anchor f₁.base).2 + (f₁.offset.2 : ℝ))).Overlaps
        (Box.unitSquare ((nodePosAt ops d.toContinuous t S.anchor f₂.base).1 + (f₂.offset.1 : ℝ),
          (nodePosAt ops d.toContinuous t S.anchor f₂.base).2 + (f₂.offset.2 : ℝ))) := by
      have hgetC : ∀ u v, ops.op u v = some .expand → ∃ c, ops.coupling u v = some c := by
        intro u v hexp
        exact Option.isSome_iff_exists.mp ((ops.coupling_isSome_iff u v).mpr (by simp [hexp]))
      cases e₁ with
      | orig v₁ =>
        cases e₂ with
        | orig v₂ =>
          refine ⟨.orig v₁, .orig v₂, hne, hncp, by simp [pairReqSet, Entity.req], ?_⟩
          simpa [Entity.base, Entity.offset] using hov
        | exp u₂ v₂ hlt₂ hexp₂ =>
          rcases hgetC u₂ v₂ hexp₂ with ⟨c₂, hc₂⟩
          rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c₂) t) with hlt | h1
          · rw [entityBox_orig] at hov
            have hne_ends := expansionBox_not_overlaps_endpoints ops d.toContinuous t hlt₂ hexp₂
            rcases unitSquare_overlaps_expanding_imp_endpoint ops d.toContinuous t hnc hlt₂ hexp₂
                hc₂ hlt _ hov with hlo | hhi
            · have hne' : v₁ ≠ u₂ := fun h => hne_ends.1 (h ▸ hov)
              refine ⟨.orig v₁, .orig u₂, fun h => hne' (Entity.orig.inj h), ?_,
                by simp [pairReqSet, Entity.req], by simpa [Entity.base, Entity.offset] using hlo⟩
              simp only [Entity.isContractingPair_orig_orig]
              rw [ops.op_symm]; exact (exp_not_contract_with_endpoint ops hexp₂ v₁).1
            · have hne' : v₁ ≠ v₂ := fun h => hne_ends.2 (h ▸ hov)
              refine ⟨.orig v₁, .orig v₂, fun h => hne' (Entity.orig.inj h), ?_,
                by simp [pairReqSet, Entity.req], by simpa [Entity.base, Entity.offset] using hhi⟩
              simp only [Entity.isContractingPair_orig_orig]
              rw [ops.op_symm]; exact (exp_not_contract_with_endpoint ops hexp₂ v₁).2
          · have hbox2 := (expansionBox_at_progress ops d.toContinuous t hnc hlt₂ hexp₂ hc₂).2 h1
            refine ⟨.orig v₁, .exp u₂ v₂ hlt₂ hexp₂, hne, hncp, ?_, ?_⟩
            · intro c hc; simp only [pairReqSet, Entity.req, hc₂, List.mem_toFinset,
                Option.toList_none, List.nil_append, Option.toList_some, List.mem_singleton] at hc
              subst hc; exact hprog_eq_one_mem _ h1
            · rw [entityBox_orig, hbox2] at hov
              simpa [Entity.base, Entity.offset] using hov
      | exp u₁ v₁ hlt₁ hexp₁ =>
        rcases hgetC u₁ v₁ hexp₁ with ⟨c₁, hc₁⟩
        cases e₂ with
        | orig v₂ =>
          rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c₁) t) with hlt | h1
          · rw [entityBox_orig] at hov
            have hne_ends := expansionBox_not_overlaps_endpoints ops d.toContinuous t hlt₁ hexp₁
            rcases unitSquare_overlaps_expanding_imp_endpoint ops d.toContinuous t hnc hlt₁ hexp₁
                hc₁ hlt _ hov.symm with hlo | hhi
            · have hne' : u₁ ≠ v₂ := fun h => hne_ends.1 (h ▸ hov.symm)
              refine ⟨.orig u₁, .orig v₂, fun h => hne' (Entity.orig.inj h),
                (exp_not_contract_with_endpoint ops hexp₁ v₂).1,
                by simp [pairReqSet, Entity.req],
                by simpa [Entity.base, Entity.offset] using hlo.symm⟩
            · have hne' : v₁ ≠ v₂ := fun h => hne_ends.2 (h ▸ hov.symm)
              refine ⟨.orig v₁, .orig v₂, fun h => hne' (Entity.orig.inj h),
                (exp_not_contract_with_endpoint ops hexp₁ v₂).2,
                by simp [pairReqSet, Entity.req],
                by simpa [Entity.base, Entity.offset] using hhi.symm⟩
          · have hbox1 := (expansionBox_at_progress ops d.toContinuous t hnc hlt₁ hexp₁ hc₁).2 h1
            refine ⟨.exp u₁ v₁ hlt₁ hexp₁, .orig v₂, hne, hncp, ?_, ?_⟩
            · intro c hc; simp only [pairReqSet, Entity.req, hc₁, List.mem_toFinset,
                Option.toList_none, List.append_nil, Option.toList_some, List.mem_singleton] at hc
              subst hc; exact hprog_eq_one_mem _ h1
            · rw [hbox1, entityBox_orig] at hov
              simpa [Entity.base, Entity.offset] using hov
        | exp u₂ v₂ hlt₂ hexp₂ =>
          rcases hgetC u₂ v₂ hexp₂ with ⟨c₂, hc₂⟩
          have hdisj_ends : ∀ a ∈ ({u₁, v₁} : Finset (Fin S.n)),
              ∀ b ∈ ({u₂, v₂} : Finset (Fin S.n)), a ≠ b := by
            intro a ha b hb hab
            subst hab
            have h1 : a = u₁ ∨ a = v₁ := by simpa using ha
            have h2 : a = u₂ ∨ a = v₂ := by simpa using hb
            have hpair_eq : u₁ = u₂ ∧ v₁ = v₂ := by
              rcases h1 with rfl | rfl <;> rcases h2 with hEq | hEq
              · subst hEq
                exact ⟨rfl, ops.node_disjoint a v₁ v₂ (by simp [hexp₁]) (by simp [hexp₂])⟩
              · subst hEq
                have h := ops.node_disjoint a v₁ u₂ (by simp [hexp₁])
                  (by rw [ops.op_symm]; simp [hexp₂])
                omega
              · subst hEq
                have h := ops.node_disjoint a u₁ v₂ (by rw [ops.op_symm]; simp [hexp₁])
                  (by simp [hexp₂])
                omega
              · subst hEq
                exact ⟨ops.node_disjoint a u₁ u₂ (by rw [ops.op_symm]; simp [hexp₁])
                  (by rw [ops.op_symm]; simp [hexp₂]), rfl⟩
            exact hne (by rcases hpair_eq with ⟨rfl, rfl⟩; rfl)
          rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c₁) t) with hlt1 | h1
          · rcases lt_or_eq_of_le (progress_nonneg (d.toContinuous c₁) t) with hpos1 | h01
            · rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c₂) t) with hlt2 | h2
              · rcases lt_or_eq_of_le (progress_nonneg (d.toContinuous c₂) t) with hpos2 | h02
                · have hceq : c₁ = c₂ := hactive_uniq c₁ c₂ hpos1 hlt1 hpos2 hlt2
                  subst hceq
                  rcases two_expanding_overlaps_imp_orig ops d.toContinuous t hnc hlt₁ hexp₁
                      hlt₂ hexp₂ hc₁ hc₂ hlt1 hov with ⟨a, ha, b, hb, hov_ab⟩
                  have hab_ne := hdisj_ends a ha b hb
                  have hnc_ab : ops.op a b ≠ some .contract := by
                    rcases (by simpa using ha : a = u₁ ∨ a = v₁) with rfl | rfl
                    · exact (exp_not_contract_with_endpoint ops hexp₁ b).1
                    · exact (exp_not_contract_with_endpoint ops hexp₁ b).2
                  exact ⟨.orig a, .orig b, fun h => hab_ne (Entity.orig.inj h), hnc_ab,
                    by simp [pairReqSet, Entity.req],
                    by simpa [Entity.base, Entity.offset] using hov_ab⟩
                · exact absurd hov.symm (expansionBox_not_overlaps_of_progress_zero ops
                    d.toContinuous t hnc hlt₂ hexp₂ hc₂ h02.symm _)
              · have hbox2 :=
                  (expansionBox_at_progress ops d.toContinuous t hnc hlt₂ hexp₂ hc₂).2 h2
                rw [hbox2] at hov
                rcases unitSquare_overlaps_expanding_imp_endpoint ops d.toContinuous t hnc
                    hlt₁ hexp₁ hc₁ hlt1 _ hov.symm with hlo | hhi
                · refine ⟨.orig u₁, .exp u₂ v₂ hlt₂ hexp₂, by simp,
                    by simp, ?_,
                    by simpa [Entity.base, Entity.offset] using hlo.symm⟩
                  intro c hc; simp only [pairReqSet, Entity.req, hc₂, List.mem_toFinset,
                    Option.toList_none, List.nil_append, Option.toList_some,
                    List.mem_singleton] at hc
                  subst hc; exact hprog_eq_one_mem _ h2
                · refine ⟨.orig v₁, .exp u₂ v₂ hlt₂ hexp₂, by simp,
                    by simp, ?_,
                    by simpa [Entity.base, Entity.offset] using hhi.symm⟩
                  intro c hc; simp only [pairReqSet, Entity.req, hc₂, List.mem_toFinset,
                    Option.toList_none, List.nil_append, Option.toList_some,
                    List.mem_singleton] at hc
                  subst hc; exact hprog_eq_one_mem _ h2
            · exact absurd hov (expansionBox_not_overlaps_of_progress_zero ops
                d.toContinuous t hnc hlt₁ hexp₁ hc₁ h01.symm _)
          · have hbox1 := (expansionBox_at_progress ops d.toContinuous t hnc hlt₁ hexp₁ hc₁).2 h1
            rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c₂) t) with hlt2 | h2
            · rw [hbox1] at hov
              rcases unitSquare_overlaps_expanding_imp_endpoint ops d.toContinuous t hnc
                  hlt₂ hexp₂ hc₂ hlt2 _ hov with hlo | hhi
              · refine ⟨.exp u₁ v₁ hlt₁ hexp₁, .orig u₂, by simp,
                  by simp, ?_,
                  by simpa [Entity.base, Entity.offset] using hlo⟩
                intro c hc; simp only [pairReqSet, Entity.req, hc₁, List.mem_toFinset,
                  Option.toList_none, List.append_nil, Option.toList_some,
                  List.mem_singleton] at hc
                subst hc; exact hprog_eq_one_mem _ h1
              · refine ⟨.exp u₁ v₁ hlt₁ hexp₁, .orig v₂, by simp,
                  by simp, ?_,
                  by simpa [Entity.base, Entity.offset] using hhi⟩
                intro c hc; simp only [pairReqSet, Entity.req, hc₁, List.mem_toFinset,
                  Option.toList_none, List.append_nil, Option.toList_some,
                  List.mem_singleton] at hc
                subst hc; exact hprog_eq_one_mem _ h1
            · have hbox2 :=
                (expansionBox_at_progress ops d.toContinuous t hnc hlt₂ hexp₂ hc₂).2 h2
              refine ⟨.exp u₁ v₁ hlt₁ hexp₁, .exp u₂ v₂ hlt₂ hexp₂, hne, hncp, ?_, ?_⟩
              · intro c hc; simp only [pairReqSet, Entity.req, hc₁, hc₂, List.mem_toFinset,
                  Option.toList_some, List.mem_append, List.mem_singleton] at hc
                rcases hc with rfl | rfl
                · exact hprog_eq_one_mem _ h1
                · exact hprog_eq_one_mem _ h2
              · rw [hbox1, hbox2] at hov
                simpa [Entity.base, Entity.offset] using hov
    rcases hred with ⟨f₁, f₂, hf_ne, hf_ncp, hreq_sub, hf_ov⟩
    refine ⟨f₁, f₂, hf_ne, hf_ncp, ?_⟩
    rw [Box.unitSquare_overlaps_iff] at hf_ov
    have hsub := nodePosAt_sub_eq ops d.toContinuous t hnc S.anchor f₁.base f₂.base
      (pOf f₁.base f₂.base)
    set reqSet := (f₁.req.toList ++ f₂.req.toList).toFinset
    change reqSet ⊆ A_t at hreq_sub
    set vec : Fin ops.numCouplings → GridPos :=
      fun c => ops.walkCouplingDelta c (pOf f₁.base f₂.base)
    set baseOff : GridPos :=
      vecSub (vecAdd (S.pos f₂.base) f₂.offset) (vecAdd (S.pos f₁.base) f₁.offset)
    have hdiff1 : ((baseOff.1 : ℝ) + (walkDisp ops d.toContinuous t
        (pOf f₁.base f₂.base)).1) =
        ((nodePosAt ops d.toContinuous t S.anchor f₂.base).1 + (f₂.offset.1 : ℝ)) -
        ((nodePosAt ops d.toContinuous t S.anchor f₁.base).1 + (f₁.offset.1 : ℝ)) := by
      simp only [baseOff, vecSub_fst, vecAdd_fst]; push_cast at hsub ⊢; linarith [hsub.1]
    have hdiff2 : ((baseOff.2 : ℝ) + (walkDisp ops d.toContinuous t
        (pOf f₁.base f₂.base)).2) =
        ((nodePosAt ops d.toContinuous t S.anchor f₂.base).2 + (f₂.offset.2 : ℝ)) -
        ((nodePosAt ops d.toContinuous t S.anchor f₁.base).2 + (f₁.offset.2 : ℝ)) := by
      simp only [baseOff, vecSub_snd, vecAdd_snd]; push_cast at hsub ⊢; linarith [hsub.2]
    have hlt1 : |(baseOff.1 : ℝ) +
        (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).1| < 1 := by
      rw [hdiff1, abs_sub_comm]; exact hf_ov.1
    have hlt2 : |(baseOff.2 : ℝ) +
        (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).2| < 1 := by
      rw [hdiff2, abs_sub_comm]; exact hf_ov.2
    by_cases hexAct : ∃ cStar, 0 < progress (d.toContinuous cStar) t ∧
        progress (d.toContinuous cStar) t < 1 ∧ vec cStar ≠ (0, 0)
    · rcases hexAct with ⟨cStar, hposS, hltS, hvecS⟩
      have hcStar_not_At : cStar ∉ A_t := hprog_lt_one_not_mem cStar hltS
      have hcStar_not_req : cStar ∉ reqSet := fun hm => hcStar_not_At (hreq_sub hm)
      set dir := posDirOf (vec cStar)
      let A_other := (A_t \ reqSet).filter fun c => vec c = (0, 0) ∨ posDirOf (vec c) ≠ dir
      let A_dir := (A_t \ reqSet).filter fun c => vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir
      let allDir := Finset.univ.filter fun c =>
        c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir
      have hA_other_disj : Disjoint A_other reqSet := by
        rw [Finset.disjoint_left]
        intro c hc; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2
      right
      refine ⟨dir, ⟨cStar, hcStar_not_req, hvecS, rfl⟩, A_other, hA_other_disj, ?_, ?_⟩
      · intro c hc hne0
        rcases (Finset.mem_filter.mp hc).2 with h0 | hne'
        · exact absurd h0 hne0
        · exact hne'
      · rw [segHitsUnitSquare_iff]
        let lam : ℝ := (∑ c ∈ A_dir, (posMultOf (vec c) : ℝ)) +
          progress (d.toContinuous cStar) t * (posMultOf (vec cStar) : ℝ)
        have hlam0 : 0 ≤ lam := by
          dsimp only [lam]
          have h1 : (0 : ℝ) ≤ ∑ c ∈ A_dir, (posMultOf (vec c) : ℝ) :=
            Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          have h2 : (0 : ℝ) ≤ progress (d.toContinuous cStar) t * (posMultOf (vec cStar) : ℝ) :=
            mul_nonneg (le_of_lt hposS) (Nat.cast_nonneg _)
          linarith
        have hlam_le : lam ≤ ((∑ c ∈ allDir, posMultOf (vec c) : ℕ) : ℝ) := by
          have hsub_dir : insert cStar A_dir ⊆ allDir := by
            intro c hc
            simp only [Finset.mem_insert, allDir, Finset.mem_filter, Finset.mem_univ, true_and]
              at hc ⊢
            rcases hc with rfl | hc
            · exact ⟨hcStar_not_req, hvecS, rfl⟩
            · exact ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2,
                (Finset.mem_filter.mp hc).2⟩
          have hcStar_not_Adir : cStar ∉ A_dir := fun hm =>
            hcStar_not_At (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1
          have hsum_le : (∑ c ∈ insert cStar A_dir, (posMultOf (vec c) : ℝ)) ≤
              (∑ c ∈ allDir, (posMultOf (vec c) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_dir fun _ _ _ => Nat.cast_nonneg _
          rw [Finset.sum_insert hcStar_not_Adir] at hsum_le
          have hlt_step : progress (d.toContinuous cStar) t * (posMultOf (vec cStar) : ℝ) ≤
              (posMultOf (vec cStar) : ℝ) := by
            have := Nat.cast_nonneg (α := ℝ) (posMultOf (vec cStar))
            nlinarith
          rw [Nat.cast_sum]
          dsimp only [lam]; linarith
        have hwalk_eq :
            (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).1 =
              ((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) + ((∑ c ∈ A_other, (vec c).1 : ℤ) : ℝ) +
                lam * (dir.1 : ℝ) ∧
            (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).2 =
              ((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) + ((∑ c ∈ A_other, (vec c).2 : ℤ) : ℝ) +
                lam * (dir.2 : ℝ) := by
          have hsplit_sum : ∀ coord : GridPos → ℤ,
              (∀ c, c ∈ A_dir → (coord (vec c) : ℝ) = (posMultOf (vec c) : ℝ) * (coord dir : ℝ)) →
              (coord (vec cStar) : ℝ) = (posMultOf (vec cStar) : ℝ) * (coord dir : ℝ) →
              (∑ c : Fin ops.numCouplings,
                progress (d.toContinuous c) t * (coord (vec c) : ℝ)) =
              ((∑ c ∈ reqSet, coord (vec c) : ℤ) : ℝ) +
              ((∑ c ∈ A_other, coord (vec c) : ℤ) : ℝ) + lam * (coord dir : ℝ) := by
            intro coord hAdir_mul hcS_mul
            have hactive_only : ∀ c, c ∉ insert cStar A_t →
                progress (d.toContinuous c) t * (coord (vec c) : ℝ) = 0 := by
              intro c hc
              simp only [Finset.mem_insert, not_or] at hc
              rcases lt_or_eq_of_le (progress_nonneg (d.toContinuous c) t) with hpos | h0
              · rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c) t) with hlt | h1
                · exact absurd (hactive_uniq c cStar hpos hlt hposS hltS) hc.1
                · exact absurd (hprog_eq_one_mem c h1) hc.2
              · rw [← h0, zero_mul]
            rw [← Finset.sum_subset (Finset.subset_univ (insert cStar A_t))
                (fun c _ hc => hactive_only c hc),
              Finset.sum_insert hcStar_not_At]
            have hAt_eq : A_t = reqSet ∪ (A_other ∪ A_dir) := by
              ext c
              simp only [Finset.mem_union, A_other, A_dir, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · intro hc
                by_cases hr : c ∈ reqSet
                · exact Or.inl hr
                · right
                  by_cases h0 : vec c = (0, 0)
                  · left; exact ⟨⟨hc, hr⟩, Or.inl h0⟩
                  · by_cases hd : posDirOf (vec c) = dir
                    · right; exact ⟨⟨hc, hr⟩, h0, hd⟩
                    · left; exact ⟨⟨hc, hr⟩, Or.inr hd⟩
              · rintro (hr | ⟨⟨hc, _⟩, _⟩ | ⟨⟨hc, _⟩, _⟩)
                · exact hreq_sub hr
                · exact hc
                · exact hc
            have hdisj1 : Disjoint reqSet (A_other ∪ A_dir) := by
              rw [Finset.disjoint_right]
              intro c hc
              rcases Finset.mem_union.mp hc with h | h
              · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
              · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
            have hdisj2 : Disjoint A_other A_dir := by
              rw [Finset.disjoint_left]
              intro c h1 h2
              rcases (Finset.mem_filter.mp h1).2 with h0 | hne'
              · exact (Finset.mem_filter.mp h2).2.1 h0
              · exact hne' (Finset.mem_filter.mp h2).2.2
            have hAt_done : ∑ c ∈ A_t, progress (d.toContinuous c) t * (coord (vec c) : ℝ) =
                ∑ c ∈ A_t, (coord (vec c) : ℝ) :=
              Finset.sum_congr rfl fun c hc => by rw [hprog_done c hc, one_mul]
            rw [hAt_done, hAt_eq, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
            have hAdir_eq : (∑ c ∈ A_dir, (coord (vec c) : ℝ)) =
                (∑ c ∈ A_dir, (posMultOf (vec c) : ℝ)) * (coord dir : ℝ) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl hAdir_mul
            rw [hAdir_eq, hcS_mul, Int.cast_sum, Int.cast_sum]
            dsimp only [lam]; ring
          constructor
          · rw [walkDisp_fst]
            exact hsplit_sum Prod.fst
              (fun c hc => by
                have h := (posDirOf_mul_gcd (Finset.mem_filter.mp hc).2.1).2.1
                rw [(Finset.mem_filter.mp hc).2.2] at h; exact_mod_cast h)
              (by exact_mod_cast (posDirOf_mul_gcd hvecS).2.1)
          · rw [walkDisp_snd]
            exact hsplit_sum Prod.snd
              (fun c hc => by
                have h := (posDirOf_mul_gcd (Finset.mem_filter.mp hc).2.1).2.2
                rw [(Finset.mem_filter.mp hc).2.2] at h; exact_mod_cast h)
              (by exact_mod_cast (posDirOf_mul_gcd hvecS).2.2)
        refine ⟨lam, hlam0, hlam_le, ?_, ?_⟩
        · simp only [vecAdd_fst, Int.cast_add]
          change |(baseOff.1 : ℝ) + (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) +
            ((∑ c ∈ A_other, (vec c).1 : ℤ) : ℝ)) + lam * (dir.1 : ℝ)| < 1
          have heq : (baseOff.1 : ℝ) + (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) +
              ((∑ c ∈ A_other, (vec c).1 : ℤ) : ℝ)) + lam * (dir.1 : ℝ) =
              (baseOff.1 : ℝ) +
                (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).1 := by
            rw [hwalk_eq.1]; ring
          rw [heq]; exact hlt1
        · simp only [vecAdd_snd, Int.cast_add]
          change |(baseOff.2 : ℝ) + (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) +
            ((∑ c ∈ A_other, (vec c).2 : ℤ) : ℝ)) + lam * (dir.2 : ℝ)| < 1
          have heq : (baseOff.2 : ℝ) + (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) +
              ((∑ c ∈ A_other, (vec c).2 : ℤ) : ℝ)) + lam * (dir.2 : ℝ) =
              (baseOff.2 : ℝ) +
                (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).2 := by
            rw [hwalk_eq.2]; ring
          rw [heq]; exact hlt2
    · push Not at hexAct
      left
      refine ⟨A_t \ reqSet, disjoint_sdiff_self_left, ?_⟩
      have hwalk_int :
          (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).1 =
            ((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) + ((∑ c ∈ A_t \ reqSet, (vec c).1 : ℤ) : ℝ) ∧
          (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).2 =
            ((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) + ((∑ c ∈ A_t \ reqSet, (vec c).2 : ℤ) : ℝ) := by
        have hgen : ∀ coord : GridPos → ℤ, coord (0, 0) = 0 →
            (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) t * (coord (vec c) : ℝ)) =
            ((∑ c ∈ reqSet, coord (vec c) : ℤ) : ℝ) +
              ((∑ c ∈ A_t \ reqSet, coord (vec c) : ℤ) : ℝ) := by
          intro coord h0
          rw [← Finset.sum_subset (Finset.subset_univ A_t)]
          · have h1 : (∑ c ∈ A_t, progress (d.toContinuous c) t * (coord (vec c) : ℝ)) =
                (∑ c ∈ A_t, (coord (vec c) : ℝ)) :=
              Finset.sum_congr rfl fun c hc => by rw [hprog_done c hc, one_mul]
            have hdisj_rs : Disjoint reqSet (A_t \ reqSet) := disjoint_sdiff_self_right
            rw [h1]
            conv_lhs => rw [← Finset.union_sdiff_of_subset hreq_sub]
            rw [Finset.sum_union hdisj_rs, Int.cast_sum, Int.cast_sum]
          · intro c _ hc
            rcases lt_or_eq_of_le (progress_nonneg (d.toContinuous c) t) with hpos | hz
            · rcases lt_or_eq_of_le (progress_le_one (d.toContinuous c) t) with hlt | h1
              · rw [hexAct c hpos hlt, h0, Int.cast_zero, mul_zero]
              · exact absurd (hprog_eq_one_mem c h1) hc
            · rw [← hz, zero_mul]
        exact ⟨by rw [walkDisp_fst]; exact hgen Prod.fst rfl,
          by rw [walkDisp_snd]; exact hgen Prod.snd rfl⟩
      have hq1 : ((vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
          (∑ c ∈ A_t \ reqSet, (vec c).1, ∑ c ∈ A_t \ reqSet, (vec c).2))).1 : ℝ) =
          (baseOff.1 : ℝ) + (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).1 := by
        simp only [vecAdd_fst, Int.cast_add]; rw [hwalk_int.1]
      have hq2 : ((vecAdd baseOff (vecAdd (∑ c ∈ reqSet, (vec c).1, ∑ c ∈ reqSet, (vec c).2)
          (∑ c ∈ A_t \ reqSet, (vec c).1, ∑ c ∈ A_t \ reqSet, (vec c).2))).2 : ℝ) =
          (baseOff.2 : ℝ) + (walkDisp ops d.toContinuous t (pOf f₁.base f₂.base)).2 := by
        simp only [vecAdd_snd, Int.cast_add]; rw [hwalk_int.2]
      rw [← hq1, abs_lt_one_int_iff] at hlt1
      rw [← hq2, abs_lt_one_int_iff] at hlt2
      exact Prod.ext hlt1 hlt2
  · rintro ⟨e₁, e₂, hne, hncp, hcol⟩
    set reqSet := (e₁.req.toList ++ e₂.req.toList).toFinset
    set vec : Fin ops.numCouplings → GridPos :=
      fun c => ops.walkCouplingDelta c (pOf e₁.base e₂.base)
    set baseOff : GridPos :=
      vecSub (vecAdd (S.pos e₂.base) e₂.offset) (vecAdd (S.pos e₁.base) e₁.offset)
    have hbuild : ∀ (S_done : Finset (Fin ops.numCouplings)) (cOpt : Option (Fin ops.numCouplings))
        (α : ℝ), reqSet ⊆ S_done → (∀ cStar, cOpt = some cStar → cStar ∉ S_done) →
        0 ≤ α → α ≤ 1 →
        |(baseOff.1 : ℝ) + ((∑ c ∈ S_done, (vec c).1 : ℤ) : ℝ) +
          cOpt.elim 0 (fun cStar => α * ((vec cStar).1 : ℝ))| < 1 →
        |(baseOff.2 : ℝ) + ((∑ c ∈ S_done, (vec c).2 : ℤ) : ℝ) +
          cOpt.elim 0 (fun cStar => α * ((vec cStar).2 : ℝ))| < 1 →
        HasDiscreteCollidingSchedule ops := by
      intro S_done cOpt α hreq_s hcOpt hα0 hα1 hx hy
      let d : DiscreteSchedule ops.numCouplings :=
        ⟨fun c => if cOpt = some c then 0
          else if c ∈ S_done then -(c.1 : ℤ) - 2
          else (c.1 : ℤ) + 2, by
          intro a b hab
          dsimp only at hab
          split_ifs at hab with ha0 hb0 ha1 hb1
          · rw [ha0] at hb0; exact Option.some.inj hb0
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)
          · omega
          · omega
          · omega
          · exact Fin.ext (by omega)⟩
      have hprog : ∀ c : Fin ops.numCouplings,
          progress (d.toContinuous c) α =
            if cOpt = some c then α else if c ∈ S_done then 1 else 0 := by
        intro c
        rw [progress_eq_max, DiscreteSchedule.toContinuous_apply]
        dsimp only [d]
        by_cases h0 : cOpt = some c
        · simp only [h0, ↓reduceIte, Int.cast_zero, sub_zero]
          rw [min_eq_right hα1, max_eq_right hα0]
        · simp only [h0, ↓reduceIte]
          by_cases hm : c ∈ S_done
          · simp only [hm, ↓reduceIte]; push_cast
            have hge : (1 : ℝ) ≤ α - (-(c.1 : ℝ) - 2) := by
              linarith [Nat.cast_nonneg (α := ℝ) c.1]
            rw [min_eq_left hge, max_eq_right (by norm_num)]
          · simp only [hm, ↓reduceIte]; push_cast
            have hle : α - ((c.1 : ℝ) + 2) ≤ 0 := by
              linarith [Nat.cast_nonneg (α := ℝ) c.1]
            rw [min_eq_right (by linarith), max_eq_left hle]
      have hdisp_eq : ∀ coord : GridPos → ℤ,
          (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) α * (coord (vec c) : ℝ)) =
            ((∑ c ∈ S_done, coord (vec c) : ℤ) : ℝ) +
              cOpt.elim 0 (fun cStar => α * (coord (vec cStar) : ℝ)) := by
        intro coord
        cases cOpt with
        | none =>
          simp only [Option.elim_none, hprog, reduceCtorEq, ↓reduceIte, add_zero]
          rw [Int.cast_sum, ← Finset.sum_subset (Finset.subset_univ S_done)]
          · exact Finset.sum_congr rfl fun c hc => by simp [hc]
          · intro c _ hc; simp [hc]
        | some cStar =>
          simp only [Option.elim_some]
          have hcStar_not : cStar ∉ S_done := hcOpt cStar rfl
          rw [← Finset.sum_subset (Finset.subset_univ (insert cStar S_done)),
            Finset.sum_insert hcStar_not]
          · simp only [hprog, ↓reduceIte, add_comm]
            congr 1
            rw [Int.cast_sum]
            refine Finset.sum_congr rfl fun c hc => ?_
            have hne' : cStar ≠ c := fun h => hcStar_not (h ▸ hc)
            simp [hne', hc]
          · intro c _ hc
            simp only [Finset.mem_insert, not_or] at hc
            rw [hprog]; simp [Ne.symm hc.1, hc.2]
      have hbox_unit : ∀ e : Entity ops, (∀ c, e.req = some c → c ∈ S_done) →
          entityBox ops d.toContinuous α S.anchor e =
            Box.unitSquare ((nodePosAt ops d.toContinuous α S.anchor e.base).1 + (e.offset.1 : ℝ),
              (nodePosAt ops d.toContinuous α S.anchor e.base).2 + (e.offset.2 : ℝ)) := by
        intro e he
        cases e with
        | orig v => simp [Entity.base, Entity.offset]
        | exp u v hlt hexp =>
          rcases Option.isSome_iff_exists.mp ((ops.coupling_isSome_iff u v).mpr (by simp [hexp]))
            with ⟨c_e, hc_e⟩
          have hmem : c_e ∈ S_done := he c_e hc_e
          have hnot : cOpt ≠ some c_e := fun h => hcOpt c_e h hmem
          have hp1 : progress (d.toContinuous c_e) α = 1 := by rw [hprog]; simp [hnot, hmem]
          simpa [Entity.base, Entity.offset] using
            (expansionBox_at_progress ops d.toContinuous α (hnc_all d.toContinuous α) hlt hexp
              hc_e).2 hp1
      have hreq1 : ∀ c, e₁.req = some c → c ∈ S_done := fun c hc =>
        hreq_s (by simp [reqSet, hc])
      have hreq2 : ∀ c, e₂.req = some c → c ∈ S_done := fun c hc =>
        hreq_s (by simp [reqSet, hc])
      refine ⟨d, α, Or.inr ⟨e₁, e₂, hne, hncp, ?_⟩⟩
      rw [hbox_unit e₁ hreq1, hbox_unit e₂ hreq2, Box.unitSquare_overlaps_iff]
      have hnc := hnc_all d.toContinuous α
      have hsub := nodePosAt_sub_eq ops d.toContinuous α hnc S.anchor e₁.base e₂.base
        (pOf e₁.base e₂.base)
      have hd1 := hdisp_eq Prod.fst
      have hd2 := hdisp_eq Prod.snd
      rw [walkDisp_fst, walkDisp_snd] at hsub
      change (∑ c : Fin ops.numCouplings,
          progress (d.toContinuous c) α * ((vec c).1 : ℝ)) = _ at hd1
      change (∑ c : Fin ops.numCouplings,
          progress (d.toContinuous c) α * ((vec c).2 : ℝ)) = _ at hd2
      rw [show (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) α *
          ((ops.walkCouplingDelta c (pOf e₁.base e₂.base)).1 : ℝ)) =
          (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) α * ((vec c).1 : ℝ)) from rfl,
        show (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) α *
          ((ops.walkCouplingDelta c (pOf e₁.base e₂.base)).2 : ℝ)) =
          (∑ c : Fin ops.numCouplings, progress (d.toContinuous c) α * ((vec c).2 : ℝ)) from rfl,
        hd1, hd2] at hsub
      simp only [baseOff, vecSub_fst, vecSub_snd, vecAdd_fst, vecAdd_snd, Int.cast_sub,
        Int.cast_add] at hsub hx hy
      constructor
      · rw [abs_sub_comm]
        have : ((nodePosAt ops d.toContinuous α S.anchor e₂.base).1 + (e₂.offset.1 : ℝ)) -
            ((nodePosAt ops d.toContinuous α S.anchor e₁.base).1 + (e₁.offset.1 : ℝ)) =
            (((S.pos e₂.base).1 : ℝ) + (e₂.offset.1 : ℝ) -
              (((S.pos e₁.base).1 : ℝ) + (e₁.offset.1 : ℝ))) +
              ((∑ c ∈ S_done, (vec c).1 : ℤ) : ℝ) +
              cOpt.elim 0 (fun cStar => α * ((vec cStar).1 : ℝ)) := by
          linarith [hsub.1]
        rw [this]; exact hx
      · rw [abs_sub_comm]
        have : ((nodePosAt ops d.toContinuous α S.anchor e₂.base).2 + (e₂.offset.2 : ℝ)) -
            ((nodePosAt ops d.toContinuous α S.anchor e₁.base).2 + (e₁.offset.2 : ℝ)) =
            (((S.pos e₂.base).2 : ℝ) + (e₂.offset.2 : ℝ) -
              (((S.pos e₁.base).2 : ℝ) + (e₁.offset.2 : ℝ))) +
              ((∑ c ∈ S_done, (vec c).2 : ℤ) : ℝ) +
              cOpt.elim 0 (fun cStar => α * ((vec cStar).2 : ℝ)) := by
          linarith [hsub.2]
        rw [this]; exact hy
    rcases hcol with ⟨A, hdisj, hq0⟩ | ⟨dir, _, A, hdisj, hA_notdir, hseg⟩
    · apply hbuild (reqSet ∪ A) none 0 Finset.subset_union_left (by simp) (le_refl 0)
        (by norm_num)
      · have h1 := congrArg Prod.fst hq0
        simp only [vecAdd_fst] at h1
        rw [Option.elim_none, Finset.sum_union hdisj.symm, Int.cast_add, add_zero]
        have h1R : ((baseOff.1 + ((∑ c ∈ reqSet, (vec c).1) + (∑ c ∈ A, (vec c).1)) : ℤ) : ℝ) =
            0 := by exact_mod_cast h1
        simp only [Int.cast_add] at h1R
        rw [h1R]; norm_num
      · have h2 := congrArg Prod.snd hq0
        simp only [vecAdd_snd] at h2
        rw [Option.elim_none, Finset.sum_union hdisj.symm, Int.cast_add, add_zero]
        have h2R : ((baseOff.2 + ((∑ c ∈ reqSet, (vec c).2) + (∑ c ∈ A, (vec c).2)) : ℤ) : ℝ) =
            0 := by exact_mod_cast h2
        simp only [Int.cast_add] at h2R
        rw [h2R]; norm_num
    · rw [segHitsUnitSquare_iff] at hseg
      rcases hseg with ⟨lam, hlam0, hlam_le, hx, hy⟩
      set allDir := Finset.univ.filter fun c =>
        c ∉ reqSet ∧ vec c ≠ (0, 0) ∧ posDirOf (vec c) = dir
      let L := allDir.toList
      have hL_nd : L.Nodup := Finset.nodup_toList allDir
      have hL_sum : (L.map (fun c => posMultOf (vec c))).sum =
          ∑ c ∈ allDir, posMultOf (vec c) := by
        unfold Finset.sum; rw [← Finset.coe_toList allDir]; rfl
      rw [← hL_sum] at hlam_le
      have hdisj_dir : ∀ B : Finset (Fin ops.numCouplings), (∀ c ∈ B, c ∈ L) →
          Disjoint (reqSet ∪ A) B := by
        intro B hB
        rw [Finset.disjoint_right]
        intro c hc
        have hcD : c ∈ allDir := Finset.mem_toList.mp (hB c hc)
        rcases (Finset.mem_filter.mp hcD).2 with ⟨hnotR, hne0, hdir⟩
        simp only [Finset.mem_union, not_or]
        exact ⟨hnotR, fun hcA => hA_notdir c hcA hne0 hdir⟩
      have hB_sum : ∀ B : Finset (Fin ops.numCouplings), (∀ c ∈ B, c ∈ L) →
          ((∑ c ∈ B, (vec c).1 : ℤ) : ℝ) = (∑ c ∈ B, (posMultOf (vec c) : ℝ)) * (dir.1 : ℝ) ∧
          ((∑ c ∈ B, (vec c).2 : ℤ) : ℝ) = (∑ c ∈ B, (posMultOf (vec c) : ℝ)) * (dir.2 : ℝ) := by
        intro B hB
        constructor
        · rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcD := (Finset.mem_filter.mp (Finset.mem_toList.mp (hB c hc))).2
          have h := (posDirOf_mul_gcd hcD.2.1).2.1
          rw [hcD.2.2] at h; exact_mod_cast h
        · rw [Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcD := (Finset.mem_filter.mp (Finset.mem_toList.mp (hB c hc))).2
          have h := (posDirOf_mul_gcd hcD.2.1).2.2
          rw [hcD.2.2] at h; exact_mod_cast h
      rcases discrete_prefix_realize_dir (fun c => posMultOf (vec c)) L hL_nd lam hlam0 hlam_le
        with ⟨B, hB, hBsum⟩ | ⟨B, cStar, hcStarL, hcStarNotB, _, hB, α, hα0, hα1, hBsum⟩
      · have hdisjB := hdisj_dir B hB
        have hBxy := hB_sum B hB
        apply hbuild ((reqSet ∪ A) ∪ B) none 0
          (Finset.subset_union_left.trans Finset.subset_union_left) (by simp) (le_refl 0)
          (by norm_num)
        · rw [Option.elim_none, Finset.sum_union hdisjB, Finset.sum_union hdisj.symm,
            Int.cast_add, Int.cast_add, add_zero, hBxy.1, hBsum]
          simp only [vecAdd_fst, Int.cast_add] at hx
          have : (baseOff.1 : ℝ) +
              (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) + ((∑ c ∈ A, (vec c).1 : ℤ) : ℝ) +
                lam * (dir.1 : ℝ)) =
              (baseOff.1 : ℝ) + (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) +
                ((∑ c ∈ A, (vec c).1 : ℤ) : ℝ)) + lam * (dir.1 : ℝ) := by ring
          rw [this]; exact hx
        · rw [Option.elim_none, Finset.sum_union hdisjB, Finset.sum_union hdisj.symm,
            Int.cast_add, Int.cast_add, add_zero, hBxy.2, hBsum]
          simp only [vecAdd_snd, Int.cast_add] at hy
          have : (baseOff.2 : ℝ) +
              (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) + ((∑ c ∈ A, (vec c).2 : ℤ) : ℝ) +
                lam * (dir.2 : ℝ)) =
              (baseOff.2 : ℝ) + (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) +
                ((∑ c ∈ A, (vec c).2 : ℤ) : ℝ)) + lam * (dir.2 : ℝ) := by ring
          rw [this]; exact hy
      · have hdisjB := hdisj_dir B hB
        have hBxy := hB_sum B hB
        have hcStarD := (Finset.mem_filter.mp (Finset.mem_toList.mp hcStarL)).2
        have hcStar_not_union : cStar ∉ (reqSet ∪ A) ∪ B := by
          simp only [Finset.mem_union, not_or]
          exact ⟨⟨hcStarD.1, fun hcA => hA_notdir cStar hcA hcStarD.2.1 hcStarD.2.2⟩, hcStarNotB⟩
        have hcS1 : ((vec cStar).1 : ℝ) = (posMultOf (vec cStar) : ℝ) * (dir.1 : ℝ) := by
          have h := (posDirOf_mul_gcd hcStarD.2.1).2.1
          rw [hcStarD.2.2] at h; exact_mod_cast h
        have hcS2 : ((vec cStar).2 : ℝ) = (posMultOf (vec cStar) : ℝ) * (dir.2 : ℝ) := by
          have h := (posDirOf_mul_gcd hcStarD.2.1).2.2
          rw [hcStarD.2.2] at h; exact_mod_cast h
        apply hbuild ((reqSet ∪ A) ∪ B) (some cStar) α
          (Finset.subset_union_left.trans Finset.subset_union_left)
          (fun c hc => by cases hc; exact hcStar_not_union) (le_of_lt hα0) (le_of_lt hα1)
        · rw [Option.elim_some, Finset.sum_union hdisjB, Finset.sum_union hdisj.symm,
            Int.cast_add, Int.cast_add, hBxy.1, hcS1]
          simp only [vecAdd_fst, Int.cast_add] at hx
          have : (baseOff.1 : ℝ) +
              (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) + ((∑ c ∈ A, (vec c).1 : ℤ) : ℝ) +
                (∑ c ∈ B, (posMultOf (vec c) : ℝ)) * (dir.1 : ℝ)) +
              α * ((posMultOf (vec cStar) : ℝ) * (dir.1 : ℝ)) =
              (baseOff.1 : ℝ) + (((∑ c ∈ reqSet, (vec c).1 : ℤ) : ℝ) +
                ((∑ c ∈ A, (vec c).1 : ℤ) : ℝ)) + lam * (dir.1 : ℝ) := by
            rw [← hBsum]; ring
          rw [this]; exact hx
        · rw [Option.elim_some, Finset.sum_union hdisjB, Finset.sum_union hdisj.symm,
            Int.cast_add, Int.cast_add, hBxy.2, hcS2]
          simp only [vecAdd_snd, Int.cast_add] at hy
          have : (baseOff.2 : ℝ) +
              (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) + ((∑ c ∈ A, (vec c).2 : ℤ) : ℝ) +
                (∑ c ∈ B, (posMultOf (vec c) : ℝ)) * (dir.2 : ℝ)) +
              α * ((posMultOf (vec cStar) : ℝ) * (dir.2 : ℝ)) =
              (baseOff.2 : ℝ) + (((∑ c ∈ reqSet, (vec c).2 : ℤ) : ℝ) +
                ((∑ c ∈ A, (vec c).2 : ℤ) : ℝ)) + lam * (dir.2 : ℝ) := by
            rw [← hBsum]; ring
          rw [this]; exact hy

/-- **Exact Discrete-Time Tree Collision Characterization**:
on a tree shape `S`, `HasDiscreteCollidingSchedule ops` holds iff some non-contracting pair of
distinct entities `(e₁, e₂)` satisfies `DiscretePairCollides hT ops e₁ e₂`. -/
theorem discrete_tree_hasColliding_iff {S : Shape} (hT : S.IsTree) (ops : OpSystem S) :
    HasDiscreteCollidingSchedule ops ↔
      ∃ e₁ e₂ : Entity ops, e₁ ≠ e₂ ∧ ¬ e₁.IsContractingPair e₂ ∧
        DiscretePairCollides hT ops e₁ e₂ :=
  discrete_general_hasColliding_iff ops (not_hasCycleCollisionAt_tree hT ops) (S.treePath hT)

end

end Papers.arxiv_2305_01015
