module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Efe A. Ok, "Monotonic Extensions of
   Lipschitz Maps", arXiv:2305.00511 (v1), https://arxiv.org/abs/2305.00511v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2305_00511.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples of Radial and Radially Convex Metric Posets

This module formalizes four families of partially ordered metric spaces illustrating radial
convexity, the independence of the two radiality conditions, finite rooted tree metrics, disjoint
sums of radially convex linear orders, and the unit-interval-plus-antichain construction under
standard Lean axioms.

Throughout the formalization, the source partial order `(X, ≽)` is represented using Mathlib's
standard `≤` convention so that `x ≽ y` corresponds to `y ≤ x` (and `x ≻ y` corresponds to
`y < x`).

## Main declarations

* `Papers.arxiv_2305_00511.DiamondElem`,
  `Papers.arxiv_2305_00511.diamondElemOrderIsoSetFin2`,
  `Papers.arxiv_2305_00511.diamondDist`,
  `Papers.arxiv_2305_00511.diamondDist_isMetric_iff`,
  `Papers.arxiv_2305_00511.DiamondMetricPoset`,
  `Papers.arxiv_2305_00511.isMetricPoset_diamondMetricPoset`,
  `Papers.arxiv_2305_00511.isRadiallyConvex_diamondMetricPoset`,
  `Papers.arxiv_2305_00511.isRadial_diamondMetricPoset_iff`: the four-element diamond poset,
  its order isomorphism to `Set (Fin 2)`, parametric metric characterization, radial convexity,
  sharp separation of the two radiality conditions, and exact radiality characterization.
* `Papers.arxiv_2305_00511.treePath`,
  `Papers.arxiv_2305_00511.TreePathMetricPoset`,
  `Papers.arxiv_2305_00511.isMetricPoset_treePathMetricPoset`,
  `Papers.arxiv_2305_00511.isRadiallyConvex_treePathMetricPoset`,
  `Papers.arxiv_2305_00511.exists_tree_not_isRadial_treePathMetricPoset`,
  `Papers.arxiv_2305_00511.TreeTruncatedMetricPoset`,
  `Papers.arxiv_2305_00511.isMetricPoset_treeTruncatedMetricPoset`,
  `Papers.arxiv_2305_00511.isRadial_treeTruncatedMetricPoset`: ancestor partial orders on finite
  rooted trees, radial convexity (and potential non-radiality) of the graph path metric, and
  radiality of the root-path `{0, 1, 2}` truncated metric.
* `Papers.arxiv_2305_00511.DisjointSumPoset`,
  `Papers.arxiv_2305_00511.isRadial_disjointSumPoset`: disjoint sum of two bounded radially
  convex linearly ordered subsets of a metric space with cross-summand distance `θ / 2`.
* `Papers.arxiv_2305_00511.UnitIntervalSumPrinted`,
  `Papers.arxiv_2305_00511.not_isRadiallyConvex_unitIntervalSumPrinted`,
  `Papers.arxiv_2305_00511.not_isRadial_unitIntervalSumPrinted`,
  `Papers.arxiv_2305_00511.UnitIntervalSumRepaired`,
  `Papers.arxiv_2305_00511.isRadial_unitIntervalSumRepaired`: printed and repaired cross-distance
  metrics on `[0, 1] ⊔ J` with `J` placed strictly above `[0, 1]` as an antichain.

## Source correspondence

* `arXiv:2305.00511v1`, Section 2.4, Example 1: four-element diamond poset `(X, d_{a,b}, ≽)`.
* `arXiv:2305.00511v1`, Section 2.4, Example 2: finite rooted tree path metric `(X, ρ_T, ≽)` and
  truncated metric `(X, d_T, ≽)`.
* `arXiv:2305.00511v1`, Section 2.4, Example 3: disjoint sum `(A ⊔ B, D, ≽)` of radially convex
  bounded linear orders.
* `arXiv:2305.00511v1`, Section 2.4, Example 4: unit interval plus antichain `(I ⊔ J, d, ≽)`.

## Formalization Notes

* In `arXiv:2305.00511v1`, Section 2.4, Example 4 (lines 345–347), the cross-summand distances
  between `I = [0, 1]` and a nonempty disjoint set `J` placed strictly above `I` are printed as
  `d(x, y) = 1 + y` for `(x, y) ∈ J × I` and `d(x, y) = 1 + x` for `(x, y) ∈ I × J`. Because
  `x ∈ J` satisfies `x ≻ 1 ≻ 0` in `I ⊔ J`, radial convexity requires `d(x, 0) ≥ d(x, 1)`, whereas
  the printed formula gives `d(x, 0) = 1 < 2 = d(x, 1)`
  (`not_isRadiallyConvex_unitIntervalSumPrinted`, `not_isRadial_unitIntervalSumPrinted`). Replacing
  `1 + y` and `1 + x` by `2 - y` and `2 - x` yields a genuine metric space that is radial for every
  set `J` (`UnitIntervalSumRepaired`, `isRadial_unitIntervalSumRepaired`).
-/

@[expose] public section

namespace Papers.arxiv_2305_00511

/-! ### Four-Element Diamond Metric Poset -/

section Diamond

/-- Carrier of the four-element diamond poset with top `x1`, incomparable middle elements
`x2` and `x3`, and bottom `x4`. -/
inductive DiamondElem : Type
  | x1 : DiamondElem
  | x2 : DiamondElem
  | x3 : DiamondElem
  | x4 : DiamondElem
  deriving DecidableEq

/-- Canonical equivalence between `DiamondElem` and `Fin 4`. -/
def DiamondElem.equivFin4 : DiamondElem ≃ Fin 4 where
  toFun | .x1 => 0 | .x2 => 1 | .x3 => 2 | .x4 => 3
  invFun | 0 => .x1 | 1 => .x2 | 2 => .x3 | 3 => .x4
  left_inv u := by cases u <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration instance on `DiamondElem`. -/
instance instFintypeDiamondElem : Fintype DiamondElem :=
  Fintype.ofEquiv (Fin 4) DiamondElem.equivFin4.symm

/-- Boolean order test on `DiamondElem` placing `x4 < x2 < x1` and `x4 < x3 < x1` with `x2` and
`x3` incomparable. -/
def diamondElemLE : DiamondElem → DiamondElem → Bool
  | .x4, _ => true | _, .x1 => true | .x2, .x2 => true | .x3, .x3 => true | _, _ => false

/-- Unfolding equation for `diamondElemLE`. -/
theorem diamondElemLE_def (u v : DiamondElem) :
    diamondElemLE u v =
      match u, v with
      | .x4, _ => true | _, .x1 => true | .x2, .x2 => true | .x3, .x3 => true
      | _, _ => false :=
  rfl

/-- Partial order on `DiamondElem` with `x4 < x2 < x1`, `x4 < x3 < x1`, and `x2`, `x3`
incomparable. -/
instance instPartialOrderDiamondElem : PartialOrder DiamondElem where
  le u v := diamondElemLE u v = true
  le_refl u := by cases u <;> rfl
  le_trans u v w huv hvw := by cases u <;> cases v <;> cases w <;> simp_all [diamondElemLE]
  le_antisymm u v huv hvu := by cases u <;> cases v <;> simp_all [diamondElemLE]

/-- Decidable order relation on `DiamondElem`. -/
instance instDecidableLEDiamondElem : DecidableLE DiamondElem :=
  fun u v ↦ inferInstanceAs (Decidable (diamondElemLE u v = true))

/-- Decidable strict order relation on `DiamondElem`. -/
instance instDecidableLTDiamondElem : DecidableLT DiamondElem :=
  fun u v ↦ inferInstanceAs (Decidable (u ≤ v ∧ ¬ v ≤ u))

/-- Characterization of `≤` on `DiamondElem` via `diamondElemLE`. -/
theorem DiamondElem.le_iff {u v : DiamondElem} : u ≤ v ↔ diamondElemLE u v = true :=
  Iff.rfl

/-- Strict chain and incomparability relations in `DiamondElem`. -/
theorem DiamondElem.order_relations :
    DiamondElem.x4 < DiamondElem.x2 ∧ DiamondElem.x2 < DiamondElem.x1 ∧
      DiamondElem.x4 < DiamondElem.x3 ∧ DiamondElem.x3 < DiamondElem.x1 ∧
      ¬ (DiamondElem.x2 ≤ DiamondElem.x3) ∧ ¬ (DiamondElem.x3 ≤ DiamondElem.x2) := by
  decide

/-- Forward map from `DiamondElem` to subsets of `Fin 2`. -/
def diamondElemToSetFin2 : DiamondElem → Set (Fin 2)
  | .x1 => Set.univ | .x2 => {0} | .x3 => {1} | .x4 => ∅

/-- Inverse map from subsets of `Fin 2` to `DiamondElem`. -/
noncomputable def diamondElemOfSetFin2 (S : Set (Fin 2)) : DiamondElem := by
  classical
  exact if (0 : Fin 2) ∈ S then (if (1 : Fin 2) ∈ S then .x1 else .x2)
    else (if (1 : Fin 2) ∈ S then .x3 else .x4)

/-- Order isomorphism between `DiamondElem` and the power set `Set (Fin 2)` ordered by `⊆`
(corresponding to `(2^S, ⊇)` under the reverse-order convention `x ≽ y ↔ y ≤ x`). -/
noncomputable def diamondElemOrderIsoSetFin2 : DiamondElem ≃o Set (Fin 2) where
  toFun := diamondElemToSetFin2
  invFun := diamondElemOfSetFin2
  left_inv u := by cases u <;> simp [diamondElemToSetFin2, diamondElemOfSetFin2]
  right_inv S := by
    ext i
    fin_cases i <;> by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      simp [diamondElemToSetFin2, diamondElemOfSetFin2, h0, h1]
  map_rel_iff' {u v} := by
    constructor
    · intro hsub
      cases u <;> cases v <;> simp only [DiamondElem.le_iff, diamondElemLE]
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_univ (1 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_univ (0 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_univ (0 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_singleton (0 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_singleton (0 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_singleton (1 : Fin 2))
      · simpa [diamondElemToSetFin2] using hsub (Set.mem_singleton (1 : Fin 2))
    · intro hle x hx
      cases u <;> cases v <;> simp_all [DiamondElem.le_iff, diamondElemLE, diamondElemToSetFin2]

@[simp, grind =]
theorem diamondElemOrderIsoSetFin2_x1 : diamondElemOrderIsoSetFin2 .x1 = Set.univ := rfl

@[simp, grind =]
theorem diamondElemOrderIsoSetFin2_x2 : diamondElemOrderIsoSetFin2 .x2 = {0} := rfl

@[simp, grind =]
theorem diamondElemOrderIsoSetFin2_x3 : diamondElemOrderIsoSetFin2 .x3 = {1} := rfl

@[simp, grind =]
theorem diamondElemOrderIsoSetFin2_x4 : diamondElemOrderIsoSetFin2 .x4 = ∅ := rfl

/-- Parametric distance function `d_{a,b}` on `DiamondElem` given by the symmetric `4 × 4` matrix
with off-diagonal entries `d(x1, x2) = d(x1, x3) = a`, `d(x1, x4) = 1`, `d(x2, x3) = b`, and
`d(x2, x4) = d(x3, x4) = 1 - a`. -/
def diamondDist (a b : ℝ) : DiamondElem → DiamondElem → ℝ
  | .x1, .x1 => 0 | .x1, .x2 => a | .x1, .x3 => a | .x1, .x4 => 1
  | .x2, .x1 => a | .x2, .x2 => 0 | .x2, .x3 => b | .x2, .x4 => 1 - a
  | .x3, .x1 => a | .x3, .x2 => b | .x3, .x3 => 0 | .x3, .x4 => 1 - a
  | .x4, .x1 => 1 | .x4, .x2 => 1 - a | .x4, .x3 => 1 - a | .x4, .x4 => 0

/-- Unfolding equation for `diamondDist`. -/
theorem diamondDist_def (a b : ℝ) (u v : DiamondElem) :
    diamondDist a b u v =
      match u, v with
      | .x1, .x1 => 0 | .x1, .x2 => a | .x1, .x3 => a | .x1, .x4 => 1
      | .x2, .x1 => a | .x2, .x2 => 0 | .x2, .x3 => b | .x2, .x4 => 1 - a
      | .x3, .x1 => a | .x3, .x2 => b | .x3, .x3 => 0 | .x3, .x4 => 1 - a
      | .x4, .x1 => 1 | .x4, .x2 => 1 - a | .x4, .x3 => 1 - a | .x4, .x4 => 0 :=
  rfl

@[simp, grind =]
theorem diamondDist_self (a b : ℝ) (u : DiamondElem) : diamondDist a b u u = 0 := by
  cases u <;> rfl

/-- Symmetry of `diamondDist`. -/
theorem diamondDist_comm (a b : ℝ) (u v : DiamondElem) :
    diamondDist a b u v = diamondDist a b v u := by
  cases u <;> cases v <;> rfl

/-- For `a, b ∈ (0, 1)`, `diamondDist a b` takes values in `[0, 1]`. -/
theorem diamondDist_mem_Icc {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
    (u v : DiamondElem) : diamondDist a b u v ∈ Set.Icc (0 : ℝ) 1 := by
  have ha0 := ha.1; have ha1 := ha.2; have hb0 := hb.1; have hb1 := hb.2
  refine ⟨?_, ?_⟩ <;> (cases u <;> cases v <;> simp [diamondDist] <;> linarith)

/-- For `a, b ∈ (0, 1)`, `diamondDist a b` satisfies the metric axioms on `DiamondElem` if and
only if `b / 2 ≤ min a (1 - a)`. -/
theorem diamondDist_isMetric_iff {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    ((∀ x y, diamondDist a b x y = 0 ↔ x = y) ∧
      (∀ x y, diamondDist a b x y = diamondDist a b y x) ∧
      (∀ x y z, diamondDist a b x z ≤ diamondDist a b x y + diamondDist a b y z)) ↔
      b / 2 ≤ min a (1 - a) := by
  have ha0 := ha.1; have ha1 := ha.2; have hb0 := hb.1; have hb1 := hb.2
  constructor
  · rintro ⟨_, _, htri⟩
    have h1 := htri .x2 .x1 .x3; have h2 := htri .x2 .x4 .x3
    simp only [diamondDist] at h1 h2
    exact le_min (by linarith) (by linarith)
  · intro hm
    have hba : b ≤ 2 * a := by linarith [le_trans hm (min_le_left a (1 - a))]
    have hb1a : b ≤ 2 * (1 - a) := by linarith [le_trans hm (min_le_right a (1 - a))]
    refine ⟨?_, diamondDist_comm a b, ?_⟩
    · intro x y; cases x <;> cases y <;> simp [diamondDist] <;> linarith
    · intro x y z; cases x <;> cases y <;> cases z <;> simp only [diamondDist] <;> linarith

/-- Type wrapper around `DiamondElem` carrying the diamond partial order and the parametric metric
`diamondDist a b` under `a, b ∈ (0, 1)` and `b / 2 ≤ min a (1 - a)`. -/
@[ext]
structure DiamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) where
  /-- Wrap a `DiamondElem` in `DiamondMetricPoset`. -/
  ofElem ::
  /-- Underlying `DiamondElem`. -/
  toElem : DiamondElem

/-- Decidable equality on `DiamondMetricPoset`. -/
instance instDecidableEqDiamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    DecidableEq (DiamondMetricPoset a b ha hb hm) :=
  fun x y ↦ decidable_of_iff (x.toElem = y.toElem) ⟨DiamondMetricPoset.ext, congrArg _⟩

/-- Finite enumeration instance for `DiamondMetricPoset`. -/
instance instFintypeDiamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    Fintype (DiamondMetricPoset a b ha hb hm) :=
  Fintype.ofEquiv DiamondElem
    { toFun := DiamondMetricPoset.ofElem, invFun := DiamondMetricPoset.toElem,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Partial order on `DiamondMetricPoset` induced from `DiamondElem`. -/
instance instPartialOrderDiamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    PartialOrder (DiamondMetricPoset a b ha hb hm) :=
  PartialOrder.lift DiamondMetricPoset.toElem (fun _ _ ↦ DiamondMetricPoset.ext)

@[simp, grind =]
theorem DiamondMetricPoset.le_iff {a b : ℝ} {ha : a ∈ Set.Ioo (0 : ℝ) 1}
    {hb : b ∈ Set.Ioo (0 : ℝ) 1} {hm : b / 2 ≤ min a (1 - a)}
    {x y : DiamondMetricPoset a b ha hb hm} : x ≤ y ↔ x.toElem ≤ y.toElem :=
  Iff.rfl

@[simp, grind =]
theorem DiamondMetricPoset.lt_iff {a b : ℝ} {ha : a ∈ Set.Ioo (0 : ℝ) 1}
    {hb : b ∈ Set.Ioo (0 : ℝ) 1} {hm : b / 2 ≤ min a (1 - a)}
    {x y : DiamondMetricPoset a b ha hb hm} : x < y ↔ x.toElem < y.toElem :=
  Iff.rfl

/-- Metric space structure on `DiamondMetricPoset` with distance `diamondDist a b`. -/
noncomputable instance instMetricSpaceDiamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    MetricSpace (DiamondMetricPoset a b ha hb hm) where
  dist x y := diamondDist a b x.toElem y.toElem
  dist_self x := diamondDist_self a b x.toElem
  dist_comm x y := diamondDist_comm a b x.toElem y.toElem
  dist_triangle x y z := ((diamondDist_isMetric_iff ha hb).mpr hm).2.2 x.toElem y.toElem z.toElem
  eq_of_dist_eq_zero {x y} h :=
    DiamondMetricPoset.ext (((diamondDist_isMetric_iff ha hb).mpr hm).1 x.toElem y.toElem |>.mp h)

@[simp, grind =]
theorem DiamondMetricPoset.dist_eq {a b : ℝ} {ha : a ∈ Set.Ioo (0 : ℝ) 1}
    {hb : b ∈ Set.Ioo (0 : ℝ) 1} {hm : b / 2 ≤ min a (1 - a)}
    (x y : DiamondMetricPoset a b ha hb hm) : dist x y = diamondDist a b x.toElem y.toElem :=
  rfl

private theorem isMetricPoset_of_finite {X : Type*} [MetricSpace X] [PartialOrder X] [Finite X] :
    IsMetricPoset X := by
  have : DiscreteTopology X := Finite.instDiscreteTopology
  exact isClosed_discrete _

/-- `DiamondMetricPoset` is a metric poset. -/
theorem isMetricPoset_diamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    IsMetricPoset (DiamondMetricPoset a b ha hb hm) :=
  isMetricPoset_of_finite

/-- `DiamondMetricPoset` is radially convex for all admissible parameters `a, b`. -/
theorem isRadiallyConvex_diamondMetricPoset (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    IsRadiallyConvex (DiamondMetricPoset a b ha hb hm) := by
  have ha0 := ha.1; have ha1 := ha.2
  rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ hzy hyx
  rw [DiamondMetricPoset.lt_iff] at hzy hyx
  cases x <;> cases y <;> cases z <;>
    simp_all only [lt_iff_le_not_ge, DiamondElem.le_iff, diamondElemLE,
      Bool.false_eq_true, not_true_eq_false, and_false, false_and,
      DiamondMetricPoset.dist_eq, diamondDist] <;>
    exact max_le (by linarith) (by linarith)

/-- Characterization of the first radiality condition on `DiamondMetricPoset`: it holds if and
only if `b ≤ 1 - a`. -/
theorem isRadialCondition1_diamondMetricPoset_iff {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    IsRadialCondition1 (DiamondMetricPoset a b ha hb hm) ↔ b ≤ 1 - a := by
  have ha0 := ha.1; have ha1 := ha.2; have hb0 := hb.1; have hb1 := hb.2
  constructor
  · intro h1
    have hxy : BulletRel (⟨.x2⟩ : DiamondMetricPoset a b ha hb hm) ⟨.x3⟩ :=
      DiamondElem.order_relations.2.2.2.2.1
    have hzy : (⟨.x4⟩ : DiamondMetricPoset a b ha hb hm) < ⟨.x3⟩ :=
      DiamondElem.order_relations.2.2.1
    simpa [diamondDist] using h1 hxy hzy
  · intro hba ⟨x⟩ ⟨y⟩ ⟨z⟩ hxy hzy
    change ¬ (x ≤ y) at hxy
    change z < y at hzy
    cases x <;> cases y <;> cases z <;>
      first
      | (exfalso; revert hxy hzy; decide)
      | (simp only [DiamondMetricPoset.dist_eq, diamondDist]; linarith)

/-- Characterization of the second radiality condition on `DiamondMetricPoset`: it holds if and
only if `b ≤ a`. -/
theorem isRadialCondition2_diamondMetricPoset_iff {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    IsRadialCondition2 (DiamondMetricPoset a b ha hb hm) ↔ b ≤ a := by
  have ha0 := ha.1; have ha1 := ha.2; have hb0 := hb.1; have hb1 := hb.2
  constructor
  · intro h2
    have hyx : (⟨.x2⟩ : DiamondMetricPoset a b ha hb hm) < ⟨.x1⟩ :=
      DiamondElem.order_relations.2.1
    have hyz : BulletRel (⟨.x2⟩ : DiamondMetricPoset a b ha hb hm) ⟨.x3⟩ :=
      DiamondElem.order_relations.2.2.2.2.1
    simpa [diamondDist] using h2 hyx hyz
  · intro hba ⟨x⟩ ⟨y⟩ ⟨z⟩ hyx hyz
    change y < x at hyx
    change ¬ (y ≤ z) at hyz
    cases x <;> cases y <;> cases z <;>
      first
      | (exfalso; revert hyx hyz; decide)
      | (simp only [DiamondMetricPoset.dist_eq, diamondDist]; linarith)

/-- When `1 - a < b < a`, `DiamondMetricPoset` satisfies the second radiality condition but fails
the first radiality condition. -/
theorem isRadialCondition2_and_not_condition1_diamondMetricPoset {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a))
    (h1a : 1 - a < b) (hba : b < a) :
    IsRadialCondition2 (DiamondMetricPoset a b ha hb hm) ∧
      ¬ IsRadialCondition1 (DiamondMetricPoset a b ha hb hm) := by
  rw [isRadialCondition2_diamondMetricPoset_iff, isRadialCondition1_diamondMetricPoset_iff]
  exact ⟨hba.le, not_le_of_gt h1a⟩

/-- Concrete parameter witness `(a, b) = (3/4, 2/5)` showing joint satisfiability of
`a, b ∈ (0, 1)`, `b / 2 ≤ min a (1 - a)`, and `1 - a < b < a` where `IsRadialCondition2` holds and
`IsRadialCondition1` fails. -/
theorem exists_diamondMetricPoset_condition2_not_condition1 :
    ∃ (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
      (hm : b / 2 ≤ min a (1 - a)),
      1 - a < b ∧ b < a ∧
        IsRadialCondition2 (DiamondMetricPoset a b ha hb hm) ∧
        ¬ IsRadialCondition1 (DiamondMetricPoset a b ha hb hm) := by
  refine ⟨3 / 4, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact isRadialCondition2_and_not_condition1_diamondMetricPoset _ _ _ (by norm_num) (by norm_num)

/-- When `a < b < 1 - a`, `DiamondMetricPoset` satisfies the first radiality condition but fails
the second radiality condition. -/
theorem isRadialCondition1_and_not_condition2_diamondMetricPoset {a b : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a))
    (hab : a < b) (hb1a : b < 1 - a) :
    IsRadialCondition1 (DiamondMetricPoset a b ha hb hm) ∧
      ¬ IsRadialCondition2 (DiamondMetricPoset a b ha hb hm) := by
  rw [isRadialCondition1_diamondMetricPoset_iff, isRadialCondition2_diamondMetricPoset_iff]
  exact ⟨hb1a.le, not_le_of_gt hab⟩

/-- Concrete parameter witness `(a, b) = (1/4, 2/5)` showing joint satisfiability of
`a, b ∈ (0, 1)`, `b / 2 ≤ min a (1 - a)`, and `a < b < 1 - a` where `IsRadialCondition1` holds and
`IsRadialCondition2` fails. -/
theorem exists_diamondMetricPoset_condition1_not_condition2 :
    ∃ (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hb : b ∈ Set.Ioo (0 : ℝ) 1)
      (hm : b / 2 ≤ min a (1 - a)),
      a < b ∧ b < 1 - a ∧
        IsRadialCondition1 (DiamondMetricPoset a b ha hb hm) ∧
        ¬ IsRadialCondition2 (DiamondMetricPoset a b ha hb hm) := by
  refine ⟨1 / 4, 2 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact isRadialCondition1_and_not_condition2_diamondMetricPoset _ _ _ (by norm_num) (by norm_num)

/-- `DiamondMetricPoset` is radial if and only if `b ≤ min a (1 - a)`. -/
theorem isRadial_diamondMetricPoset_iff {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hm : b / 2 ≤ min a (1 - a)) :
    IsRadial (DiamondMetricPoset a b ha hb hm) ↔ b ≤ min a (1 - a) := by
  rw [isRadial_iff, isRadialCondition1_diamondMetricPoset_iff,
    isRadialCondition2_diamondMetricPoset_iff, le_min_iff, and_comm]

end Diamond

/-! ### Finite Rooted Trees: Path Metric and Truncated `{0, 1, 2}` Metric -/

section RootedTrees

variable {V : Type*} {T : SimpleGraph V}

/-- The unique path between vertices `u` and `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Path u v :=
  ⟨(hT.existsUnique_path u v).choose, (hT.existsUnique_path u v).choose_spec.1⟩

/-- Every walk in `T` that is a path coincides with `treePath hT u v`. -/
theorem treePath_eq_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    (treePath hT u v : T.Walk u v) = p :=
  ((hT.existsUnique_path u v).choose_spec.2 p hp).symm

@[simp, grind =]
theorem treePath_self (hT : T.IsTree) (u : V) :
    (treePath hT u u : T.Walk u u) = SimpleGraph.Walk.nil :=
  treePath_eq_of_isPath hT SimpleGraph.Walk.IsPath.nil

@[simp, grind =]
theorem length_treePath_eq_dist (hT : T.IsTree) (u v : V) :
    (treePath hT u v : T.Walk u v).length = T.dist u v := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist u v
  rw [treePath_eq_of_isPath hT hp, hlen]

/-- If `y` lies on the unique tree path from `u` to `w`, that path splits uniquely as the tree
path from `u` to `y` followed by the tree path from `y` to `w`. -/
theorem treePath_eq_append_of_mem_support (hT : T.IsTree) {u y w : V}
    (hy : y ∈ (treePath hT u w : T.Walk u w).support) :
    (treePath hT u w : T.Walk u w) =
      (treePath hT u y : T.Walk u y).append (treePath hT y w : T.Walk y w) := by
  obtain ⟨q, r, hq, hr, hqr⟩ := (treePath hT u w).isPath.mem_support_iff_exists_append.mp hy
  rw [treePath_eq_of_isPath hT hq, treePath_eq_of_isPath hT hr]
  exact hqr

/-- Additive length decomposition along the unique path in a tree. -/
theorem length_treePath_eq_add_of_mem_support (hT : T.IsTree) {u y w : V}
    (hy : y ∈ (treePath hT u w : T.Walk u w).support) :
    (treePath hT u w : T.Walk u w).length =
      (treePath hT u y : T.Walk u y).length + (treePath hT y w : T.Walk y w).length := by
  rw [treePath_eq_append_of_mem_support hT hy, SimpleGraph.Walk.length_append]

/-- In a tree, `y` lies on the unique path between `u` and `w` iff
`T.dist u w = T.dist u y + T.dist y w`. -/
theorem mem_support_treePath_iff_dist_eq_add (hT : T.IsTree) {u y w : V} :
    y ∈ (treePath hT u w : T.Walk u w).support ↔ T.dist u w = T.dist u y + T.dist y w := by
  constructor
  · intro hy
    simp only [← length_treePath_eq_dist hT]
    exact length_treePath_eq_add_of_mem_support hT hy
  · intro hsum
    let p := (treePath hT u y : T.Walk u y).append (treePath hT y w : T.Walk y w)
    have hp_len : p.length = T.dist u w := by
      simp [p, SimpleGraph.Walk.length_append, length_treePath_eq_dist hT, hsum]
    rw [treePath_eq_of_isPath hT (p.isPath_of_length_eq_dist hp_len)]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl (SimpleGraph.Walk.end_mem_support _))

/-- Ancestor relation on a rooted tree `(T, x₀)`: `y ≤ x` (corresponding to `x ≽ y`) holds iff
`y` lies on the unique path between `x₀` and `x`. -/
def TreeAncestorLE (hT : T.IsTree) (x₀ y x : V) : Prop :=
  y ∈ (treePath hT x₀ x : T.Walk x₀ x).support

/-- Unfolding characterization of `TreeAncestorLE`. -/
theorem treeAncestorLE_def (hT : T.IsTree) (x₀ y x : V) :
    TreeAncestorLE hT x₀ y x ↔ y ∈ (treePath hT x₀ x : T.Walk x₀ x).support :=
  Iff.rfl

/-- Reflexivity of `TreeAncestorLE`. -/
theorem treeAncestorLE_refl (hT : T.IsTree) (x₀ x : V) : TreeAncestorLE hT x₀ x x :=
  SimpleGraph.Walk.end_mem_support _

/-- The root `x₀` is an ancestor of every vertex in `T`. -/
theorem root_treeAncestorLE (hT : T.IsTree) (x₀ x : V) : TreeAncestorLE hT x₀ x₀ x :=
  SimpleGraph.Walk.start_mem_support _

/-- Antisymmetry of `TreeAncestorLE`. -/
theorem treeAncestorLE_antisymm (hT : T.IsTree) (x₀ : V) {x y : V}
    (hxy : TreeAncestorLE hT x₀ x y) (hyx : TreeAncestorLE hT x₀ y x) : x = y := by
  have h1 := length_treePath_eq_add_of_mem_support hT hxy
  have h2 := length_treePath_eq_add_of_mem_support hT hyx
  have hlen0 : (treePath hT x y : T.Walk x y).length = 0 := by omega
  exact ((treePath hT x y).isPath.nil_iff_eq).mp (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)

/-- Transitivity of `TreeAncestorLE`. -/
theorem treeAncestorLE_trans (hT : T.IsTree) (x₀ : V) {x y z : V}
    (hxy : TreeAncestorLE hT x₀ x y) (hyz : TreeAncestorLE hT x₀ y z) :
    TreeAncestorLE hT x₀ x z := by
  rw [TreeAncestorLE, treePath_eq_append_of_mem_support hT hyz]
  exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inl hxy)

/-- The ancestor set `{z | TreeAncestorLE hT x₀ z x}` of any vertex `x` is totally ordered. -/
theorem treeAncestorLE_total_of_le (hT : T.IsTree) (x₀ : V) {x y z : V}
    (hyx : TreeAncestorLE hT x₀ y x) (hzx : TreeAncestorLE hT x₀ z x) :
    TreeAncestorLE hT x₀ y z ∨ TreeAncestorLE hT x₀ z y := by
  have hsplit := treePath_eq_append_of_mem_support hT hzx
  have hy_mem : y ∈ ((treePath hT x₀ z : T.Walk x₀ z).append
      (treePath hT z x : T.Walk z x)).support := hsplit ▸ hyx
  rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hy_mem with hyz | hy_rest
  · exact Or.inl hyz
  · right
    have hsub := treePath_eq_append_of_mem_support hT hy_rest
    have hfull : (treePath hT x₀ x : T.Walk x₀ x) =
        ((treePath hT x₀ z : T.Walk x₀ z).append (treePath hT z y : T.Walk z y)).append
          (treePath hT y x : T.Walk y x) := by
      rw [hsplit, hsub, ← SimpleGraph.Walk.append_assoc]
    have hpath_zy : ((treePath hT x₀ z : T.Walk x₀ z).append
        (treePath hT z y : T.Walk z y)).IsPath :=
      (hfull ▸ (treePath hT x₀ x).isPath).of_append_left
    rw [TreeAncestorLE, treePath_eq_of_isPath hT hpath_zy]
    exact (SimpleGraph.Walk.mem_support_append_iff _ _).mpr
      (Or.inl (SimpleGraph.Walk.end_mem_support _))

/-- Two vertices `x` and `y` lie on a common path in `T` having `x₀` as one endpoint if and only
if they are comparable in the ancestor order. -/
theorem exists_common_root_path_iff (hT : T.IsTree) (x₀ x y : V) :
    (∃ w : V, x ∈ (treePath hT x₀ w : T.Walk x₀ w).support ∧
      y ∈ (treePath hT x₀ w : T.Walk x₀ w).support) ↔
      (TreeAncestorLE hT x₀ x y ∨ TreeAncestorLE hT x₀ y x) := by
  constructor
  · rintro ⟨w, hxw, hyw⟩; exact treeAncestorLE_total_of_le hT x₀ hxw hyw
  · rintro (hxy | hyx)
    · exact ⟨y, hxy, treeAncestorLE_refl hT x₀ y⟩
    · exact ⟨x, treeAncestorLE_refl hT x₀ x, hyx⟩

/-- Type wrapper equipping a finite rooted tree `(T, x₀)` with the ancestor partial order and the
real-valued graph path metric `ρ_T(x, y)`. -/
@[ext]
structure TreePathMetricPoset (V : Type*) [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) where
  /-- Wrap a vertex in `TreePathMetricPoset`. -/
  ofVert ::
  /-- Underlying vertex of `V`. -/
  toVert : V

/-- Finite enumeration instance for `TreePathMetricPoset`. -/
instance instFintypeTreePathMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : Fintype (TreePathMetricPoset V T hT x₀) :=
  Fintype.ofEquiv V
    { toFun := TreePathMetricPoset.ofVert, invFun := TreePathMetricPoset.toVert,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Ancestor partial order on `TreePathMetricPoset`. -/
noncomputable instance instPartialOrderTreePathMetricPoset {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) :
    PartialOrder (TreePathMetricPoset V T hT x₀) where
  le y x := TreeAncestorLE hT x₀ y.toVert x.toVert
  le_refl x := treeAncestorLE_refl hT x₀ x.toVert
  le_trans _ _ _ hxy hyz := treeAncestorLE_trans hT x₀ hxy hyz
  le_antisymm _ _ hxy hyx := TreePathMetricPoset.ext (treeAncestorLE_antisymm hT x₀ hxy hyx)

@[simp, grind =]
theorem TreePathMetricPoset.le_iff {V : Type*} [Fintype V] {T : SimpleGraph V} {hT : T.IsTree}
    {x₀ : V} {y x : TreePathMetricPoset V T hT x₀} :
    y ≤ x ↔ y.toVert ∈ (treePath hT x₀ x.toVert : T.Walk x₀ x.toVert).support :=
  Iff.rfl

/-- Graph path-metric structure on `TreePathMetricPoset`. -/
noncomputable instance instMetricSpaceTreePathMetricPoset {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) :
    MetricSpace (TreePathMetricPoset V T hT x₀) where
  dist x y := ((treePath hT x.toVert y.toVert : T.Walk x.toVert y.toVert).length : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [SimpleGraph.dist_comm]
  dist_triangle x y z := by
    simp only [length_treePath_eq_dist hT]
    exact_mod_cast hT.connected.dist_triangle (u := x.toVert) (v := y.toVert) (w := z.toVert)
  eq_of_dist_eq_zero {x y} h := by
    simp only [length_treePath_eq_dist hT, Nat.cast_eq_zero, hT.connected.dist_eq_zero_iff] at h
    exact TreePathMetricPoset.ext h

@[simp, grind =]
theorem TreePathMetricPoset.dist_eq_length {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {x₀ : V} (x y : TreePathMetricPoset V T hT x₀) :
    dist x y = ((treePath hT x.toVert y.toVert : T.Walk x.toVert y.toVert).length : ℝ) :=
  rfl

/-- Distance on `TreePathMetricPoset` equals the cast of `SimpleGraph.dist`. -/
theorem TreePathMetricPoset.dist_eq_graphDist {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {x₀ : V} (x y : TreePathMetricPoset V T hT x₀) :
    dist x y = (T.dist x.toVert y.toVert : ℝ) := by
  simp

/-- Every `TreePathMetricPoset` on a finite vertex set is a metric poset. -/
theorem isMetricPoset_treePathMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : IsMetricPoset (TreePathMetricPoset V T hT x₀) :=
  isMetricPoset_of_finite

/-- If `z ≤ y ≤ x` in the ancestor order on a tree `(T, x₀)`, then
`T.dist x z = T.dist x y + T.dist y z`. -/
theorem tree_dist_eq_add_of_ancestor (hT : T.IsTree) (x₀ : V) {x y z : V}
    (hzy : TreeAncestorLE hT x₀ z y) (hyx : TreeAncestorLE hT x₀ y x) :
    T.dist x z = T.dist x y + T.dist y z := by
  have h1 := (mem_support_treePath_iff_dist_eq_add hT).mp hzy
  have h2 := (mem_support_treePath_iff_dist_eq_add hT).mp hyx
  have h3 := (mem_support_treePath_iff_dist_eq_add hT).mp (treeAncestorLE_trans hT x₀ hzy hyx)
  rw [SimpleGraph.dist_comm (u := x) (v := z), SimpleGraph.dist_comm (u := x) (v := y),
    SimpleGraph.dist_comm (u := y) (v := z)]
  omega

/-- Every `TreePathMetricPoset` is radially convex. -/
theorem isRadiallyConvex_treePathMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : IsRadiallyConvex (TreePathMetricPoset V T hT x₀) := by
  intro x y z hzy hyx
  rw [TreePathMetricPoset.dist_eq_graphDist, TreePathMetricPoset.dist_eq_graphDist,
    TreePathMetricPoset.dist_eq_graphDist, tree_dist_eq_add_of_ancestor hT x₀ hzy.le hyx.le]
  push_cast
  exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) (T.dist y.toVert z.toVert)])
    (by linarith [Nat.cast_nonneg (α := ℝ) (T.dist x.toVert y.toVert)])

private def clawTreeFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3)

private theorem adj_clawTreeFin4_iff {i j : Fin 4} :
    clawTreeFin4.Adj i j ↔
      ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
       (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) := by
  fin_cases i <;> fin_cases j <;> simp [clawTreeFin4, SimpleGraph.fromRel_adj]

private theorem isTree_clawTreeFin4 : clawTreeFin4.IsTree := by
  have hconn : clawTreeFin4.Connected := by
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    have h0 : ∀ w : Fin 4, clawTreeFin4.Reachable 1 w := fun w ↦ by
      fin_cases w
      · exact (adj_clawTreeFin4_iff.mpr (by simp)).reachable
      · exact SimpleGraph.Reachable.refl 1
      · exact (adj_clawTreeFin4_iff.mpr (by simp)).reachable
      · exact (adj_clawTreeFin4_iff.mpr (by simp)).reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hconn, ?_⟩
  intro v c hc
  have hlen := hc.three_le_length
  have htrail := hc.isTrail
  have hnodup := hc.support_nodup
  have hdeg1 : ∀ a b : Fin 4, a ≠ 1 → clawTreeFin4.Adj a b → b = 1 := by
    intro a b ha hadj
    fin_cases a <;> fin_cases b <;> simp_all [adj_clawTreeFin4_iff]
  match c with
  | .nil => simp at hlen
  | .cons _ .nil => simp at hlen
  | .cons _ (.cons _ .nil) => simp at hlen
  | .cons (v := u) h1 (.cons (v := w) h2 (.cons (v := x) h3 _)) =>
    by_cases hv1 : v = 1
    · subst hv1
      have hw1 : w = 1 := hdeg1 u w h1.ne.symm h2
      subst hw1
      simp [SimpleGraph.Walk.support_cons] at hnodup
    · have hu1 : u = 1 := hdeg1 v u hv1 h1
      subst hu1
      have hx1 : x = 1 := hdeg1 w x h2.ne.symm h3
      subst hx1
      simp [SimpleGraph.Walk.isTrail_cons, Sym2.eq_swap] at htrail

/-- The graph path metric `(X, ρ_T, ≽)` on a finite rooted tree need not be radial: on the
4-vertex tree with root `0`, internal node `1`, and leaves `2, 3`, one has `¬ (3 ≤ 2)` and `1 < 2`,
while `ρ_T(3, 1) = 1 < 2 = ρ_T(3, 2)`. -/
theorem exists_tree_not_isRadial_treePathMetricPoset :
    ∃ (T : SimpleGraph (Fin 4)) (hT : T.IsTree) (x₀ : Fin 4),
      ¬ IsRadial (TreePathMetricPoset (Fin 4) T hT x₀) := by
  refine ⟨clawTreeFin4, isTree_clawTreeFin4, 0, fun hRad ↦ ?_⟩
  have h01 : clawTreeFin4.Adj 0 1 := adj_clawTreeFin4_iff.mpr (by simp)
  have h12 : clawTreeFin4.Adj 1 2 := adj_clawTreeFin4_iff.mpr (by simp)
  have h13 : clawTreeFin4.Adj 1 3 := adj_clawTreeFin4_iff.mpr (by simp)
  let p01 : clawTreeFin4.Walk 0 1 := .cons h01 .nil
  let p02 : clawTreeFin4.Walk 0 2 := .cons h01 (.cons h12 .nil)
  let p32 : clawTreeFin4.Walk 3 2 := .cons h13.symm (.cons h12 .nil)
  let p31 : clawTreeFin4.Walk 3 1 := .cons h13.symm .nil
  have hp01 : p01.IsPath := by simp [p01, SimpleGraph.Walk.isPath_def]
  have hp02 : p02.IsPath := by simp [p02, SimpleGraph.Walk.isPath_def]
  have hp32 : p32.IsPath := by simp [p32, SimpleGraph.Walk.isPath_def]
  have hp31 : p31.IsPath := by simp [p31, SimpleGraph.Walk.isPath_def]
  let x : TreePathMetricPoset (Fin 4) clawTreeFin4 isTree_clawTreeFin4 0 := ⟨3⟩
  let y : TreePathMetricPoset (Fin 4) clawTreeFin4 isTree_clawTreeFin4 0 := ⟨2⟩
  let z : TreePathMetricPoset (Fin 4) clawTreeFin4 isTree_clawTreeFin4 0 := ⟨1⟩
  have hxy : BulletRel x y := by
    rw [bulletRel_iff, TreePathMetricPoset.le_iff,
      treePath_eq_of_isPath isTree_clawTreeFin4 hp02]
    simp [x, y, p02]
  have hzy : z < y := by
    rw [lt_iff_le_not_ge, TreePathMetricPoset.le_iff, TreePathMetricPoset.le_iff,
      treePath_eq_of_isPath isTree_clawTreeFin4 hp02,
      treePath_eq_of_isPath isTree_clawTreeFin4 hp01]
    simp [y, z, p02, p01]
  have hdist := hRad.condition1 hxy hzy
  rw [TreePathMetricPoset.dist_eq_length, TreePathMetricPoset.dist_eq_length,
    treePath_eq_of_isPath isTree_clawTreeFin4 hp32,
    treePath_eq_of_isPath isTree_clawTreeFin4 hp31] at hdist
  simp [p32, p31] at hdist

/-- Truncated root-path distance `d_T : V → V → ℝ` on a rooted tree `(T, x₀)`, equal to
`min (ρ_T(x, y)) 2` if `x` and `y` lie on a common path with endpoint `x₀`, and `1` otherwise. -/
noncomputable def treeTruncatedDist (hT : T.IsTree) (x₀ x y : V) : ℝ := by
  classical
  exact if ∃ w : V, x ∈ (treePath hT x₀ w : T.Walk x₀ w).support ∧
      y ∈ (treePath hT x₀ w : T.Walk x₀ w).support then
    min ((treePath hT x y : T.Walk x y).length : ℝ) 2
  else 1

/-- Characterization of `treeTruncatedDist` in terms of ancestor comparability. -/
theorem treeTruncatedDist_eq_ite_ancestor (hT : T.IsTree) (x₀ x y : V)
    [Decidable (TreeAncestorLE hT x₀ x y ∨ TreeAncestorLE hT x₀ y x)] :
    treeTruncatedDist hT x₀ x y =
      if TreeAncestorLE hT x₀ x y ∨ TreeAncestorLE hT x₀ y x then
        min (T.dist x y : ℝ) 2
      else 1 := by
  classical
  unfold treeTruncatedDist
  simp only [exists_common_root_path_iff hT x₀ x y, length_treePath_eq_dist hT]

@[simp, grind =]
theorem treeTruncatedDist_self (hT : T.IsTree) (x₀ x : V) : treeTruncatedDist hT x₀ x x = 0 := by
  classical
  rw [treeTruncatedDist_eq_ite_ancestor]; simp [treeAncestorLE_refl hT x₀ x]

/-- Symmetry of `treeTruncatedDist`. -/
theorem treeTruncatedDist_comm (hT : T.IsTree) (x₀ x y : V) :
    treeTruncatedDist hT x₀ x y = treeTruncatedDist hT x₀ y x := by
  classical
  rw [treeTruncatedDist_eq_ite_ancestor, treeTruncatedDist_eq_ite_ancestor]
  by_cases h : TreeAncestorLE hT x₀ x y ∨ TreeAncestorLE hT x₀ y x
  · simp [h, h.symm, SimpleGraph.dist_comm]
  · have h' : ¬ (TreeAncestorLE hT x₀ y x ∨ TreeAncestorLE hT x₀ x y) := fun hc ↦ h hc.symm
    simp [h, h']

/-- Definiteness of `treeTruncatedDist`. -/
theorem treeTruncatedDist_eq_zero_iff (hT : T.IsTree) (x₀ x y : V) :
    treeTruncatedDist hT x₀ x y = 0 ↔ x = y := by
  classical
  rw [treeTruncatedDist_eq_ite_ancestor]
  split_ifs with h
  · constructor
    · intro hmin
      rcases min_eq_iff.mp hmin with ⟨hd, _⟩ | ⟨h2, _⟩
      · exact hT.connected.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp hd)
      · norm_num at h2
    · rintro rfl; simp
  · refine ⟨fun h1 ↦ by norm_num at h1, ?_⟩
    rintro rfl; exact (h (Or.inl (treeAncestorLE_refl hT x₀ x))).elim

private theorem one_le_treeTruncatedDist_of_ne (hT : T.IsTree) (x₀ : V) {x y : V} (hne : x ≠ y) :
    1 ≤ treeTruncatedDist hT x₀ x y := by
  classical
  rw [treeTruncatedDist_eq_ite_ancestor]; split_ifs
  · exact le_min (by exact_mod_cast hT.connected.pos_dist_of_ne hne) (by norm_num)
  · exact le_rfl

private theorem treeTruncatedDist_le_two (hT : T.IsTree) (x₀ x y : V) :
    treeTruncatedDist hT x₀ x y ≤ 2 := by
  classical
  rw [treeTruncatedDist_eq_ite_ancestor]; split_ifs
  · exact min_le_right _ _
  · norm_num

/-- Triangle inequality for `treeTruncatedDist`. -/
theorem treeTruncatedDist_triangle (hT : T.IsTree) (x₀ x y z : V) :
    treeTruncatedDist hT x₀ x z ≤ treeTruncatedDist hT x₀ x y + treeTruncatedDist hT x₀ y z := by
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hyz : y = z
  · subst hyz; simp
  linarith [one_le_treeTruncatedDist_of_ne hT x₀ hxy,
    one_le_treeTruncatedDist_of_ne hT x₀ hyz, treeTruncatedDist_le_two hT x₀ x z]

/-- Type wrapper equipping a finite rooted tree `(T, x₀)` with the ancestor partial order and the
`{0, 1, 2}`-valued truncated metric `treeTruncatedDist`. -/
@[ext]
structure TreeTruncatedMetricPoset (V : Type*) [Fintype V] (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) where
  /-- Wrap a vertex in `TreeTruncatedMetricPoset`. -/
  ofVert ::
  /-- Underlying vertex of `V`. -/
  toVert : V

/-- Finite enumeration instance for `TreeTruncatedMetricPoset`. -/
instance instFintypeTreeTruncatedMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : Fintype (TreeTruncatedMetricPoset V T hT x₀) :=
  Fintype.ofEquiv V
    { toFun := TreeTruncatedMetricPoset.ofVert, invFun := TreeTruncatedMetricPoset.toVert,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Ancestor partial order on `TreeTruncatedMetricPoset`. -/
noncomputable instance instPartialOrderTreeTruncatedMetricPoset {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) :
    PartialOrder (TreeTruncatedMetricPoset V T hT x₀) where
  le y x := TreeAncestorLE hT x₀ y.toVert x.toVert
  le_refl x := treeAncestorLE_refl hT x₀ x.toVert
  le_trans _ _ _ hxy hyz := treeAncestorLE_trans hT x₀ hxy hyz
  le_antisymm _ _ hxy hyx := TreeTruncatedMetricPoset.ext (treeAncestorLE_antisymm hT x₀ hxy hyx)

@[simp, grind =]
theorem TreeTruncatedMetricPoset.le_iff {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {x₀ : V} {y x : TreeTruncatedMetricPoset V T hT x₀} :
    y ≤ x ↔ y.toVert ∈ (treePath hT x₀ x.toVert : T.Walk x₀ x.toVert).support :=
  Iff.rfl

/-- Metric space structure on `TreeTruncatedMetricPoset` given by `treeTruncatedDist`. -/
noncomputable instance instMetricSpaceTreeTruncatedMetricPoset {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V) :
    MetricSpace (TreeTruncatedMetricPoset V T hT x₀) where
  dist x y := treeTruncatedDist hT x₀ x.toVert y.toVert
  dist_self x := treeTruncatedDist_self hT x₀ x.toVert
  dist_comm x y := treeTruncatedDist_comm hT x₀ x.toVert y.toVert
  dist_triangle x y z := treeTruncatedDist_triangle hT x₀ x.toVert y.toVert z.toVert
  eq_of_dist_eq_zero h :=
    TreeTruncatedMetricPoset.ext ((treeTruncatedDist_eq_zero_iff hT x₀ _ _).mp h)

@[simp, grind =]
theorem TreeTruncatedMetricPoset.dist_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    {hT : T.IsTree} {x₀ : V} (x y : TreeTruncatedMetricPoset V T hT x₀) :
    dist x y = treeTruncatedDist hT x₀ x.toVert y.toVert :=
  rfl

/-- Every `TreeTruncatedMetricPoset` takes distances in `{0, 1, 2}`. -/
theorem treeTruncatedDist_mem_zero_one_two {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) (x y : TreeTruncatedMetricPoset V T hT x₀) :
    dist x y ∈ ({0, 1, 2} : Set ℝ) := by
  classical
  rw [TreeTruncatedMetricPoset.dist_eq, treeTruncatedDist_eq_ite_ancestor]
  split_ifs
  · rcases T.dist x.toVert y.toVert with _ | _ | n
    · simp
    · simp
    · right; right; exact min_eq_right (by exact_mod_cast (by omega : 2 ≤ n + 1 + 1))
  · simp

/-- Every `TreeTruncatedMetricPoset` on a finite vertex set is a metric poset. -/
theorem isMetricPoset_treeTruncatedMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : IsMetricPoset (TreeTruncatedMetricPoset V T hT x₀) :=
  isMetricPoset_of_finite

/-- Every `TreeTruncatedMetricPoset` on a finite rooted tree is radial. -/
theorem isRadial_treeTruncatedMetricPoset {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (x₀ : V) : IsRadial (TreeTruncatedMetricPoset V T hT x₀) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x y z hxy hzy
    have hxz_ne : x.toVert ≠ z.toVert := fun hEq ↦ hxy (TreeTruncatedMetricPoset.ext hEq ▸ hzy.le)
    rw [TreeTruncatedMetricPoset.dist_eq, TreeTruncatedMetricPoset.dist_eq,
      treeTruncatedDist_eq_ite_ancestor]
    split_ifs with hcomp
    · rcases hcomp with hxy_le | hyx_le
      · exact (hxy hxy_le).elim
      · have hzx_le : TreeAncestorLE hT x₀ z.toVert x.toVert :=
          treeAncestorLE_trans hT x₀ hzy.le hyx_le
        rw [treeTruncatedDist_eq_ite_ancestor]; simp only [Or.inr hzx_le, ↓reduceIte]
        have hsum := tree_dist_eq_add_of_ancestor hT x₀ hzy.le hyx_le
        exact min_le_min_right 2 (by exact_mod_cast (by omega : T.dist x.toVert y.toVert ≤ _))
    · exact one_le_treeTruncatedDist_of_ne hT x₀ hxz_ne
  · intro x y z hyx hyz
    have hxz_ne : x.toVert ≠ z.toVert := fun hEq ↦ hyz (TreeTruncatedMetricPoset.ext hEq ▸ hyx.le)
    rw [TreeTruncatedMetricPoset.dist_eq, TreeTruncatedMetricPoset.dist_eq,
      treeTruncatedDist_eq_ite_ancestor]
    split_ifs with hcomp
    · rcases hcomp with hyz_le | hzy_le
      · exact (hyz hyz_le).elim
      · have hzx_le : TreeAncestorLE hT x₀ z.toVert x.toVert :=
          treeAncestorLE_trans hT x₀ hzy_le hyx.le
        rw [treeTruncatedDist_eq_ite_ancestor]; simp only [Or.inr hzx_le, ↓reduceIte]
        have hsum := tree_dist_eq_add_of_ancestor hT x₀ hzy_le hyx.le
        exact min_le_min_right 2 (by exact_mod_cast (by omega : T.dist y.toVert z.toVert ≤ _))
    · exact one_le_treeTruncatedDist_of_ne hT x₀ hxz_ne

end RootedTrees

/-! ### Disjoint Sum of Bounded Radially Convex Linear Orders -/

section DisjointSum

/-- Disjoint-sum partial order and metric on `A ⊕ B` for two disjoint bounded subsets `A, B` of a
metric space `Y` endowed with linear orders and cross-summand distance `θ / 2` where `0 < θ` and
`max (Metric.diam A) (Metric.diam B) ≤ θ`. -/
@[ext]
structure DisjointSumPoset {Y : Type*} [MetricSpace Y] (A B : Set Y)
    (hAB : Disjoint A B) (hA_bdd : Bornology.IsBounded A) (hB_bdd : Bornology.IsBounded B)
    (instLA : LinearOrder A) (instLB : LinearOrder B) (θ : ℝ) (hθ_pos : 0 < θ)
    (hθ_diam : max (Metric.diam A) (Metric.diam B) ≤ θ) where
  /-- Wrap a point of `A ⊕ B` in `DisjointSumPoset`. -/
  ofSum ::
  /-- Underlying point of `A ⊕ B`. -/
  toSum : A ⊕ B

section DisjointSumAPI

variable {Y : Type*} [MetricSpace Y] {A B : Set Y}
  {hAB : Disjoint A B} {hA_bdd : Bornology.IsBounded A} {hB_bdd : Bornology.IsBounded B}
  {instLA : LinearOrder A} {instLB : LinearOrder B} {θ : ℝ} {hθ_pos : 0 < θ}
  {hθ_diam : max (Metric.diam A) (Metric.diam B) ≤ θ}

/-- Left-summand constructor for `DisjointSumPoset`. -/
def DisjointSumPoset.inl (a : A) :
    DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam := ⟨Sum.inl a⟩

/-- Right-summand constructor for `DisjointSumPoset`. -/
def DisjointSumPoset.inr (b : B) :
    DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam := ⟨Sum.inr b⟩

/-- Underlying map into the ambient space `Y`, injective by `Disjoint A B`. -/
def DisjointSumPoset.toAmbient
    (x : DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) : Y :=
  match x.toSum with | .inl a => a.1 | .inr b => b.1

/-- Injectivity of `DisjointSumPoset.toAmbient` into the ambient metric space `Y`. -/
theorem DisjointSumPoset.toAmbient_injective :
    Function.Injective
      (DisjointSumPoset.toAmbient (hAB := hAB) (hA_bdd := hA_bdd) (hB_bdd := hB_bdd)
        (instLA := instLA) (instLB := instLB) (hθ_pos := hθ_pos) (hθ_diam := hθ_diam)) := by
  rintro ⟨a₁ | b₁⟩ ⟨a₂ | b₂⟩ hEq
  · exact DisjointSumPoset.ext (congrArg Sum.inl (Subtype.ext hEq))
  · change a₁.1 = b₂.1 at hEq; exact (Set.disjoint_left.mp hAB a₁.2 (hEq.symm ▸ b₂.2)).elim
  · change b₁.1 = a₂.1 at hEq; exact (Set.disjoint_left.mp hAB a₂.2 (hEq ▸ b₁.2)).elim
  · exact DisjointSumPoset.ext (congrArg Sum.inr (Subtype.ext hEq))

/-- Disjoint-sum partial order predicate on `A ⊕ B`. -/
def disjointSumLE (instLA : LinearOrder A) (instLB : LinearOrder B) : A ⊕ B → A ⊕ B → Prop
  | .inl a₁, .inl a₂ => instLA.le a₁ a₂
  | .inr b₁, .inr b₂ => instLB.le b₁ b₂
  | _, _ => False

/-- Disjoint-sum partial order on `DisjointSumPoset` with no comparability across `A` and `B`. -/
instance instPartialOrderDisjointSumPoset :
    PartialOrder (DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) where
  le u v := disjointSumLE instLA instLB u.toSum v.toSum
  le_refl | ⟨.inl a⟩ => @le_refl A instLA.toPreorder a | ⟨.inr b⟩ => @le_refl B instLB.toPreorder b
  le_trans
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inl _⟩, h1, h2 => @le_trans A instLA.toPreorder _ _ _ h1 h2
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inr _⟩, h1, h2 => @le_trans B instLB.toPreorder _ _ _ h1 h2
    | ⟨.inl _⟩, ⟨.inl _⟩, ⟨.inr _⟩, _, h2 => h2.elim
    | ⟨.inr _⟩, ⟨.inr _⟩, ⟨.inl _⟩, _, h2 => h2.elim
    | ⟨.inl _⟩, ⟨.inr _⟩, _, h1, _ => h1.elim
    | ⟨.inr _⟩, ⟨.inl _⟩, _, h1, _ => h1.elim
  le_antisymm
    | ⟨.inl _⟩, ⟨.inl _⟩, h1, h2 =>
      DisjointSumPoset.ext (congrArg Sum.inl (@le_antisymm A instLA.toPartialOrder _ _ h1 h2))
    | ⟨.inr _⟩, ⟨.inr _⟩, h1, h2 =>
      DisjointSumPoset.ext (congrArg Sum.inr (@le_antisymm B instLB.toPartialOrder _ _ h1 h2))
    | ⟨.inl _⟩, ⟨.inr _⟩, h1, _ => h1.elim
    | ⟨.inr _⟩, ⟨.inl _⟩, h1, _ => h1.elim

@[simp, grind =]
theorem DisjointSumPoset.inl_le_inl_iff {a₁ a₂ : A} :
    (DisjointSumPoset.inl a₁ :
      DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) ≤
      DisjointSumPoset.inl a₂ ↔ instLA.le a₁ a₂ := Iff.rfl

@[simp, grind =]
theorem DisjointSumPoset.inr_le_inr_iff {b₁ b₂ : B} :
    (DisjointSumPoset.inr b₁ :
      DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) ≤
      DisjointSumPoset.inr b₂ ↔ instLB.le b₁ b₂ := Iff.rfl

@[simp]
theorem DisjointSumPoset.not_inl_le_inr (a : A) (b : B) :
    ¬ ((DisjointSumPoset.inl a :
      DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) ≤
      DisjointSumPoset.inr b) := id

@[simp]
theorem DisjointSumPoset.not_inr_le_inl (b : B) (a : A) :
    ¬ ((DisjointSumPoset.inr b :
      DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) ≤
      DisjointSumPoset.inl a) := id

/-- Distance function `D` on `A ⊕ B` agreeing with `dist` within `A` and within `B` and taking
value `θ / 2` across summands. -/
noncomputable def disjointSumDist (A B : Set Y) (θ : ℝ) : A ⊕ B → A ⊕ B → ℝ
  | .inl a₁, .inl a₂ => dist a₁ a₂ | .inr b₁, .inr b₂ => dist b₁ b₂ | _, _ => θ / 2

/-- Metric space structure on `DisjointSumPoset`. -/
noncomputable instance instMetricSpaceDisjointSumPoset :
    MetricSpace (DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) where
  dist u v := disjointSumDist A B θ u.toSum v.toSum
  dist_self | ⟨.inl a⟩ => dist_self a | ⟨.inr b⟩ => dist_self b
  dist_comm
    | ⟨.inl a₁⟩, ⟨.inl a₂⟩ => dist_comm a₁ a₂ | ⟨.inr b₁⟩, ⟨.inr b₂⟩ => dist_comm b₁ b₂
    | ⟨.inl _⟩, ⟨.inr _⟩ => rfl | ⟨.inr _⟩, ⟨.inl _⟩ => rfl
  dist_triangle u v w := by
    have hA_le : Metric.diam A ≤ θ := (le_max_left _ _).trans hθ_diam
    have hB_le : Metric.diam B ≤ θ := (le_max_right _ _).trans hθ_diam
    rcases u with ⟨a₁ | b₁⟩ <;> rcases v with ⟨a₂ | b₂⟩ <;> rcases w with ⟨a₃ | b₃⟩ <;>
      simp only [disjointSumDist]
    · exact dist_triangle a₁ a₂ a₃
    · linarith [dist_nonneg (x := a₁) (y := a₂)]
    · have hd : dist a₁.1 a₃.1 ≤ θ := (Metric.dist_le_diam_of_mem hA_bdd a₁.2 a₃.2).trans hA_le
      change dist a₁.1 a₃.1 ≤ _
      linarith
    · linarith [dist_nonneg (x := b₂) (y := b₃)]
    · linarith [dist_nonneg (x := a₂) (y := a₃)]
    · have hd : dist b₁.1 b₃.1 ≤ θ := (Metric.dist_le_diam_of_mem hB_bdd b₁.2 b₃.2).trans hB_le
      change dist b₁.1 b₃.1 ≤ _
      linarith
    · linarith [dist_nonneg (x := b₁) (y := b₂)]
    · exact dist_triangle b₁ b₂ b₃
  eq_of_dist_eq_zero {u v} h := by
    rcases u with ⟨a₁ | b₁⟩ <;> rcases v with ⟨a₂ | b₂⟩ <;> simp only [disjointSumDist] at h
    · exact DisjointSumPoset.ext (congrArg Sum.inl (eq_of_dist_eq_zero h))
    · linarith
    · linarith
    · exact DisjointSumPoset.ext (congrArg Sum.inr (eq_of_dist_eq_zero h))

@[simp, grind =]
theorem DisjointSumPoset.dist_inl_inl (a₁ a₂ : A) :
    dist (DisjointSumPoset.inl a₁ :
        DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam)
      (DisjointSumPoset.inl a₂) = dist a₁ a₂ := rfl

@[simp, grind =]
theorem DisjointSumPoset.dist_inr_inr (b₁ b₂ : B) :
    dist (DisjointSumPoset.inr b₁ :
        DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam)
      (DisjointSumPoset.inr b₂) = dist b₁ b₂ := rfl

@[simp, grind =]
theorem DisjointSumPoset.dist_inl_inr (a : A) (b : B) :
    dist (DisjointSumPoset.inl a :
        DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam)
      (DisjointSumPoset.inr b) = θ / 2 := rfl

@[simp, grind =]
theorem DisjointSumPoset.dist_inr_inl (b : B) (a : A) :
    dist (DisjointSumPoset.inr b :
        DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam)
      (DisjointSumPoset.inl a) = θ / 2 := rfl

/-- If `(A, d, ≽_A)` and `(B, d, ≽_B)` are radially convex linear orders on disjoint bounded
subsets of `Y`, then their disjoint sum `(A ⊔ B, D, ≽)` is radial. -/
theorem isRadial_disjointSumPoset
    (hA_conv : @IsRadiallyConvex A inferInstance instLA.toPreorder)
    (hB_conv : @IsRadiallyConvex B inferInstance instLB.toPreorder) :
    IsRadial (DisjointSumPoset A B hAB hA_bdd hB_bdd instLA instLB θ hθ_pos hθ_diam) := by
  have hA_rad : @IsRadial A inferInstance instLA.toPreorder :=
    (@isRadial_iff_isRadiallyConvex A inferInstance instLA).mpr hA_conv
  have hB_rad : @IsRadial B inferInstance instLB.toPreorder :=
    (@isRadial_iff_isRadiallyConvex B inferInstance instLB).mpr hB_conv
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁ | x₂⟩ ⟨y₁ | y₂⟩ ⟨z₁ | z₂⟩ hxy hzy
    · rw [lt_iff_le_not_ge] at hzy
      exact hA_rad.condition1 hxy ((@lt_iff_le_not_ge A instLA.toPreorder z₁ y₁).mpr hzy)
    · exact False.elim hzy.le
    · exact False.elim hzy.le
    · exact le_rfl
    · exact le_rfl
    · exact False.elim hzy.le
    · exact False.elim hzy.le
    · rw [lt_iff_le_not_ge] at hzy
      exact hB_rad.condition1 hxy ((@lt_iff_le_not_ge B instLB.toPreorder z₂ y₂).mpr hzy)
  · rintro ⟨x₁ | x₂⟩ ⟨y₁ | y₂⟩ ⟨z₁ | z₂⟩ hyx hyz
    · rw [lt_iff_le_not_ge] at hyx
      exact hA_rad.condition2 ((@lt_iff_le_not_ge A instLA.toPreorder y₁ x₁).mpr hyx) hyz
    · exact le_rfl
    · exact False.elim hyx.le
    · exact False.elim hyx.le
    · exact False.elim hyx.le
    · exact False.elim hyx.le
    · exact le_rfl
    · rw [lt_iff_le_not_ge] at hyx
      exact hB_rad.condition2 ((@lt_iff_le_not_ge B instLB.toPreorder y₂ x₂).mpr hyx) hyz

end DisjointSumAPI

/-- Concrete non-degenerate witness for `DisjointSumPoset`: the disjoint closed intervals
`A = [0, 1]` and `B = [2, 3]` in `ℝ` with `θ = 1` form a radial metric space. -/
theorem exists_disjointSumPoset_intervals :
    ∃ (hAB : Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc (2 : ℝ) 3))
      (hA_bdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1))
      (hB_bdd : Bornology.IsBounded (Set.Icc (2 : ℝ) 3))
      (hθ_diam : max (Metric.diam (Set.Icc (0 : ℝ) 1)) (Metric.diam (Set.Icc (2 : ℝ) 3)) ≤ 1),
      IsRadial (DisjointSumPoset (Set.Icc (0 : ℝ) 1) (Set.Icc (2 : ℝ) 3)
        hAB hA_bdd hB_bdd inferInstance inferInstance 1 zero_lt_one hθ_diam) := by
  have hAB : Disjoint (Set.Icc (0 : ℝ) 1) (Set.Icc (2 : ℝ) 3) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hA_bdd : Bornology.IsBounded (Set.Icc (0 : ℝ) 1) := Metric.isBounded_Icc 0 1
  have hB_bdd : Bornology.IsBounded (Set.Icc (2 : ℝ) 3) := Metric.isBounded_Icc 2 3
  have hA_diam : Metric.diam (Set.Icc (0 : ℝ) 1) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hB_diam : Metric.diam (Set.Icc (2 : ℝ) 3) ≤ 1 :=
    Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ by
      rw [Real.dist_eq, abs_le]; exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  refine ⟨hAB, hA_bdd, hB_bdd, max_le hA_diam hB_diam, ?_⟩
  exact isRadial_disjointSumPoset (isRadiallyConvex_real.subtype _)
    (isRadiallyConvex_real.subtype _)

end DisjointSum

/-! ### Unit Interval Plus Antichain (`[0, 1] ⊔ J`): Printed Counterexample and Repaired Metric -/

section UnitIntervalSum

/-- Partial order predicate on `Set.Icc (0 : ℝ) 1 ⊕ J` agreeing with the usual order on `[0, 1]`,
placing every element of `J` strictly above `[0, 1]`, and making distinct elements of `J`
incomparable. -/
def unitIntervalSumLE {J : Type*} : Set.Icc (0 : ℝ) 1 ⊕ J → Set.Icc (0 : ℝ) 1 ⊕ J → Prop
  | .inl x, .inl y => x ≤ y
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr j₁, .inr j₂ => j₁ = j₂

/-- Reflexivity of `unitIntervalSumLE`. -/
theorem unitIntervalSumLE_refl {J : Type*} (u : Set.Icc (0 : ℝ) 1 ⊕ J) :
    unitIntervalSumLE u u := by
  cases u <;> simp [unitIntervalSumLE]

/-- Transitivity of `unitIntervalSumLE`. -/
theorem unitIntervalSumLE_trans {J : Type*} :
    ∀ {u v w : Set.Icc (0 : ℝ) 1 ⊕ J},
      unitIntervalSumLE u v → unitIntervalSumLE v w → unitIntervalSumLE u w
  | .inl _, .inl _, .inl _, huv, hvw => le_trans huv hvw
  | .inl _, _, .inr _, _, _ => trivial
  | .inl _, .inr _, .inl _, _, hvw => hvw.elim
  | .inr _, .inl _, _, huv, _ => huv.elim
  | .inr _, .inr _, .inl _, _, hvw => hvw.elim
  | .inr _, .inr _, .inr _, huv, hvw => huv.trans hvw

/-- Antisymmetry of `unitIntervalSumLE`. -/
theorem unitIntervalSumLE_antisymm {J : Type*} :
    ∀ {u v : Set.Icc (0 : ℝ) 1 ⊕ J}, unitIntervalSumLE u v → unitIntervalSumLE v u → u = v
  | .inl _, .inl _, huv, hvu => congrArg Sum.inl (le_antisymm huv hvu)
  | .inl _, .inr _, _, hvu => hvu.elim
  | .inr _, .inl _, huv, _ => huv.elim
  | .inr _, .inr _, huv, _ => congrArg Sum.inr huv

/-- Printed partially ordered metric space on `[0, 1] ⊔ J` where cross-distances are defined as
`d(inr j, inl y) = 1 + y` and `d(inl x, inr j) = 1 + x`. -/
@[ext]
structure UnitIntervalSumPrinted (J : Type*) where
  /-- Wrap an element of `Set.Icc (0 : ℝ) 1 ⊕ J` in `UnitIntervalSumPrinted J`. -/
  ofSum ::
  /-- Underlying element of `Set.Icc (0 : ℝ) 1 ⊕ J`. -/
  toSum : Set.Icc (0 : ℝ) 1 ⊕ J

/-- Left-summand constructor for `UnitIntervalSumPrinted J`. -/
def UnitIntervalSumPrinted.inl {J : Type*} (x : Set.Icc (0 : ℝ) 1) : UnitIntervalSumPrinted J :=
  ⟨Sum.inl x⟩

/-- Right-summand constructor for `UnitIntervalSumPrinted J`. -/
def UnitIntervalSumPrinted.inr {J : Type*} (j : J) : UnitIntervalSumPrinted J :=
  ⟨Sum.inr j⟩

/-- Partial order on `UnitIntervalSumPrinted J` placing `J` strictly above `[0, 1]`. -/
instance instPartialOrderUnitIntervalSumPrinted (J : Type*) :
    PartialOrder (UnitIntervalSumPrinted J) where
  le u v := unitIntervalSumLE u.toSum v.toSum
  le_refl u := unitIntervalSumLE_refl u.toSum
  le_trans _ _ _ := unitIntervalSumLE_trans
  le_antisymm _ _ huv hvu := UnitIntervalSumPrinted.ext (unitIntervalSumLE_antisymm huv hvu)

@[simp, grind =]
theorem UnitIntervalSumPrinted.inl_le_inl_iff {J : Type*} {x y : Set.Icc (0 : ℝ) 1} :
    (UnitIntervalSumPrinted.inl x : UnitIntervalSumPrinted J) ≤ UnitIntervalSumPrinted.inl y ↔
      x ≤ y := Iff.rfl

@[simp]
theorem UnitIntervalSumPrinted.inl_le_inr {J : Type*} (x : Set.Icc (0 : ℝ) 1) (j : J) :
    (UnitIntervalSumPrinted.inl x : UnitIntervalSumPrinted J) ≤ UnitIntervalSumPrinted.inr j :=
  trivial

@[simp]
theorem UnitIntervalSumPrinted.not_inr_le_inl {J : Type*} (j : J) (x : Set.Icc (0 : ℝ) 1) :
    ¬ ((UnitIntervalSumPrinted.inr j : UnitIntervalSumPrinted J) ≤ UnitIntervalSumPrinted.inl x) :=
  id

@[simp, grind =]
theorem UnitIntervalSumPrinted.inr_le_inr_iff {J : Type*} {j₁ j₂ : J} :
    (UnitIntervalSumPrinted.inr j₁ : UnitIntervalSumPrinted J) ≤ UnitIntervalSumPrinted.inr j₂ ↔
      j₁ = j₂ := Iff.rfl

/-- Printed distance function on `Set.Icc (0 : ℝ) 1 ⊕ J` with cross-distance `1 + y`. -/
noncomputable def unitIntervalSumPrintedDist {J : Type*} :
    Set.Icc (0 : ℝ) 1 ⊕ J → Set.Icc (0 : ℝ) 1 ⊕ J → ℝ := by
  classical
  exact fun u v ↦ match u, v with
    | .inl x, .inl y => |(x : ℝ) - (y : ℝ)|
    | .inr j₁, .inr j₂ => if j₁ = j₂ then 0 else 1
    | .inr _, .inl y => 1 + (y : ℝ)
    | .inl x, .inr _ => 1 + (x : ℝ)

/-- Metric space structure on `UnitIntervalSumPrinted J`: the printed cross-distance `1 + y` is a
genuine metric on `[0, 1] ⊔ J` for every type `J`. -/
noncomputable instance instMetricSpaceUnitIntervalSumPrinted (J : Type*) :
    MetricSpace (UnitIntervalSumPrinted J) where
  dist u v := unitIntervalSumPrintedDist u.toSum v.toSum
  dist_self
    | ⟨.inl _⟩ => by simp [unitIntervalSumPrintedDist]
    | ⟨.inr _⟩ => by simp [unitIntervalSumPrintedDist]
  dist_comm
    | ⟨.inl x⟩, ⟨.inl y⟩ => by simp [unitIntervalSumPrintedDist, abs_sub_comm]
    | ⟨.inr j₁⟩, ⟨.inr j₂⟩ => by classical simp [unitIntervalSumPrintedDist, eq_comm]
    | ⟨.inl _⟩, ⟨.inr _⟩ => rfl
    | ⟨.inr _⟩, ⟨.inl _⟩ => rfl
  dist_triangle u v w := by
    classical
    rcases u with ⟨x₁ | j₁⟩ <;> rcases v with ⟨x₂ | j₂⟩ <;> rcases w with ⟨x₃ | j₃⟩ <;>
      simp only [unitIntervalSumPrintedDist]
    · exact abs_sub_le (x₁ : ℝ) (x₂ : ℝ) (x₃ : ℝ)
    · linarith [le_abs_self ((x₁ : ℝ) - (x₂ : ℝ))]
    · have h1 : |(x₁ : ℝ) - (x₃ : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [x₁.2.1, x₃.2.2], by linarith [x₁.2.2, x₃.2.1]⟩
      linarith [x₁.2.1, x₃.2.1]
    · split_ifs <;> linarith [x₁.2.1]
    · have hle := le_abs_self ((x₃ : ℝ) - (x₂ : ℝ)); rw [abs_sub_comm] at hle; linarith
    · by_cases h : j₁ = j₃ <;> simp [h] <;> linarith [x₂.2.1]
    · split_ifs <;> linarith [x₃.2.1]
    · by_cases h12 : j₁ = j₂ <;> by_cases h23 : j₂ = j₃ <;> by_cases h13 : j₁ = j₃ <;> simp_all
  eq_of_dist_eq_zero {u v} h := by
    classical
    rcases u with ⟨x | j₁⟩ <;> rcases v with ⟨y | j₂⟩ <;>
      simp only [unitIntervalSumPrintedDist] at h
    · exact UnitIntervalSumPrinted.ext
        (congrArg Sum.inl (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h))))
    · linarith [x.2.1]
    · linarith [y.2.1]
    · split_ifs at h with hEq
      · exact UnitIntervalSumPrinted.ext (congrArg Sum.inr hEq)
      · norm_num at h

@[simp, grind =]
theorem UnitIntervalSumPrinted.dist_inl_inl {J : Type*} (x y : Set.Icc (0 : ℝ) 1) :
    dist (UnitIntervalSumPrinted.inl x : UnitIntervalSumPrinted J)
      (UnitIntervalSumPrinted.inl y) = |(x : ℝ) - (y : ℝ)| := rfl

@[simp, grind =]
theorem UnitIntervalSumPrinted.dist_inr_inl {J : Type*} (j : J) (y : Set.Icc (0 : ℝ) 1) :
    dist (UnitIntervalSumPrinted.inr j : UnitIntervalSumPrinted J)
      (UnitIntervalSumPrinted.inl y) = 1 + (y : ℝ) := rfl

@[simp, grind =]
theorem UnitIntervalSumPrinted.dist_inl_inr {J : Type*} (x : Set.Icc (0 : ℝ) 1) (j : J) :
    dist (UnitIntervalSumPrinted.inl x : UnitIntervalSumPrinted J)
      (UnitIntervalSumPrinted.inr j) = 1 + (x : ℝ) := rfl

/-- Counterexample showing that for every nonempty `J`, `UnitIntervalSumPrinted J` fails to be
radially convex: for `j ∈ J`, one has `inl 0 < inl 1 < inr j`, while
`dist (inr j) (inl 0) = 1 < 2 = dist (inr j) (inl 1)`. -/
theorem not_isRadiallyConvex_unitIntervalSumPrinted (J : Type*) [Nonempty J] :
    ¬ IsRadiallyConvex (UnitIntervalSumPrinted J) := by
  intro hConv
  obtain ⟨j⟩ := ‹Nonempty J›
  let z : UnitIntervalSumPrinted J := .inl ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let y : UnitIntervalSumPrinted J := .inl ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  let x : UnitIntervalSumPrinted J := .inr j
  have hzy : z < y := by rw [lt_iff_le_not_ge]; simp [z, y]
  have hyx : y < x := by rw [lt_iff_le_not_ge]; simp [y, x]
  have hle := (le_max_left _ _).trans (hConv hzy hyx)
  simp only [x, y, z, UnitIntervalSumPrinted.dist_inr_inl] at hle
  norm_num at hle

/-- For every nonempty `J`, the printed space `UnitIntervalSumPrinted J` is not radial. -/
theorem not_isRadial_unitIntervalSumPrinted (J : Type*) [Nonempty J] :
    ¬ IsRadial (UnitIntervalSumPrinted J) :=
  fun hRad ↦ not_isRadiallyConvex_unitIntervalSumPrinted J hRad.isRadiallyConvex

/-- Repaired partially ordered metric space on `[0, 1] ⊔ J` where cross-distances are given by
`d(inr j, inl y) = 2 - y` and `d(inl x, inr j) = 2 - x`. -/
@[ext]
structure UnitIntervalSumRepaired (J : Type*) where
  /-- Wrap an element of `Set.Icc (0 : ℝ) 1 ⊕ J` in `UnitIntervalSumRepaired J`. -/
  ofSum ::
  /-- Underlying element of `Set.Icc (0 : ℝ) 1 ⊕ J`. -/
  toSum : Set.Icc (0 : ℝ) 1 ⊕ J

/-- Left-summand constructor for `UnitIntervalSumRepaired J`. -/
def UnitIntervalSumRepaired.inl {J : Type*} (x : Set.Icc (0 : ℝ) 1) : UnitIntervalSumRepaired J :=
  ⟨Sum.inl x⟩

/-- Right-summand constructor for `UnitIntervalSumRepaired J`. -/
def UnitIntervalSumRepaired.inr {J : Type*} (j : J) : UnitIntervalSumRepaired J :=
  ⟨Sum.inr j⟩

/-- Partial order on `UnitIntervalSumRepaired J` placing `J` strictly above `[0, 1]`. -/
instance instPartialOrderUnitIntervalSumRepaired (J : Type*) :
    PartialOrder (UnitIntervalSumRepaired J) where
  le u v := unitIntervalSumLE u.toSum v.toSum
  le_refl u := unitIntervalSumLE_refl u.toSum
  le_trans _ _ _ := unitIntervalSumLE_trans
  le_antisymm _ _ huv hvu := UnitIntervalSumRepaired.ext (unitIntervalSumLE_antisymm huv hvu)

@[simp, grind =]
theorem UnitIntervalSumRepaired.inl_le_inl_iff {J : Type*} {x y : Set.Icc (0 : ℝ) 1} :
    (UnitIntervalSumRepaired.inl x : UnitIntervalSumRepaired J) ≤ UnitIntervalSumRepaired.inl y ↔
      x ≤ y := Iff.rfl

@[simp]
theorem UnitIntervalSumRepaired.inl_le_inr {J : Type*} (x : Set.Icc (0 : ℝ) 1) (j : J) :
    (UnitIntervalSumRepaired.inl x : UnitIntervalSumRepaired J) ≤ UnitIntervalSumRepaired.inr j :=
  trivial

@[simp]
theorem UnitIntervalSumRepaired.not_inr_le_inl {J : Type*} (j : J) (x : Set.Icc (0 : ℝ) 1) :
    ¬ ((UnitIntervalSumRepaired.inr j : UnitIntervalSumRepaired J) ≤
      UnitIntervalSumRepaired.inl x) := id

@[simp, grind =]
theorem UnitIntervalSumRepaired.inr_le_inr_iff {J : Type*} {j₁ j₂ : J} :
    (UnitIntervalSumRepaired.inr j₁ : UnitIntervalSumRepaired J) ≤ UnitIntervalSumRepaired.inr j₂ ↔
      j₁ = j₂ := Iff.rfl

/-- Repaired distance function on `Set.Icc (0 : ℝ) 1 ⊕ J` with cross-distance `2 - y`. -/
noncomputable def unitIntervalSumRepairedDist {J : Type*} :
    Set.Icc (0 : ℝ) 1 ⊕ J → Set.Icc (0 : ℝ) 1 ⊕ J → ℝ := by
  classical
  exact fun u v ↦ match u, v with
    | .inl x, .inl y => |(x : ℝ) - (y : ℝ)|
    | .inr j₁, .inr j₂ => if j₁ = j₂ then 0 else 1
    | .inr _, .inl y => 2 - (y : ℝ)
    | .inl x, .inr _ => 2 - (x : ℝ)

/-- Metric space structure on `UnitIntervalSumRepaired J`. -/
noncomputable instance instMetricSpaceUnitIntervalSumRepaired (J : Type*) :
    MetricSpace (UnitIntervalSumRepaired J) where
  dist u v := unitIntervalSumRepairedDist u.toSum v.toSum
  dist_self
    | ⟨.inl _⟩ => by simp [unitIntervalSumRepairedDist]
    | ⟨.inr _⟩ => by simp [unitIntervalSumRepairedDist]
  dist_comm
    | ⟨.inl x⟩, ⟨.inl y⟩ => by simp [unitIntervalSumRepairedDist, abs_sub_comm]
    | ⟨.inr j₁⟩, ⟨.inr j₂⟩ => by classical simp [unitIntervalSumRepairedDist, eq_comm]
    | ⟨.inl _⟩, ⟨.inr _⟩ => rfl
    | ⟨.inr _⟩, ⟨.inl _⟩ => rfl
  dist_triangle u v w := by
    classical
    rcases u with ⟨x₁ | j₁⟩ <;> rcases v with ⟨x₂ | j₂⟩ <;> rcases w with ⟨x₃ | j₃⟩ <;>
      simp only [unitIntervalSumRepairedDist]
    · exact abs_sub_le (x₁ : ℝ) (x₂ : ℝ) (x₃ : ℝ)
    · have hle := le_abs_self ((x₂ : ℝ) - (x₁ : ℝ)); rw [abs_sub_comm] at hle; linarith
    · have h1 : |(x₁ : ℝ) - (x₃ : ℝ)| ≤ 1 :=
        abs_le.mpr ⟨by linarith [x₁.2.1, x₃.2.2], by linarith [x₁.2.2, x₃.2.1]⟩
      linarith [x₁.2.2, x₃.2.2]
    · split_ifs <;> linarith [x₁.2.2]
    · linarith [le_abs_self ((x₂ : ℝ) - (x₃ : ℝ))]
    · by_cases h : j₁ = j₃ <;> simp [h] <;> linarith [x₂.2.2]
    · split_ifs <;> linarith [x₃.2.2]
    · by_cases h12 : j₁ = j₂ <;> by_cases h23 : j₂ = j₃ <;> by_cases h13 : j₁ = j₃ <;> simp_all
  eq_of_dist_eq_zero {u v} h := by
    classical
    rcases u with ⟨x | j₁⟩ <;> rcases v with ⟨y | j₂⟩ <;>
      simp only [unitIntervalSumRepairedDist] at h
    · exact UnitIntervalSumRepaired.ext
        (congrArg Sum.inl (Subtype.ext (sub_eq_zero.mp (abs_eq_zero.mp h))))
    · linarith [x.2.2]
    · linarith [y.2.2]
    · split_ifs at h with hEq
      · exact UnitIntervalSumRepaired.ext (congrArg Sum.inr hEq)
      · norm_num at h

@[simp, grind =]
theorem UnitIntervalSumRepaired.dist_inl_inl {J : Type*} (x y : Set.Icc (0 : ℝ) 1) :
    dist (UnitIntervalSumRepaired.inl x : UnitIntervalSumRepaired J)
      (UnitIntervalSumRepaired.inl y) = |(x : ℝ) - (y : ℝ)| := rfl

@[simp, grind =]
theorem UnitIntervalSumRepaired.dist_inr_inl {J : Type*} (j : J) (y : Set.Icc (0 : ℝ) 1) :
    dist (UnitIntervalSumRepaired.inr j : UnitIntervalSumRepaired J)
      (UnitIntervalSumRepaired.inl y) = 2 - (y : ℝ) := rfl

@[simp, grind =]
theorem UnitIntervalSumRepaired.dist_inl_inr {J : Type*} (x : Set.Icc (0 : ℝ) 1) (j : J) :
    dist (UnitIntervalSumRepaired.inl x : UnitIntervalSumRepaired J)
      (UnitIntervalSumRepaired.inr j) = 2 - (x : ℝ) := rfl

/-- For every type `J`, the repaired partially ordered metric space `UnitIntervalSumRepaired J`
is radial. -/
theorem isRadial_unitIntervalSumRepaired (J : Type*) :
    IsRadial (UnitIntervalSumRepaired J) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨x | j₁⟩ ⟨y | j₂⟩ ⟨z | j₃⟩ hxy hzy
    · have hyx : (y : ℝ) < (x : ℝ) := not_le.mp hxy
      have hzy' : (z : ℝ) < (y : ℝ) := lt_of_le_of_ne hzy.le
        (fun hEq ↦ not_le_of_gt hzy (Subtype.ext hEq).ge)
      change |(x : ℝ) - (y : ℝ)| ≤ |(x : ℝ) - (z : ℝ)|
      rw [abs_of_pos (sub_pos.mpr hyx), abs_of_pos (sub_pos.mpr (hzy'.trans hyx))]
      linarith
    · exact False.elim hzy.le
    · exact (hxy trivial).elim
    · exact (hxy trivial).elim
    · have hzy_le : (z : ℝ) ≤ (y : ℝ) := hzy.le
      change 2 - (y : ℝ) ≤ 2 - (z : ℝ); linarith
    · exact False.elim hzy.le
    · have hj : j₁ ≠ j₂ := hxy
      change (if j₁ = j₂ then (0 : ℝ) else 1) ≤ 2 - (z : ℝ)
      split_ifs <;> [contradiction; linarith [z.2.2]]
    · exact (not_le_of_gt hzy (hzy.le : j₃ = j₂).symm).elim
  · rintro ⟨x | j₁⟩ ⟨y | j₂⟩ ⟨z | j₃⟩ hyx hyz
    · have hyx' : (y : ℝ) < (x : ℝ) := lt_of_le_of_ne hyx.le
        (fun hEq ↦ not_le_of_gt hyx (Subtype.ext hEq).ge)
      have hzy : (z : ℝ) < (y : ℝ) := not_le.mp hyz
      change |(y : ℝ) - (z : ℝ)| ≤ |(x : ℝ) - (z : ℝ)|
      rw [abs_of_pos (sub_pos.mpr hzy), abs_of_pos (sub_pos.mpr (hzy.trans hyx'))]
      linarith
    · exact (hyz trivial).elim
    · exact False.elim hyx.le
    · exact False.elim hyx.le
    · have hzy : (z : ℝ) < (y : ℝ) := not_le.mp hyz
      have habs : |(y : ℝ) - (z : ℝ)| ≤ 1 := by
        rw [abs_of_pos (sub_pos.mpr hzy)]; linarith [y.2.2, z.2.1]
      change |(y : ℝ) - (z : ℝ)| ≤ 2 - (z : ℝ); linarith [z.2.2]
    · exact (hyz trivial).elim
    · exact (not_le_of_gt hyx (hyx.le : j₂ = j₁).symm).elim
    · exact (not_le_of_gt hyx (hyx.le : j₂ = j₁).symm).elim

/-- For every type `J`, `UnitIntervalSumRepaired J` is also a metric poset (its partial order is
closed in the product topology). -/
theorem isMetricPoset_unitIntervalSumRepaired (J : Type*) :
    IsMetricPoset (UnitIntervalSumRepaired J) := by
  classical
  rw [isMetricPoset_def, isTopologicalPoset_def, ← isOpen_compl_iff, Metric.isOpen_iff]
  rintro ⟨⟨u₁ | j₁⟩, ⟨u₂ | j₂⟩⟩ hnot
  · have hlt : (u₁ : ℝ) < (u₂ : ℝ) := not_le.mp hnot
    refine ⟨((u₂ : ℝ) - (u₁ : ℝ)) / 2, by linarith, ?_⟩
    rintro ⟨⟨v₁ | k₁⟩, ⟨v₂ | k₂⟩⟩ hd <;> rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hd
    · rcases hd with ⟨hd1, hd2⟩
      change |(v₁ : ℝ) - (u₁ : ℝ)| < _ at hd1; change |(v₂ : ℝ) - (u₂ : ℝ)| < _ at hd2
      rw [abs_lt] at hd1 hd2; change ¬ ((v₂ : ℝ) ≤ (v₁ : ℝ)); linarith
    · linarith [show 2 - (u₂ : ℝ) < ((u₂ : ℝ) - (u₁ : ℝ)) / 2 from hd.2, u₁.2.1, u₂.2.2]
    · linarith [show 2 - (u₁ : ℝ) < ((u₂ : ℝ) - (u₁ : ℝ)) / 2 from hd.1, u₁.2.1, u₂.2.2]
    · linarith [show 2 - (u₁ : ℝ) < ((u₂ : ℝ) - (u₁ : ℝ)) / 2 from hd.1, u₁.2.1, u₂.2.2]
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨⟨v₁ | k₁⟩, ⟨v₂ | k₂⟩⟩ hd <;> rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hd
    · linarith [show 2 - (v₂ : ℝ) < 1 / 2 from hd.2, v₂.2.2]
    · exact id
    · linarith [show 2 - (u₁ : ℝ) < 1 / 2 from hd.1, u₁.2.2]
    · linarith [show 2 - (u₁ : ℝ) < 1 / 2 from hd.1, u₁.2.2]
  · exact (hnot trivial).elim
  · have hne : j₂ ≠ j₁ := hnot
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro ⟨⟨v₁ | k₁⟩, ⟨v₂ | k₂⟩⟩ hd <;> rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hd
    · linarith [show 2 - (v₁ : ℝ) < 1 / 2 from hd.1, v₁.2.2]
    · exact id
    · linarith [show 2 - (v₂ : ℝ) < 1 / 2 from hd.2, v₂.2.2]
    · rcases hd with ⟨hd1, hd2⟩
      change (if k₁ = j₁ then (0 : ℝ) else 1) < 1 / 2 at hd1
      change (if k₂ = j₂ then (0 : ℝ) else 1) < 1 / 2 at hd2
      have hk1 : k₁ = j₁ := by by_contra h; simp [h] at hd1; norm_num at hd1
      have hk2 : k₂ = j₂ := by by_contra h; simp [h] at hd2; norm_num at hd2
      subst hk1 hk2; exact hne

end UnitIntervalSum

end Papers.arxiv_2305_00511
