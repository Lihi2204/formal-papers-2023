module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Papers.arxiv_2305_03163.IsoscelesFree

import Mathlib.Tactic.FinCases

/-!
# Boolean Metric Spaces and Affine Isometry Torsors

This module formalizes the first part of Section 4 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 708–794) in Lean under standard Lean axioms.

## Main declarations

- `IsBooleanMetricSpace`, `isBooleanMetricSpace_def`, `isBooleanMetricSpace_congr`,
  `IsIsoscelesFree.isBooleanMetricSpace`: Boolean metric spaces and invariance properties.
- `IsInvariantMetric`, `isInvariantMetric_def`, `SeminormedAddCommGroup.isInvariantMetric`,
  `AddGroupNorm.isInvariantMetric`, `AddGroupNorm.dist_eq_sub`, `AddGroupNorm.norm_eq_dist_zero`,
  `IsInvariantMetric.toAddGroupSeminorm`, `IsInvariantMetric.toAddGroupNorm`,
  `IsInvariantMetric.toAddGroupNorm_apply`, `IsInvariantMetric.toAddGroupNorm_sub`,
  `IsInvariantMetric.toAddGroupNorm_toNormedAddCommGroup`, `isometry_iff_norm_map`,
  `zmod2_eq_zero_or_one`, `zmod2_add_self`, `zmod_two_norm_smul`,
  `addMonoidHom_zmod_two_linear`, `translationIsometryEquiv`, `discreteAddGroupNorm`,
  `discreteIsometryEquiv`, `exists_zero_preserving_isometryEquiv_not_additive`:
  correspondence between group norms and invariant metrics, `ZMod 2`-linearity of additive maps
  between Boolean groups, and a discrete counterexample for non-additive zero-fixing isometries.
- `dist_self_apply_eq_of_comm`, `autGroupNorm`, `autGroupNorm_apply`,
  `isUniquelyHomogeneousOfDegree_one_of_comm`, `BooleanAut`, `BooleanAut.equiv`,
  `commGroupOfComm`, `BooleanAut.addCommGroupOfComm`, `BooleanAut.addGroupNormOfComm`,
  `BooleanAut.normedAddCommGroupOfComm`, `BooleanAut.norm_eq_ofComm`,
  `BooleanAut.dist_eq_ofComm`, `BooleanAut.evalIsometryEquiv`, `isBooleanGroup_of_comm`,
  `isBooleanGroup_isometryEquiv_iff_comm`, `zmodTwoNormedField`,
  `IsBooleanMetricSpace.autNormedAddCommGroup`, `IsBooleanMetricSpace.autModule`,
  `IsBooleanMetricSpace.autNormedSpace`, `IsBooleanMetricSpace.existsUnique_aut`,
  `IsBooleanMetricSpace.normedAddTorsor`, `IsBooleanMetricSpace.eval_vaddConst`,
  `IsBooleanMetricSpace.evalAffineIsometryEquiv`: Abelianness vs Booleanity of `Aut(X)`,
  the displacement norm on `Aut(X)`, and the `ZMod 2`-affine normed torsor structure on a Boolean
  metric space.

## Source correspondence

- Boolean metric space definition (`main.tex` lines 710–720): `IsBooleanMetricSpace`,
  `isBooleanMetricSpace_congr`, `IsIsoscelesFree.isBooleanMetricSpace`.
- Group norms, invariant metrics, and `ZMod 2`-linear spaces (`main.tex` lines 724–738):
  `IsInvariantMetric`, `AddGroupNorm.isInvariantMetric`, `IsInvariantMetric.toAddGroupNorm`,
  `isometry_iff_norm_map`, `zmod_two_norm_smul`,
  `exists_zero_preserving_isometryEquiv_not_additive`.
- `\label{thm:Boolean}` (`main.tex` lines 740–776): `dist_self_apply_eq_of_comm`, `autGroupNorm`,
  `isUniquelyHomogeneousOfDegree_one_of_comm`, `BooleanAut.evalIsometryEquiv`,
  `isBooleanGroup_of_comm`.
- `\label{cor:Boolean}` (`main.tex` lines 778–780): `isBooleanGroup_isometryEquiv_iff_comm`.
- Affine space corollary (`main.tex` lines 782–794): `IsBooleanMetricSpace.normedAddTorsor`,
  `IsBooleanMetricSpace.eval_vaddConst`, `IsBooleanMetricSpace.evalAffineIsometryEquiv`.

## Formalization Notes

- Statement discrepancy in `main.tex` lines 735 and 738: the prose states without an additivity
  hypothesis that norm-preserving maps correspond to isometric embeddings preserving $0$, and that
  isometric embeddings preserving $0$ between normed $\mathbb{Z}_2$-linear spaces are linear.
  Without assuming that the map is a group homomorphism, a norm-preserving map fixing $0$ need not
  be injective, and even a bijective isometry fixing $0$ need not be additive or
  $\mathbb{Z}_2$-linear: on `Fin 3 → ZMod 2` equipped with the discrete metric
  ($d(x, y) = 1$ for $x \neq y$), swapping $e_0$ and $e_1$ while fixing all other vectors is a
  zero-preserving isometric automorphism that fails additivity at $(e_0, e_2)$
  (`exists_zero_preserving_isometryEquiv_not_additive`). Restricting to additive homomorphisms
  `f : X →+ Y`, norm preservation is equivalent to being an isometry (`isometry_iff_norm_map`),
  and every additive homomorphism between Boolean groups is $\mathbb{Z}_2$-linear
  (`addMonoidHom_zmod_two_linear`).
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Boolean metric spaces -/

/-- A metric space $X$ is Boolean if it is nonempty, $1$-homogeneous, and its isometric
automorphism group `X ≃ᵢ X` is a Boolean group. -/
def IsBooleanMetricSpace (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ IsHomogeneousOfDegree X 1 ∧ IsBooleanGroup (X ≃ᵢ X)

/-- Definitional characterization of `IsBooleanMetricSpace`. -/
theorem isBooleanMetricSpace_def (X : Type*) [MetricSpace X] :
    IsBooleanMetricSpace X ↔ Nonempty X ∧ IsHomogeneousOfDegree X 1 ∧ IsBooleanGroup (X ≃ᵢ X) :=
  Iff.rfl

section BooleanMetricBasic

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A Boolean metric space is nonempty. -/
theorem IsBooleanMetricSpace.nonempty (hX : IsBooleanMetricSpace X) : Nonempty X := hX.1

/-- A Boolean metric space is $1$-homogeneous. -/
theorem IsBooleanMetricSpace.isHomogeneousOfDegree_one (hX : IsBooleanMetricSpace X) :
    IsHomogeneousOfDegree X 1 := hX.2.1

/-- The isometry group of a Boolean metric space is a Boolean group. -/
theorem IsBooleanMetricSpace.isBooleanGroup (hX : IsBooleanMetricSpace X) :
    IsBooleanGroup (X ≃ᵢ X) := hX.2.2

private def autConjMulEquiv (e : X ≃ᵢ Y) : (X ≃ᵢ X) ≃* (Y ≃ᵢ Y) where
  toFun f := e.symm.trans (f.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv f := IsometryEquiv.ext fun x ↦ by simp
  right_inv g := IsometryEquiv.ext fun y ↦ by simp
  map_mul' f g := IsometryEquiv.ext fun y ↦ by simp [IsometryEquiv.mul_apply]

/-- Isometric equivalence preserves the Boolean metric space property. -/
theorem isBooleanMetricSpace_congr (e : X ≃ᵢ Y) :
    IsBooleanMetricSpace X ↔ IsBooleanMetricSpace Y := by
  simp only [isBooleanMetricSpace_def]
  exact and_congr e.toEquiv.nonempty_congr
    (and_congr (isHomogeneousOfDegree_congr e)
      (IsBooleanGroup.isBooleanGroup_congr (autConjMulEquiv e)))

/-- Every nonempty $1$-homogeneous isosceles-free metric space is Boolean. -/
theorem IsIsoscelesFree.isBooleanMetricSpace [Nonempty X] [IsIsoscelesFree X]
    (h1 : IsHomogeneousOfDegree X 1) : IsBooleanMetricSpace X :=
  ⟨‹_›, h1, IsIsoscelesFree.isBooleanGroup_isometryEquiv⟩

end BooleanMetricBasic

/-! ### Group norms, invariant metrics, and $\mathbb{Z}_2$-linear spaces -/

/-- A pseudometric on an additive commutative group $X$ is invariant if
$d(x + z, y + z) = d(x, y)$ for all $x, y, z \in X$. -/
def IsInvariantMetric (X : Type*) [AddCommGroup X] [PseudoMetricSpace X] : Prop :=
  ∀ x y z : X, dist (x + z) (y + z) = dist x y

/-- Definitional characterization of `IsInvariantMetric`. -/
theorem isInvariantMetric_def (X : Type*) [AddCommGroup X] [PseudoMetricSpace X] :
    IsInvariantMetric X ↔ ∀ x y z : X, dist (x + z) (y + z) = dist x y := Iff.rfl

section InvariantMetric

/-- The metric on any seminormed additive commutative group is translation-invariant. -/
theorem SeminormedAddCommGroup.isInvariantMetric (X : Type*) [SeminormedAddCommGroup X] :
    IsInvariantMetric X := fun x y z ↦ by
  simp only [dist_eq_norm, add_sub_add_right_eq_sub]

/-- The metric induced by an `AddGroupNorm` is invariant. -/
theorem AddGroupNorm.isInvariantMetric {X : Type*} [AddCommGroup X] (n : AddGroupNorm X) :
    let _ := n.toNormedAddCommGroup
    IsInvariantMetric X := by
  let _ := n.toNormedAddCommGroup
  exact SeminormedAddCommGroup.isInvariantMetric X

/-- The distance induced by `AddGroupNorm.toNormedAddCommGroup` on an `AddCommGroup` is
`n (x - y)`. -/
theorem AddGroupNorm.dist_eq_sub {X : Type*} [AddCommGroup X] (n : AddGroupNorm X) (x y : X) :
    let _ := n.toNormedAddCommGroup
    dist x y = n (x - y) := by
  dsimp only
  let _ := n.toNormedAddCommGroup
  rw [dist_eq_norm]
  rfl

/-- The norm induced by `AddGroupNorm.toNormedAddCommGroup` satisfies `‖x‖ = dist x 0`. -/
theorem AddGroupNorm.norm_eq_dist_zero {X : Type*} [AddCommGroup X] (n : AddGroupNorm X) (x : X) :
    let _ := n.toNormedAddCommGroup
    ‖x‖ = dist x 0 := by
  dsimp only
  let _ := n.toNormedAddCommGroup
  exact (dist_zero_right x).symm

/-- The group seminorm $x \mapsto d(x, 0)$ induced by an invariant pseudometric on an additive
commutative group. -/
def IsInvariantMetric.toAddGroupSeminorm {X : Type*} [AddCommGroup X] [PseudoMetricSpace X]
    (h : IsInvariantMetric X) : AddGroupSeminorm X where
  toFun x := dist x 0
  map_zero' := dist_self 0
  add_le' x y := by
    calc dist (x + y) 0 ≤ dist (x + y) y + dist y 0 := dist_triangle _ _ _
      _ = dist (x + y) (0 + y) + dist y 0 := by rw [zero_add]
      _ = dist x 0 + dist y 0 := by rw [h x 0 y]
  neg' x := by
    calc dist (-x) 0 = dist (-x + x) (0 + x) := (h (-x) 0 x).symm
      _ = dist 0 x := by rw [neg_add_cancel, zero_add]
      _ = dist x 0 := dist_comm 0 x

/-- The group norm $x \mapsto d(x, 0)$ induced by an invariant metric on an additive commutative
group. -/
def IsInvariantMetric.toAddGroupNorm {X : Type*} [AddCommGroup X] [MetricSpace X]
    (h : IsInvariantMetric X) : AddGroupNorm X where
  toAddGroupSeminorm := h.toAddGroupSeminorm
  eq_zero_of_map_eq_zero' _ hx := dist_eq_zero.mp hx

@[simp, grind =]
theorem IsInvariantMetric.toAddGroupNorm_apply {X : Type*} [AddCommGroup X] [MetricSpace X]
    (h : IsInvariantMetric X) (x : X) : h.toAddGroupNorm x = dist x 0 := rfl

/-- The group norm induced by an invariant metric recovers distances via `h.toAddGroupNorm (x - y) =
dist x y`. -/
theorem IsInvariantMetric.toAddGroupNorm_sub {X : Type*} [AddCommGroup X] [MetricSpace X]
    (h : IsInvariantMetric X) (x y : X) : h.toAddGroupNorm (x - y) = dist x y := by
  change dist (x - y) 0 = dist x y
  calc dist (x - y) 0 = dist (x - y + y) (0 + y) := (h (x - y) 0 y).symm
    _ = dist x y := by rw [sub_add_cancel, zero_add]

/-- Extracting the invariant-metric norm from `AddGroupNorm.toNormedAddCommGroup` recovers the
original `AddGroupNorm`. -/
theorem IsInvariantMetric.toAddGroupNorm_toNormedAddCommGroup {X : Type*} [AddCommGroup X]
    (n : AddGroupNorm X) :
    let _ := n.toNormedAddCommGroup
    (AddGroupNorm.isInvariantMetric n).toAddGroupNorm = n := by
  dsimp only
  let _ := n.toNormedAddCommGroup
  ext x
  rw [IsInvariantMetric.toAddGroupNorm_apply, dist_zero_right]
  rfl

/-- Two invariant metrics on `X` agree everywhere iff they induce the same `AddGroupNorm`. -/
theorem IsInvariantMetric.dist_eq_iff_toAddGroupNorm_eq {X : Type*} [AddCommGroup X]
    (m₁ m₂ : MetricSpace X) (h₁ : @IsInvariantMetric X _ m₁.toPseudoMetricSpace)
    (h₂ : @IsInvariantMetric X _ m₂.toPseudoMetricSpace) :
    (∀ x y : X, @dist X m₁.toDist x y = @dist X m₂.toDist x y) ↔
      @IsInvariantMetric.toAddGroupNorm X _ m₁ h₁ =
        @IsInvariantMetric.toAddGroupNorm X _ m₂ h₂ := by
  constructor
  · intro hdist
    ext x
    exact hdist x 0
  · intro hn x y
    rw [← @IsInvariantMetric.toAddGroupNorm_sub X _ m₁ h₁ x y,
      ← @IsInvariantMetric.toAddGroupNorm_sub X _ m₂ h₂ x y, hn]

/-- An additive homomorphism between seminormed additive commutative groups is an isometry iff it
preserves the norm. -/
theorem isometry_iff_norm_map {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X →+ Y) : Isometry f ↔ ∀ x : X, ‖f x‖ = ‖x‖ := by
  refine ⟨fun hf x ↦ ?_, fun hf ↦ Isometry.of_dist_eq fun x y ↦ ?_⟩
  · simpa only [dist_zero_right, map_zero] using hf.dist_eq x 0
  · simp only [dist_eq_norm, ← map_sub, hf]

/-- Case split into `0` and `1` for elements of `ZMod 2`. -/
theorem zmod2_eq_zero_or_one (α : ZMod 2) : α = 0 ∨ α = 1 := by
  fin_cases α
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every element in a `ZMod 2`-module satisfies `v + v = 0`. -/
theorem zmod2_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (v : V) :
    v + v = 0 := by
  rw [← one_smul (ZMod 2) v, ← add_smul, show (1 + 1 : ZMod 2) = 0 by decide, zero_smul]

/-- In any seminormed `ZMod 2`-module, scalar multiplication satisfies `‖α • x‖ = |α| * ‖x‖` for
the trivial norm on `ZMod 2`. -/
theorem zmod_two_norm_smul {X : Type*} [SeminormedAddCommGroup X] [Module (ZMod 2) X]
    (α : ZMod 2) (x : X) : ‖α • x‖ = (if α = 0 then (0 : ℝ) else 1) * ‖x‖ := by
  rcases zmod2_eq_zero_or_one α with rfl | rfl
  · simp
  · simp [show (1 : ZMod 2) ≠ 0 by decide]

/-- Every additive homomorphism between Boolean additive commutative groups is `ZMod 2`-linear. -/
theorem addMonoidHom_zmod_two_linear {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (hX : ∀ x : X, x + x = 0) (hY : ∀ y : Y, y + y = 0) (f : X →+ Y) :
    let _ := AddCommGroup.zmodModule (n := 2) fun x ↦ (two_nsmul x).trans (hX x)
    let _ := AddCommGroup.zmodModule (n := 2) fun y ↦ (two_nsmul y).trans (hY y)
    ∃ g : X →ₗ[ZMod 2] Y, ⇑g = f := by
  let _ := AddCommGroup.zmodModule (n := 2) fun x ↦ (two_nsmul x).trans (hX x)
  let _ := AddCommGroup.zmodModule (n := 2) fun y ↦ (two_nsmul y).trans (hY y)
  exact ⟨f.toZModLinearMap 2, rfl⟩

/-- Right translation `x ↦ x + c` as an isometric automorphism on a seminormed additive
commutative group. -/
def translationIsometryEquiv {V : Type*} [SeminormedAddCommGroup V] (c : V) : V ≃ᵢ V where
  toEquiv := Equiv.addRight c
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(a + c) - (b + c)‖ = ‖a - b‖
    rw [add_sub_add_right_eq_sub]

@[simp, grind =]
theorem translationIsometryEquiv_apply {V : Type*} [SeminormedAddCommGroup V] (c x : V) :
    translationIsometryEquiv c x = x + c := rfl

end InvariantMetric

section DiscreteNorm

/-- The discrete `AddGroupNorm` on an additive group: `‖0‖ = 0` and `‖x‖ = 1` for `x ≠ 0`. -/
def discreteAddGroupNorm (G : Type*) [AddGroup G] [DecidableEq G] : AddGroupNorm G where
  toFun x := if x = 0 then 0 else 1
  map_zero' := by simp
  add_le' x y := by
    by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  neg' x := by simp [neg_eq_zero]
  eq_zero_of_map_eq_zero' x h := by
    by_contra hx
    simp [hx] at h

@[simp, grind =]
theorem discreteAddGroupNorm_apply {G : Type*} [AddGroup G] [DecidableEq G] (x : G) :
    discreteAddGroupNorm G x = if x = 0 then 0 else 1 := rfl

/-- The distance induced by `discreteAddGroupNorm G` equals `0` on the diagonal and `1` off it. -/
theorem discrete_dist_eq {G : Type*} [AddCommGroup G] [DecidableEq G] (x y : G) :
    let _ := (discreteAddGroupNorm G).toNormedAddCommGroup
    dist x y = if x = y then 0 else 1 := by
  dsimp only
  let _ := (discreteAddGroupNorm G).toNormedAddCommGroup
  simp [AddGroupNorm.dist_eq_sub, sub_eq_zero]

/-- Any bijection `σ : G ≃ G` is an isometric automorphism for `discreteAddGroupNorm G`. -/
def discreteIsometryEquiv {G : Type*} [AddCommGroup G] [DecidableEq G] (σ : G ≃ G) :
    let _ := (discreteAddGroupNorm G).toNormedAddCommGroup
    G ≃ᵢ G :=
  let _ := (discreteAddGroupNorm G).toNormedAddCommGroup
  { toEquiv := σ
    isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
      simp only [discrete_dist_eq]
      exact if_congr σ.injective.eq_iff rfl rfl }

/-- Evaluation formula for `discreteIsometryEquiv`. -/
theorem discreteIsometryEquiv_apply {G : Type*} [AddCommGroup G] [DecidableEq G] (σ : G ≃ G)
    (x : G) :
    let _ := (discreteAddGroupNorm G).toNormedAddCommGroup
    discreteIsometryEquiv σ x = σ x := rfl

/-- On `Fin 3 → ZMod 2` equipped with the discrete metric, the transposition swapping `e₀` and `e₁`
fixes `0` and is a bijective isometry, yet is not additive. -/
theorem exists_zero_preserving_isometryEquiv_not_additive :
    ∃ (m : NormedAddCommGroup (Fin 3 → ZMod 2)) (f : @IsometryEquiv _ _
      m.toMetricSpace.toPseudoMetricSpace.toPseudoEMetricSpace
      m.toMetricSpace.toPseudoMetricSpace.toPseudoEMetricSpace),
      f 0 = 0 ∧ ¬ ∀ x y : Fin 3 → ZMod 2, f (x + y) = f x + f y := by
  let m : NormedAddCommGroup (Fin 3 → ZMod 2) :=
    (discreteAddGroupNorm (Fin 3 → ZMod 2)).toNormedAddCommGroup
  let _ := m
  let e₀ : Fin 3 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 3 → ZMod 2 := Pi.single 1 1
  let e₂ : Fin 3 → ZMod 2 := Pi.single 2 1
  have h0e0 : (0 : Fin 3 → ZMod 2) ≠ e₀ := fun h ↦ by simpa [e₀] using congrFun h 0
  have h0e1 : (0 : Fin 3 → ZMod 2) ≠ e₁ := fun h ↦ by simpa [e₁] using congrFun h 1
  have he02_0 : e₀ + e₂ ≠ e₀ := fun h ↦ by simpa [e₀, e₂] using congrFun h 2
  have he02_1 : e₀ + e₂ ≠ e₁ := fun h ↦ by simpa [e₀, e₁, e₂] using congrFun h 0
  have he2_0 : e₂ ≠ e₀ := fun h ↦ by simpa [e₀, e₂] using congrFun h 0
  have he2_1 : e₂ ≠ e₁ := fun h ↦ by simpa [e₁, e₂] using congrFun h 1
  let f := discreteIsometryEquiv (Equiv.swap e₀ e₁)
  refine ⟨m, f, Equiv.swap_apply_of_ne_of_ne h0e0 h0e1, fun hadd ↦ ?_⟩
  have hspec := hadd e₀ e₂
  change Equiv.swap e₀ e₁ (e₀ + e₂) = Equiv.swap e₀ e₁ e₀ + Equiv.swap e₀ e₁ e₂ at hspec
  rw [Equiv.swap_apply_of_ne_of_ne he02_0 he02_1, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne he2_0 he2_1] at hspec
  simpa [e₀, e₁, e₂] using congrFun hspec 0

end DiscreteNorm

/-! ### Abelian isometry groups and Boolean torsors -/

section CommutativeAut

variable {X : Type*} [MetricSpace X]

/-- In a $1$-homogeneous metric space with Abelian isometry group, the displacement `dist x (f x)`
of any automorphism `f` is independent of `x`. -/
theorem dist_self_apply_eq_of_comm (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (f : X ≃ᵢ X) (x y : X) :
    dist x (f x) = dist y (f y) := by
  obtain ⟨g, hg⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  calc dist x (f x) = dist (g x) (g (f x)) := (g.dist_eq x (f x)).symm
    _ = dist y ((g * f) x) := by rw [hg, IsometryEquiv.mul_apply]
    _ = dist y ((f * g) x) := by rw [hcomm f g]
    _ = dist y (f y) := by rw [IsometryEquiv.mul_apply, hg]

/-- The displacement `GroupNorm` on `X ≃ᵢ X` for a nonempty $1$-homogeneous metric space with
Abelian isometry group. -/
noncomputable def autGroupNorm [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) : GroupNorm (X ≃ᵢ X) where
  toFun f := dist (Classical.arbitrary X) (f (Classical.arbitrary X))
  map_one' := dist_self _
  mul_le' f g := by
    let a := Classical.arbitrary X
    calc dist a ((f * g) a) = dist a (f (g a)) := rfl
      _ ≤ dist a (f a) + dist (f a) (f (g a)) := dist_triangle _ _ _
      _ = dist a (f a) + dist a (g a) := by rw [f.dist_eq a (g a)]
  inv' f := by
    let a := Classical.arbitrary X
    calc dist a (f⁻¹ a) = dist (f⁻¹ a) a := dist_comm a (f⁻¹ a)
      _ = dist (f (f⁻¹ a)) (f a) := (f.dist_eq (f⁻¹ a) a).symm
      _ = dist a (f a) := by rw [IsometryEquiv.apply_inv_self]
  eq_one_of_map_eq_zero' f hf := IsometryEquiv.ext fun x ↦ by
    have hfx : dist x (f x) = 0 :=
      (dist_self_apply_eq_of_comm h1 hcomm f x (Classical.arbitrary X)).trans hf
    exact (dist_eq_zero.mp hfx).symm

/-- Evaluation of `autGroupNorm` at any point `x : X` equals `dist x (f x)`. -/
theorem autGroupNorm_apply [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (f : X ≃ᵢ X) (x : X) :
    autGroupNorm h1 hcomm f = dist x (f x) :=
  dist_self_apply_eq_of_comm h1 hcomm f (Classical.arbitrary X) x

/-- Every $1$-homogeneous metric space with Abelian isometry group is uniquely $1$-homogeneous. -/
theorem isUniquelyHomogeneousOfDegree_one_of_comm (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) : IsUniquelyHomogeneousOfDegree X 1 := by
  rw [isUniquelyHomogeneousOfDegree_one_iff]
  intro x y
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  refine ⟨F, hF, fun G hG ↦ ?_⟩
  have hne : Nonempty X := ⟨x⟩
  have hnorm : @autGroupNorm X _ hne h1 hcomm (F⁻¹ * G) = 0 := by
    rw [autGroupNorm_apply h1 hcomm (F⁻¹ * G) x, IsometryEquiv.mul_apply, hG, ← hF,
      IsometryEquiv.inv_apply_self, dist_self]
  exact (inv_mul_eq_one.mp
    ((@autGroupNorm X _ hne h1 hcomm).eq_one_of_map_eq_zero' _ hnorm)).symm

end CommutativeAut

/-- Wrapper around `X ≃ᵢ X` used to endow the automorphism group of a Boolean metric space with
its additive normed `ZMod 2`-vector space structure without polluting `X ≃ᵢ X` instances. -/
@[ext]
structure BooleanAut (X : Type*) [PseudoMetricSpace X] where
  /-- Underlying isometric automorphism of `X`. -/
  toIsometryEquiv : X ≃ᵢ X

/-- Canonical equivalence between `BooleanAut X` and `X ≃ᵢ X`. -/
def BooleanAut.equiv (X : Type*) [PseudoMetricSpace X] : BooleanAut X ≃ (X ≃ᵢ X) :=
  ⟨BooleanAut.toIsometryEquiv, BooleanAut.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem BooleanAut.equiv_apply {X : Type*} [PseudoMetricSpace X] (f : BooleanAut X) :
    BooleanAut.equiv X f = f.toIsometryEquiv := rfl

@[simp, grind =]
theorem BooleanAut.equiv_symm_apply {X : Type*} [PseudoMetricSpace X] (f : X ≃ᵢ X) :
    (BooleanAut.equiv X).symm f = ⟨f⟩ := rfl

section CommutativeAutStruct

variable {X : Type*} [MetricSpace X]

/-- The `CommGroup` structure on `X ≃ᵢ X` when `X ≃ᵢ X` is Abelian. -/
@[instance_reducible]
def commGroupOfComm (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) : CommGroup (X ≃ᵢ X) where
  mul_comm := hcomm

/-- The `AddCommGroup` structure on `BooleanAut X` when `X ≃ᵢ X` is Abelian. -/
@[instance_reducible]
def BooleanAut.addCommGroupOfComm (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) :
    AddCommGroup (BooleanAut X) :=
  let _ := commGroupOfComm hcomm
  ((BooleanAut.equiv X).trans Additive.ofMul).addCommGroup

/-- The `AddGroupNorm` on `BooleanAut X` induced by `autGroupNorm`. -/
noncomputable def BooleanAut.addGroupNormOfComm [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) :
    let _ := BooleanAut.addCommGroupOfComm hcomm
    AddGroupNorm (BooleanAut X) :=
  let _ := BooleanAut.addCommGroupOfComm hcomm
  { toFun := fun f ↦ autGroupNorm h1 hcomm f.toIsometryEquiv
    map_zero' := (autGroupNorm h1 hcomm).map_one'
    add_le' := fun _ _ ↦ (autGroupNorm h1 hcomm).mul_le' _ _
    neg' := fun _ ↦ (autGroupNorm h1 hcomm).inv' _
    eq_zero_of_map_eq_zero' := fun _ hf ↦
      BooleanAut.ext ((autGroupNorm h1 hcomm).eq_one_of_map_eq_zero' _ hf) }

/-- The `NormedAddCommGroup` structure on `BooleanAut X` induced by the displacement norm
when `X` is nonempty, $1$-homogeneous, and has Abelian isometry group. -/
@[instance_reducible]
noncomputable def BooleanAut.normedAddCommGroupOfComm [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) : NormedAddCommGroup (BooleanAut X) :=
  let _ := BooleanAut.addCommGroupOfComm hcomm
  (BooleanAut.addGroupNormOfComm h1 hcomm).toNormedAddCommGroup

/-- In `BooleanAut X`, the norm of `f` equals `dist x (f.toIsometryEquiv x)`. -/
theorem BooleanAut.norm_eq_ofComm [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (f : BooleanAut X) (x : X) :
    let _ := BooleanAut.normedAddCommGroupOfComm h1 hcomm
    ‖f‖ = dist x (f.toIsometryEquiv x) := by
  dsimp only
  exact autGroupNorm_apply h1 hcomm f.toIsometryEquiv x

/-- In `BooleanAut X`, `dist f g` equals
`dist (f.toIsometryEquiv x) (g.toIsometryEquiv x)`. -/
theorem BooleanAut.dist_eq_ofComm [Nonempty X] (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (f g : BooleanAut X) (x : X) :
    let _ := BooleanAut.normedAddCommGroupOfComm h1 hcomm
    dist f g = dist (f.toIsometryEquiv x) (g.toIsometryEquiv x) := by
  dsimp only
  let _ := BooleanAut.normedAddCommGroupOfComm h1 hcomm
  rw [dist_eq_norm]
  change autGroupNorm h1 hcomm (f.toIsometryEquiv * g.toIsometryEquiv⁻¹) = _
  rw [autGroupNorm_apply h1 hcomm _ (g.toIsometryEquiv x), IsometryEquiv.mul_apply,
    IsometryEquiv.inv_apply_self, dist_comm]

/-- For a $1$-homogeneous space with Abelian isometry group, `evalMap a` induces a bijective
isometry `BooleanAut X ≃ᵢ X`. -/
noncomputable def BooleanAut.evalIsometryEquiv (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (a : X) :
    let _ := let _ : Nonempty X := ⟨a⟩; BooleanAut.normedAddCommGroupOfComm h1 hcomm
    BooleanAut X ≃ᵢ X :=
  let _ : Nonempty X := ⟨a⟩
  let _ := BooleanAut.normedAddCommGroupOfComm h1 hcomm
  let hbij : Function.Bijective (fun f : BooleanAut X ↦ evalMap a f.toIsometryEquiv) := by
    have hev := isUniquelyHomogeneousOfDegree_one_iff_bijective_evalMap.mp
      (isUniquelyHomogeneousOfDegree_one_of_comm h1 hcomm) a
    exact ⟨fun _ _ h ↦ BooleanAut.ext (hev.1 h), fun y ↦
      let ⟨f, hf⟩ := hev.2 y; ⟨⟨f⟩, hf⟩⟩
  { toEquiv := Equiv.ofBijective _ hbij
    isometry_toFun := Isometry.of_dist_eq fun f g ↦
      (BooleanAut.dist_eq_ofComm h1 hcomm f g a).symm }

/-- Pointwise evaluation formula for `BooleanAut.evalIsometryEquiv`. -/
theorem BooleanAut.evalIsometryEquiv_apply (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) (a : X) (f : BooleanAut X) :
    BooleanAut.evalIsometryEquiv h1 hcomm a f = evalMap a f.toIsometryEquiv := rfl

/-- Every $1$-homogeneous metric space with Abelian isometry group has a Boolean isometry group.
-/
theorem isBooleanGroup_of_comm (h1 : IsHomogeneousOfDegree X 1)
    (hcomm : ∀ f g : X ≃ᵢ X, f * g = g * f) : IsBooleanGroup (X ≃ᵢ X) := by
  by_cases hne : Nonempty X
  · obtain ⟨a⟩ := hne
    have : Nonempty X := ⟨a⟩
    let m := BooleanAut.normedAddCommGroupOfComm h1 hcomm
    let _ := m
    have hu_aut : @IsUniquelyHomogeneousOfDegree (BooleanAut X)
        m.toSeminormedAddCommGroup.toPseudoMetricSpace 1 :=
      (isUniquelyHomogeneousOfDegree_congr
        (BooleanAut.evalIsometryEquiv h1 hcomm a)).mpr
        (isUniquelyHomogeneousOfDegree_one_of_comm h1 hcomm)
    let negIso : BooleanAut X ≃ᵢ BooleanAut X :=
      { toEquiv := Equiv.neg (BooleanAut X)
        isometry_toFun := Isometry.of_dist_eq fun f g ↦ by
          simp [dist_eq_norm, neg_add_eq_sub, norm_sub_rev] }
    obtain ⟨_, _, hu⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp hu_aut 0 0
    have hneg_id : negIso = IsometryEquiv.refl (BooleanAut X) :=
      (hu negIso (by simp [negIso])).trans (hu (IsometryEquiv.refl _) rfl).symm
    intro f
    have hinv : f⁻¹ = f := congrArg BooleanAut.toIsometryEquiv (DFunLike.congr_fun hneg_id ⟨f⟩)
    calc f * f = f⁻¹ * f := by rw [hinv]
      _ = 1 := inv_mul_cancel f
  · intro f
    exact IsometryEquiv.ext fun x ↦ absurd ⟨x⟩ hne

/-- For a $1$-homogeneous metric space $X$, `X ≃ᵢ X` is Abelian iff it is Boolean. -/
theorem isBooleanGroup_isometryEquiv_iff_comm (h1 : IsHomogeneousOfDegree X 1) :
    (∀ f g : X ≃ᵢ X, f * g = g * f) ↔ IsBooleanGroup (X ≃ᵢ X) :=
  ⟨isBooleanGroup_of_comm h1, fun hB f g ↦ hB.mul_comm f g⟩

end CommutativeAutStruct

section BooleanTorsor

/-- The trivial `NormedField` structure on `ZMod 2`, where `‖0‖ = 0` and `‖1‖ = 1`. -/
@[instance_reducible]
noncomputable def zmodTwoNormedField : NormedField (ZMod 2) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  AbsoluteValue.toNormedField (AbsoluteValue.trivial (S := ℝ) (R := ZMod 2))

/-- The `NormedAddCommGroup` structure on `BooleanAut X` for a Boolean metric space `X`. -/
@[instance_reducible]
noncomputable def IsBooleanMetricSpace.autNormedAddCommGroup {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) : NormedAddCommGroup (BooleanAut X) :=
  let _ := hX.nonempty
  BooleanAut.normedAddCommGroupOfComm hX.isHomogeneousOfDegree_one
    (fun f g ↦ hX.isBooleanGroup.mul_comm f g)

/-- The `ZMod 2`-vector space structure on `BooleanAut X` for a Boolean metric space `X`. -/
@[instance_reducible]
noncomputable def IsBooleanMetricSpace.autModule {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) :
    @Module (ZMod 2) (BooleanAut X) _
      hX.autNormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid :=
  let _ := hX.autNormedAddCommGroup
  AddCommGroup.zmodModule (n := 2) fun f ↦ BooleanAut.ext <| by
    rw [two_nsmul]
    change f.toIsometryEquiv * f.toIsometryEquiv = 1
    exact hX.isBooleanGroup.mul_self_eq_one f.toIsometryEquiv

/-- The `NormedSpace (ZMod 2)` structure on `BooleanAut X` for a Boolean metric space `X`
over `zmodTwoNormedField`. -/
@[instance_reducible]
noncomputable def IsBooleanMetricSpace.autNormedSpace {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) :
    @NormedSpace (ZMod 2) (BooleanAut X) zmodTwoNormedField
      hX.autNormedAddCommGroup.toSeminormedAddCommGroup :=
  let _ := zmodTwoNormedField
  let _ := hX.autNormedAddCommGroup
  let _ := hX.autModule
  { toModule := hX.autModule
    norm_smul_le := fun a f ↦ by
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp [show (0 : ZMod 2) • f = 0 from zero_smul _ _]
      · simp }

/-- Unique automorphism existence for `BooleanAut` differences on a Boolean metric space. -/
theorem IsBooleanMetricSpace.existsUnique_aut {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) (y x : X) : ∃! f : X ≃ᵢ X, f x = y :=
  isUniquelyHomogeneousOfDegree_one_iff.mp
    (isUniquelyHomogeneousOfDegree_one_of_comm hX.isHomogeneousOfDegree_one
      (fun f g ↦ hX.isBooleanGroup.mul_comm f g)) x y

/-- The canonical action of `BooleanAut X` on a Boolean metric space `X` makes `X` into a
`NormedAddTorsor` over `BooleanAut X`. -/
@[instance_reducible]
noncomputable def IsBooleanMetricSpace.normedAddTorsor {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) :
    let _ := hX.autNormedAddCommGroup
    NormedAddTorsor (BooleanAut X) X :=
  let _ := hX.autNormedAddCommGroup
  let _ := hX.nonempty
  { vadd := fun f x ↦ f.toIsometryEquiv x
    zero_vadd := fun _ ↦ rfl
    add_vadd := fun _ _ _ ↦ rfl
    vsub := fun y x ↦ ⟨Classical.choose (hX.existsUnique_aut y x).exists⟩
    nonempty := hX.nonempty
    vsub_vadd' := fun y x ↦ Classical.choose_spec (hX.existsUnique_aut y x).exists
    vadd_vsub' := fun f x ↦ BooleanAut.ext <| by
      obtain ⟨F, _, huniq⟩ := hX.existsUnique_aut (f.toIsometryEquiv x) x
      exact (huniq _ (Classical.choose_spec
        (hX.existsUnique_aut (f.toIsometryEquiv x) x).exists)).trans (huniq f.1 rfl).symm
    dist_eq_norm' := fun y x ↦ by
      rw [BooleanAut.norm_eq_ofComm _ _ _ x,
        Classical.choose_spec (hX.existsUnique_aut y x).exists, dist_comm] }

/-- On a Boolean metric space `X`, `f +ᵥ x` equals `f.toIsometryEquiv x`. -/
theorem IsBooleanMetricSpace.vadd_eq {X : Type*} [MetricSpace X] (hX : IsBooleanMetricSpace X)
    (f : BooleanAut X) (x : X) :
    let _ := hX.autNormedAddCommGroup
    let _ := hX.normedAddTorsor
    f +ᵥ x = f.toIsometryEquiv x := by
  dsimp only
  rfl

/-- On a Boolean metric space `X`, `evalMap a` agrees with `AffineEquiv.vaddConst (ZMod 2) a`
and `IsometryEquiv.vaddConst a`. -/
theorem IsBooleanMetricSpace.eval_vaddConst {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) (a : X) :
    let _ := hX.autNormedAddCommGroup
    let _ := hX.autModule
    let _ := hX.normedAddTorsor
    ⇑(AffineEquiv.vaddConst (ZMod 2) a : BooleanAut X ≃ᵃ[ZMod 2] X) =
        (fun f : BooleanAut X ↦ evalMap a f.toIsometryEquiv) ∧
      ⇑(IsometryEquiv.vaddConst a : BooleanAut X ≃ᵢ X) =
        (fun f : BooleanAut X ↦ evalMap a f.toIsometryEquiv) := by
  dsimp only
  exact ⟨funext fun _ ↦ rfl, funext fun _ ↦ rfl⟩

/-- The evaluation map `evalMap a` as a `ZMod 2`-affine isometric equivalence
`BooleanAut X ≃ᵃⁱ[ZMod 2] X` (over `zmodTwoNormedField`). -/
noncomputable def IsBooleanMetricSpace.evalAffineIsometryEquiv {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) (a : X) :
    let _ := zmodTwoNormedField
    let _ := hX.autNormedAddCommGroup
    let _ := hX.autNormedSpace
    let _ := hX.normedAddTorsor
    BooleanAut X ≃ᵃⁱ[ZMod 2] X :=
  let _ := zmodTwoNormedField
  let _ := hX.autNormedAddCommGroup
  let _ := hX.autNormedSpace
  let _ := hX.normedAddTorsor
  AffineIsometryEquiv.vaddConst (ZMod 2) a

/-- Pointwise evaluation formula for `IsBooleanMetricSpace.evalAffineIsometryEquiv`. -/
theorem IsBooleanMetricSpace.evalAffineIsometryEquiv_apply {X : Type*} [MetricSpace X]
    (hX : IsBooleanMetricSpace X) (a : X) (f : BooleanAut X) :
    let _ := zmodTwoNormedField
    let _ := hX.autNormedAddCommGroup
    let _ := hX.autNormedSpace
    let _ := hX.normedAddTorsor
    hX.evalAffineIsometryEquiv a f = evalMap a f.toIsometryEquiv := by
  dsimp only
  rfl

end BooleanTorsor

end Papers.arxiv_2305_03163
