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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Topology.InductiveDimension.Functions
public import Papers.arxiv_2305_03163.Homogeneity

import Mathlib.GroupTheory.PGroup

/-!
# Isosceles-Free Metric Spaces

This module formalizes the first half of Section 3 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 349–448) in Lean under standard Lean axioms.

## Main declarations

- `IsBooleanGroup`, `isBooleanGroup_def`, `IsBooleanGroup.mul_self_eq_one`,
  `IsBooleanGroup.inv_eq_self`, `IsBooleanGroup.mul_comm`, `IsBooleanGroup.of_mulEquiv`,
  `isBooleanGroup_congr`, `IsBooleanGroup.subgroup`, `IsBooleanGroup.exists_card_eq_two_pow`,
  `IsIsoscelesFree.isBooleanGroup_isometryEquiv`: Boolean groups and Booleanity of the isometry
  group of an isosceles-free metric space.
- `IsIsoscelesFree`, `isIsoscelesFree_def`, `isIsoscelesFree_iff_pairwise_ne`,
  `isIsoscelesFree_iff_no_isosceles_triangle`, `isIsoscelesFree_congr`, `IsIsoscelesFree.subtype`:
  definition and basic characterizations of isosceles-free metric spaces.
- `frontier_ball_subsingleton`, `isClopen_dist_lt`, `IsIsoscelesFree.zeroDimensionalSpace`,
  `IsIsoscelesFree.smallInductiveDimension_le_zero`: Hattori's proof that every isosceles-free
  metric space is zero-dimensional.
- `IsIsoscelesFree.isometry_eq_of_eq_at`, `IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one`,
  `IsIsoscelesFree.isAbsolutelyHomogeneous`, `IsIsoscelesFree.isUltrahomogeneous`,
  `isUniquelyHomogeneousOfDegree_two_iff_isoscelesFree`: rigidity and homogeneity theorems for
  isosceles-free spaces.
- `distMap`, `evalMap`, `isIsoscelesFree_iff_injective_distMap`,
  `IsIsoscelesFree.injective_evalMap`, `isHomogeneousOfDegree_one_iff_surjective_evalMap`,
  `IsHomogeneousOfDegree.surjective_distMap`,
  `isUniquelyHomogeneousOfDegree_one_iff_bijective_evalMap`,
  `homogeneous_isoscelesFree_iff_bijective_distMap_evalMap`,
  `IsIsoscelesFree.exists_card_eq_two_pow`: characterizations via distance and evaluation maps,
  and the power-of-two cardinality theorem for nonempty finite homogeneous isosceles-free spaces.

## Source correspondence

- Isosceles-free definition (`main.tex` lines 351–352): `IsIsoscelesFree`,
  `isIsoscelesFree_iff_pairwise_ne`, `isIsoscelesFree_iff_no_isosceles_triangle`.
- Zero-dimensionality observation (`main.tex` lines 354–358): `frontier_ball_subsingleton`,
  `isClopen_dist_lt`, `IsIsoscelesFree.zeroDimensionalSpace`,
  `IsIsoscelesFree.smallInductiveDimension_le_zero`.
- `\label{unique-isometric-embedding}` (`main.tex` lines 360–367):
  `IsIsoscelesFree.isometry_eq_of_eq_at`.
- `\label{unique-automorphism}` (`main.tex` lines 369–375):
  `IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one`.
- `\label{ultra-free}` and absolute homogeneity remark (`main.tex` lines 377–387):
  `IsIsoscelesFree.isAbsolutelyHomogeneous`, `IsIsoscelesFree.isUltrahomogeneous`.
- `\label{unique-two-homog}` (`main.tex` lines 391–404):
  `isUniquelyHomogeneousOfDegree_two_iff_isoscelesFree`.
- Boolean groups and `\label{iso-free_boolean}` (`main.tex` lines 406–415): `IsBooleanGroup`,
  `IsBooleanGroup.mul_comm`, `IsIsoscelesFree.isBooleanGroup_isometryEquiv`.
- `\label{thm:evaluation}` (`main.tex` lines 418–440): `distMap`, `evalMap`,
  `isIsoscelesFree_iff_injective_distMap`, `IsIsoscelesFree.injective_evalMap`,
  `isHomogeneousOfDegree_one_iff_surjective_evalMap`, `IsHomogeneousOfDegree.surjective_distMap`,
  `isUniquelyHomogeneousOfDegree_one_iff_bijective_evalMap`,
  `homogeneous_isoscelesFree_iff_bijective_distMap_evalMap`.
- `\label{thm:power_two}` (`main.tex` lines 442–448): `IsIsoscelesFree.exists_card_eq_two_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### Boolean groups -/

section BooleanGroup

/-- A group $G$ is Boolean if every element satisfies $g \cdot g = 1$. -/
def IsBooleanGroup (G : Type*) [Group G] : Prop := ∀ g : G, g * g = 1

/-- Definitional characterization of `IsBooleanGroup`. -/
theorem isBooleanGroup_def (G : Type*) [Group G] : IsBooleanGroup G ↔ ∀ g : G, g * g = 1 :=
  Iff.rfl

namespace IsBooleanGroup

variable {G H : Type*} [Group G] [Group H]

/-- Every element of a Boolean group squares to `1`. -/
theorem mul_self_eq_one (hG : IsBooleanGroup G) (g : G) : g * g = 1 := hG g

/-- Every element of a Boolean group equals its own inverse. -/
theorem inv_eq_self (hG : IsBooleanGroup G) (g : G) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (hG g)

/-- Every Boolean group is commutative. -/
theorem mul_comm (hG : IsBooleanGroup G) (g k : G) : g * k = k * g := by
  calc g * k = (g * k)⁻¹ := (hG.inv_eq_self (g * k)).symm
    _ = k⁻¹ * g⁻¹ := mul_inv_rev g k
    _ = k * g := by rw [hG.inv_eq_self, hG.inv_eq_self]

/-- Group isomorphisms preserve the Boolean group property. -/
theorem of_mulEquiv (e : G ≃* H) (hG : IsBooleanGroup G) : IsBooleanGroup H := fun h ↦ by
  rw [← e.apply_symm_apply h, ← map_mul, hG, map_one]

/-- Group isomorphisms preserve `IsBooleanGroup`. -/
theorem isBooleanGroup_congr (e : G ≃* H) : IsBooleanGroup G ↔ IsBooleanGroup H :=
  ⟨of_mulEquiv e, of_mulEquiv e.symm⟩

/-- Every subgroup of a Boolean group is Boolean. -/
theorem subgroup (hG : IsBooleanGroup G) (K : Subgroup G) : IsBooleanGroup K :=
  fun ⟨g, _⟩ ↦ Subtype.ext (hG g)

/-- Every finite Boolean group has cardinality equal to a power of $2$. -/
theorem exists_card_eq_two_pow [Finite G] (hG : IsBooleanGroup G) :
    ∃ m : ℕ, Nat.card G = 2 ^ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 G := fun g ↦ ⟨1, by simpa [pow_two] using hG g⟩
  exact h2.exists_card_eq

end IsBooleanGroup

end BooleanGroup

/-! ### Isosceles-free metric spaces -/

/-- A pseudometric space $X$ is isosceles-free if all distances from any given point are distinct:
$d(x, y) = d(x, z)$ implies $y = z$. -/
class IsIsoscelesFree (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Distances from any point `x` uniquely determine the other endpoint. -/
  eq_of_dist_eq : ∀ {x y z : X}, dist x y = dist x z → y = z

/-- Definitional characterization of `IsIsoscelesFree`. -/
theorem isIsoscelesFree_def (X : Type*) [PseudoMetricSpace X] :
    IsIsoscelesFree X ↔ ∀ {x y z : X}, dist x y = dist x z → y = z :=
  ⟨fun h ↦ h.eq_of_dist_eq, fun h ↦ ⟨h⟩⟩

section IsoscelesFreeBasic

variable {X Y : Type*}

/-- A metric space is isosceles-free iff $d(x, y) \neq d(x, z)$ for all pairwise distinct
$x, y, z \in X$. -/
theorem isIsoscelesFree_iff_pairwise_ne [MetricSpace X] :
    IsIsoscelesFree X ↔ ∀ x y z : X, x ≠ y → x ≠ z → y ≠ z → dist x y ≠ dist x z := by
  refine ⟨fun h x y z _ _ hyz hdist ↦ hyz (h.eq_of_dist_eq hdist), fun h ↦ ⟨fun {x y z} hd ↦ ?_⟩⟩
  by_cases hxy : x = y
  · subst hxy; rw [dist_self, eq_comm, dist_eq_zero] at hd; exact hd
  · by_cases hxz : x = z
    · subst hxz; rw [dist_self, dist_eq_zero] at hd; exact hd.symm
    · by_contra hyz; exact h x y z hxy hxz hyz hd

/-- A metric space is isosceles-free iff it contains no triple of distinct points forming an
isosceles triangle. -/
theorem isIsoscelesFree_iff_no_isosceles_triangle [MetricSpace X] :
    IsIsoscelesFree X ↔
      ¬ ∃ x y z : X, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        (dist x y = dist x z ∨ dist y x = dist y z ∨ dist z x = dist z y) := by
  rw [isIsoscelesFree_iff_pairwise_ne]
  constructor
  · rintro h ⟨x, y, z, hxy, hxz, hyz, hd | hd | hd⟩
    · exact h x y z hxy hxz hyz hd
    · exact h y x z hxy.symm hyz hxz hd
    · exact h z x y hxz.symm hyz.symm hxy hd
  · intro h x y z hxy hxz hyz hd
    exact h ⟨x, y, z, hxy, hxz, hyz, Or.inl hd⟩

/-- Isometric equivalence preserves the isosceles-free property. -/
theorem isIsoscelesFree_congr [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsIsoscelesFree X ↔ IsIsoscelesFree Y := by
  refine ⟨fun h ↦ ⟨fun {y₁ y₂ y₃} hd ↦ ?_⟩, fun h ↦ ⟨fun {x₁ x₂ x₃} hd ↦ ?_⟩⟩
  · have h' : dist (e.symm y₁) (e.symm y₂) = dist (e.symm y₁) (e.symm y₃) := by
      simpa only [e.symm.dist_eq] using hd
    exact e.symm.injective (h.eq_of_dist_eq h')
  · have h' : dist (e x₁) (e x₂) = dist (e x₁) (e x₃) := by
      simpa only [e.dist_eq] using hd
    exact e.injective (h.eq_of_dist_eq h')

/-- Every subspace of an isosceles-free pseudometric space is isosceles-free. -/
instance IsIsoscelesFree.subtype [PseudoMetricSpace X] [IsIsoscelesFree X] (s : Set X) :
    IsIsoscelesFree s where
  eq_of_dist_eq hd := Subtype.ext (IsIsoscelesFree.eq_of_dist_eq hd)

end IsoscelesFreeBasic

/-! ### Hattori zero-dimensionality -/

section ZeroDimensional

variable {X : Type*} [MetricSpace X] [IsIsoscelesFree X]

/-- In an isosceles-free metric space, the frontier of every open ball has at most one point. -/
theorem frontier_ball_subsingleton (x : X) (r : ℝ) : (frontier (Metric.ball x r)).Subsingleton := by
  intro y hy z hz
  have hy_sph : dist y x = r := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hy)
  have hz_sph : dist z x = r := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hz)
  exact IsIsoscelesFree.eq_of_dist_eq (by rw [dist_comm x y, dist_comm x z, hy_sph, hz_sph])

/-- In an isosceles-free metric space, `{z | dist z x < dist z y}` is clopen whenever `x ≠ y`. -/
theorem isClopen_dist_lt {x y : X} (hxy : x ≠ y) :
    IsClopen {z : X | dist z x < dist z y} := by
  have hclosed_eq : {z : X | dist z x < dist z y} = {z : X | dist z x ≤ dist z y} := by
    ext z
    change dist z x < dist z y ↔ dist z x ≤ dist z y
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦
      hxy (IsIsoscelesFree.eq_of_dist_eq heq)⟩
  refine ⟨?_, ?_⟩
  · rw [hclosed_eq]
    exact isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  · exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- Every isosceles-free metric space is zero-dimensional (Hattori's theorem). -/
theorem IsIsoscelesFree.zeroDimensionalSpace : ZeroDimensionalSpace X := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  refine (Metric.nhds_basis_ball (x := x)).to_hasBasis' ?_ ?_
  · intro r hr
    by_cases hne : (frontier (Metric.ball x r)).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hxy : x ≠ y := by
        rintro rfl
        exact hy.2 (interior_maximal subset_rfl Metric.isOpen_ball (Metric.mem_ball_self hr))
      let V : Set X := Metric.ball x r ∩ {z : X | dist z x < dist z y}
      have hxV : x ∈ V := ⟨Metric.mem_ball_self hr, by simp [hxy]⟩
      have hV_open : IsOpen V := Metric.isOpen_ball.inter (isClopen_dist_lt hxy).isOpen
      have hV_eq_closure : V = closure (Metric.ball x r) ∩ {z : X | dist z x < dist z y} := by
        refine Set.Subset.antisymm (Set.inter_subset_inter_left _ subset_closure) ?_
        rintro z ⟨hz_cl, hz_lt⟩
        refine ⟨?_, hz_lt⟩
        by_contra hz_ball
        have hz_fr : z ∈ frontier (Metric.ball x r) := by
          rw [Metric.isOpen_ball.frontier_eq]; exact ⟨hz_cl, hz_ball⟩
        have hzy : z = y := frontier_ball_subsingleton x r hz_fr hy
        change dist z x < dist z y at hz_lt
        rw [hzy, dist_self] at hz_lt
        exact absurd hz_lt (not_lt_of_ge dist_nonneg)
      have hV_closed : IsClosed V := by
        rw [hV_eq_closure]
        exact isClosed_closure.inter (isClopen_dist_lt hxy).isClosed
      exact ⟨V, ⟨⟨hV_closed, hV_open⟩, hxV⟩, Set.inter_subset_left⟩
    · rw [Set.not_nonempty_iff_eq_empty, Metric.isOpen_ball.frontier_eq, Set.sdiff_eq_empty] at hne
      exact ⟨Metric.ball x r, ⟨⟨closure_subset_iff_isClosed.mp hne, Metric.isOpen_ball⟩,
        Metric.mem_ball_self hr⟩, subset_rfl⟩
  · intro s ⟨hs, hxs⟩
    exact hs.isOpen.mem_nhds hxs

/-- Every isosceles-free metric space has small inductive dimension at most `0`. -/
theorem IsIsoscelesFree.smallInductiveDimension_le_zero : smallInductiveDimension X ≤ 0 :=
  smallInductiveDimension_le_iff.mpr
    (zeroDimensionalSpace_def'.mp (IsIsoscelesFree.zeroDimensionalSpace (X := X)))

end ZeroDimensional

/-! ### Rigidity and homogeneity theorems -/

section RigidityHomogeneity

/-- An isometry into an isosceles-free metric space is uniquely determined by its value at one
point. -/
theorem IsIsoscelesFree.isometry_eq_of_eq_at {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y]
    [IsIsoscelesFree Y] {f g : X → Y} (hf : Isometry f) (hg : Isometry g) {x : X}
    (h : f x = g x) : f = g := by
  funext x'
  apply IsIsoscelesFree.eq_of_dist_eq (x := f x)
  calc dist (f x) (f x') = dist x x' := hf.dist_eq x x'
    _ = dist (g x) (g x') := (hg.dist_eq x x').symm
    _ = dist (f x) (g x') := by rw [h]

variable {X : Type*} [MetricSpace X]

/-- Every $1$-homogeneous isosceles-free metric space is uniquely $1$-homogeneous. -/
theorem IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one [IsIsoscelesFree X]
    (h1 : IsHomogeneousOfDegree X 1) : IsUniquelyHomogeneousOfDegree X 1 := by
  rw [isUniquelyHomogeneousOfDegree_one_iff]
  intro x y
  obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x y
  refine ⟨F, hF, fun G hG ↦ IsometryEquiv.ext ?_⟩
  exact congrFun (IsIsoscelesFree.isometry_eq_of_eq_at G.isometry F.isometry
    (hG.trans hF.symm))

/-- Every $1$-homogeneous isosceles-free metric space is absolutely homogeneous. -/
theorem IsIsoscelesFree.isAbsolutelyHomogeneous [IsIsoscelesFree X]
    (h1 : IsHomogeneousOfDegree X 1) : IsAbsolutelyHomogeneous X := by
  rw [isAbsolutelyHomogeneous_def]
  intro A B f
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨IsometryEquiv.refl X, fun ⟨_, ha⟩ ↦ ha.elim⟩
  · obtain ⟨F, hF⟩ := isHomogeneousOfDegree_one_iff.mp h1 x (f ⟨x, hx⟩).1
    have h_eq := IsIsoscelesFree.isometry_eq_of_eq_at
      (F.isometry.comp isometry_subtype_coe) (isometry_subtype_coe.comp f.isometry)
      (x := ⟨x, hx⟩) hF
    exact ⟨F, fun a ↦ congrFun h_eq a⟩

/-- Every $1$-homogeneous isosceles-free metric space is ultrahomogeneous. -/
theorem IsIsoscelesFree.isUltrahomogeneous [IsIsoscelesFree X]
    (h1 : IsHomogeneousOfDegree X 1) : IsUltrahomogeneous X :=
  (IsIsoscelesFree.isAbsolutelyHomogeneous h1).isUltrahomogeneous

/-- A metric space is uniquely $2$-homogeneous iff it is $1$-homogeneous and isosceles-free. -/
theorem isUniquelyHomogeneousOfDegree_two_iff_isoscelesFree :
    IsUniquelyHomogeneousOfDegree X 2 ↔ IsHomogeneousOfDegree X 1 ∧ IsIsoscelesFree X := by
  constructor
  · intro h2
    refine ⟨h2.isHomogeneousOfDegree.mono (by omega : 1 ≤ 2), ⟨fun {x y z} hd ↦ ?_⟩⟩
    classical
    by_cases hyx : y = x
    · subst hyx; rw [dist_self, eq_comm, dist_eq_zero] at hd; exact hd
    have hzx : z ≠ x := by rintro rfl; rw [dist_self, dist_eq_zero] at hd; exact hyx hd.symm
    let f : ({x, y} : Set X) ≃ᵢ ({x, z} : Set X) :=
      { toFun := fun a ↦ if (a : X) = x then ⟨x, Set.mem_insert x {z}⟩
          else ⟨z, Set.mem_insert_of_mem x (Set.mem_singleton z)⟩
        invFun := fun b ↦ if (b : X) = x then ⟨x, Set.mem_insert x {y}⟩
          else ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
        left_inv := fun a ↦ Subtype.ext <| by
          rcases a.2 with hax | hay; · simp [hax]
          rw [Set.mem_singleton_iff] at hay; simp [hay, hyx, hzx]
        right_inv := fun b ↦ Subtype.ext <| by
          rcases b.2 with hbx | hbz; · simp [hbx]
          rw [Set.mem_singleton_iff] at hbz; simp [hbz, hyx, hzx]
        isometry_toFun := Isometry.of_dist_eq fun a₁ a₂ ↦ by
          change dist ((if (a₁ : X) = x then _ else _ : ({x, z} : Set X)) : X)
            ((if (a₂ : X) = x then _ else _ : ({x, z} : Set X)) : X) = dist (a₁ : X) (a₂ : X)
          rcases a₁.2 with ha₁ | ha₁ <;> rcases a₂.2 with ha₂ | ha₂
          · simp [ha₁, ha₂]
          · rw [Set.mem_singleton_iff] at ha₂; simp [ha₁, ha₂, hyx, hd]
          · rw [Set.mem_singleton_iff] at ha₁
            simp [ha₁, ha₂, hyx, dist_comm z x, dist_comm y x, hd]
          · rw [Set.mem_singleton_iff] at ha₁ ha₂; simp [ha₁, ha₂, hyx] }
    obtain ⟨F, hF, _⟩ := h2 _ _ f ⟨x, Set.mem_insert x {y}⟩ ((Set.finite_singleton y).insert x)
      ((Set.ncard_insert_le x {y}).trans (by simp))
    have hFx : F x = x := by simpa [f] using hF ⟨x, Set.mem_insert x {y}⟩
    have hFy : F y = z := by
      simpa [f, hyx] using hF ⟨y, Set.mem_insert_of_mem x (Set.mem_singleton y)⟩
    obtain ⟨_, _, hu⟩ := isUniquelyHomogeneousOfDegree_one_iff.mp
      (((isUniquelyHomogeneousOfDegree_iff (by omega : 0 < 2)).mp h2).2) x x
    exact (DFunLike.congr_fun ((hu F hFx).trans (hu (.refl X) rfl).symm) y).symm.trans hFy
  · rintro ⟨h1, _⟩
    rw [isUniquelyHomogeneousOfDegree_iff (by omega : 0 < 2)]
    exact ⟨(IsIsoscelesFree.isUltrahomogeneous h1).isHomogeneousOfDegree 2,
      IsIsoscelesFree.isUniquelyHomogeneousOfDegree_one h1⟩

/-- The isometry group of an isosceles-free metric space is Boolean. -/
theorem IsIsoscelesFree.isBooleanGroup_isometryEquiv [IsIsoscelesFree X] :
    IsBooleanGroup (X ≃ᵢ X) := fun f ↦ IsometryEquiv.ext fun x ↦ by
  rw [IsometryEquiv.mul_apply, IsometryEquiv.coe_one, id_eq]
  apply IsIsoscelesFree.eq_of_dist_eq (x := f x)
  rw [f.dist_eq x (f x), dist_comm]

end RigidityHomogeneity

/-! ### Distance and evaluation maps -/

section EvaluationMaps

/-- The distance map $D_a : X \to \mathrm{Dist}(X)$ given by $x \mapsto d(x, a)$. -/
def distMap {X : Type*} [PseudoMetricSpace X] (a : X) : X → distSet X :=
  fun x ↦ ⟨dist x a, dist_mem_distSet x a⟩

/-- The evaluation map $E_a : \mathrm{Aut}(X) \to X$ given by $f \mapsto f(a)$. -/
def evalMap {X : Type*} [PseudoMetricSpace X] (a : X) : (X ≃ᵢ X) → X :=
  fun f ↦ f a

/-- Definitional expansion of `distMap`. -/
theorem distMap_def {X : Type*} [PseudoMetricSpace X] (a : X) :
    distMap a = fun x ↦ ⟨dist x a, dist_mem_distSet x a⟩ := rfl

/-- Definitional expansion of `evalMap`. -/
theorem evalMap_def {X : Type*} [PseudoMetricSpace X] (a : X) :
    evalMap a = fun f : X ≃ᵢ X ↦ f a := rfl

@[simp, grind =]
theorem distMap_coe {X : Type*} [PseudoMetricSpace X] (a x : X) :
    (distMap a x : ℝ) = dist x a := rfl

@[simp, grind =]
theorem evalMap_apply {X : Type*} [PseudoMetricSpace X] (a : X) (f : X ≃ᵢ X) :
    evalMap a f = f a := rfl

/-- A pseudometric space is isosceles-free iff every distance map `distMap a` is
injective. -/
theorem isIsoscelesFree_iff_injective_distMap {X : Type*} [PseudoMetricSpace X] :
    IsIsoscelesFree X ↔ ∀ a : X, Function.Injective (distMap a) := by
  refine ⟨fun h a x y hxy ↦ ?_, fun h ↦ ⟨fun {x y z} hd ↦ ?_⟩⟩
  · have hd : dist a x = dist a y := by
      rw [dist_comm a x, dist_comm a y]
      exact congrArg Subtype.val hxy
    exact h.eq_of_dist_eq hd
  · exact h x (Subtype.ext (by simpa only [distMap_coe, dist_comm x] using hd))

/-- In an isosceles-free metric space, every evaluation map `evalMap a` is injective. -/
theorem IsIsoscelesFree.injective_evalMap {X : Type*} [MetricSpace X] [IsIsoscelesFree X]
    (a : X) : Function.Injective (evalMap a) := fun f g hfg ↦
  IsometryEquiv.ext (congrFun
    (IsIsoscelesFree.isometry_eq_of_eq_at f.isometry g.isometry hfg))

/-- A pseudometric space is $1$-homogeneous iff every evaluation map `evalMap a` is
surjective. -/
theorem isHomogeneousOfDegree_one_iff_surjective_evalMap {X : Type*} [PseudoMetricSpace X] :
    IsHomogeneousOfDegree X 1 ↔ ∀ a : X, Function.Surjective (evalMap a) := by
  rw [isHomogeneousOfDegree_one_iff]; rfl

/-- In a $1$-homogeneous pseudometric space, every distance map `distMap a` is surjective.
-/
theorem IsHomogeneousOfDegree.surjective_distMap {X : Type*} [PseudoMetricSpace X]
    (h1 : IsHomogeneousOfDegree X 1) (a : X) : Function.Surjective (distMap a) := fun ⟨r, hr⟩ ↦ by
  obtain ⟨x, y, rfl⟩ := mem_distSet.mp hr
  obtain ⟨F, hFy⟩ := isHomogeneousOfDegree_one_iff.mp h1 y a
  refine ⟨F x, Subtype.ext ?_⟩
  rw [distMap_coe, ← hFy, F.dist_eq]

/-- A pseudometric space is uniquely $1$-homogeneous iff every evaluation map `evalMap a`
is bijective. -/
theorem isUniquelyHomogeneousOfDegree_one_iff_bijective_evalMap {X : Type*} [PseudoMetricSpace X] :
    IsUniquelyHomogeneousOfDegree X 1 ↔ ∀ a : X, Function.Bijective (evalMap a) := by
  rw [isUniquelyHomogeneousOfDegree_one_iff]
  constructor
  · intro h a
    refine ⟨fun f g hfg ↦ ?_, fun y ↦ (h a y).exists⟩
    obtain ⟨_, _, hu⟩ := h a (f a)
    exact (hu f rfl).trans (hu g hfg.symm).symm
  · intro h x y
    obtain ⟨f, hf⟩ := (h x).2 y
    exact ⟨f, hf, fun g hg ↦ (h x).1 (hg.trans hf.symm)⟩

/-- A metric space is $1$-homogeneous and isosceles-free iff every `distMap a` and
`evalMap a` is bijective. -/
theorem homogeneous_isoscelesFree_iff_bijective_distMap_evalMap {X : Type*} [MetricSpace X] :
    (IsHomogeneousOfDegree X 1 ∧ IsIsoscelesFree X) ↔
      ∀ a : X, Function.Bijective (distMap a) ∧ Function.Bijective (evalMap a) := by
  refine ⟨fun ⟨h1, _⟩ a ↦ ?_, fun h ↦ ?_⟩
  · exact ⟨⟨isIsoscelesFree_iff_injective_distMap.mp ‹_› a, h1.surjective_distMap a⟩,
      ⟨IsIsoscelesFree.injective_evalMap a,
        isHomogeneousOfDegree_one_iff_surjective_evalMap.mp h1 a⟩⟩
  · exact ⟨isHomogeneousOfDegree_one_iff_surjective_evalMap.mpr fun a ↦ (h a).2.2,
      isIsoscelesFree_iff_injective_distMap.mpr fun a ↦ (h a).1.1⟩

/-- Every nonempty finite homogeneous isosceles-free metric space has cardinality equal to a power
of $2$. -/
theorem IsIsoscelesFree.exists_card_eq_two_pow {X : Type*} [MetricSpace X] [Nonempty X]
    [Finite X] [IsIsoscelesFree X] (h1 : IsHomogeneousOfDegree X 1) :
    ∃ m : ℕ, Nat.card X = 2 ^ m := by
  obtain ⟨a⟩ := ‹Nonempty X›
  have hbij : Function.Bijective (evalMap a) :=
    (homogeneous_isoscelesFree_iff_bijective_distMap_evalMap.mp ⟨h1, ‹IsIsoscelesFree X›⟩ a).2
  have hfin : Finite (X ≃ᵢ X) := Finite.of_injective _ hbij.injective
  obtain ⟨m, hm⟩ := (IsIsoscelesFree.isBooleanGroup_isometryEquiv (X := X)).exists_card_eq_two_pow
  exact ⟨m, (Nat.card_congr (Equiv.ofBijective (evalMap a) hbij)).symm.trans hm⟩

end EvaluationMaps

end Papers.arxiv_2305_03163
