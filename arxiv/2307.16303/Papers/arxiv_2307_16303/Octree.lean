module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V A Kandappan, Vaishnavi Gujjula, Sivaram
   Ambikasaran, "HODLR3D: Hierarchical matrices for $N$-body problems in three dimensions",
   arXiv:2307.16303 (v1), https://arxiv.org/abs/2307.16303. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balanced 3D Octree Geometry and Strong Admissibility

Formalizes axis-aligned 3D cubes `Cube3D`, balanced octree coordinates `OctreeCoord`, hierarchical
parent/child/sibling/ancestor maps, level-$l$ covering and nesting of subcubes, diameter and center
distance bounds, set distance `setDist`, strong admissibility `IsStronglyAdmissible`
(`\eqref{eq:adm}`), and its equivalence with coordinate well-separation at $\eta = \sqrt{3}$.

## Main declarations

- `Cube3D`, `Cube3D.toSet`, `Cube3D.subcube`, `Cube3D.center`, `Cube3D.diam`,
  `Cube3D.dist_center_le`, `Cube3D.iUnion_subcube_eq`: axis-aligned 3D cubes, balanced octree
  subcubes, diameter `side * √3`, center-radius bound `side * √3 / 2`, and covering.
- `OctreeCoord`, `card_octreeCoord`, `parentCoord`, `childCoord`, `childCoords`, `siblings`,
  `ancCoord`, `octreeCoord_zero_eq`: $2^l \times 2^l \times 2^l$ octree coordinates and hierarchy.
- `setDist`, `IsStronglyAdmissible`, `isWellSeparated`,
  `Cube3D.disjoint_subcube_iff_isWellSeparated`,
  `Cube3D.subcube_side_le_dist_of_isWellSeparated`,
  `Cube3D.isStronglyAdmissible_sqrt3_subcube_iff`: strong admissibility (`\eqref{eq:adm}`) and
  equivalence with well-separation at $\eta = \sqrt{3}$.

## Source correspondence

- `mainArticle.tex`: `\label{sec:OctTree}`, `\label{sec:hmat}`,
  `\eqref{eq:adm}`, `\eqref{eq:diam}`, `\eqref{eq:dist}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16303

/-! ### Balanced 3D Octree Geometry and Strong Admissibility -/

section OctreeGeometry

/-- An axis-aligned closed cube in $\mathbb{R}^3$ with corner `origin` and positive side length
`side`. -/
@[ext]
structure Cube3D where
  /-- The coordinatewise minimum corner of the cube. -/
  origin : EuclideanSpace ℝ (Fin 3)
  /-- The side length of the cube. -/
  side : ℝ
  /-- Positivity of the side length. -/
  side_pos : 0 < side

/-- The closed subset of $\mathbb{R}^3$ represented by a `Cube3D`. -/
def Cube3D.toSet (B : Cube3D) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side}

/-- Definitional expansion of `Cube3D.toSet`. -/
theorem Cube3D.toSet_def (B : Cube3D) :
    B.toSet = {x | ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side} := rfl

/-- Membership characterization for `Cube3D.toSet`. -/
@[simp, grind =]
theorem Cube3D.mem_toSet_iff (B : Cube3D) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ B.toSet ↔ ∀ d, B.origin d ≤ x d ∧ x d ≤ B.origin d + B.side := Iff.rfl

/-- Every `Cube3D` has nonempty support (its `origin` lies in `B.toSet`). -/
theorem Cube3D.origin_mem_toSet (B : Cube3D) : B.origin ∈ B.toSet := by
  intro d
  exact ⟨le_rfl, le_add_of_nonneg_right B.side_pos.le⟩

/-- Every `Cube3D.toSet` is nonempty. -/
theorem Cube3D.toSet_nonempty (B : Cube3D) : B.toSet.Nonempty :=
  ⟨B.origin, B.origin_mem_toSet⟩

/-- The center point of a cube `C : Cube3D`. -/
noncomputable def Cube3D.center (C : Cube3D) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun d ↦ C.origin d + C.side / 2)

/-- Coordinate value of `Cube3D.center`. -/
@[simp, grind =]
theorem Cube3D.center_apply (C : Cube3D) (d : Fin 3) :
    C.center d = C.origin d + C.side / 2 := rfl

/-- Multi-index identifying one of the $8^l$ subcubes at level $l$ of a balanced 3D octree. -/
abbrev OctreeCoord (l : ℕ) : Type := Fin 3 → Fin (2 ^ l)

/-- Any two level-`0` octree coordinates are equal. -/
theorem octreeCoord_zero_eq (a b : OctreeCoord 0) : a = b := by
  ext d
  have ha : (a d).val < 1 := (a d).isLt
  have hb : (b d).val < 1 := (b d).isLt
  omega

/-- Unique inhabitant instance for level-`0` octree coordinates. -/
instance instSubsingletonOctreeCoordZero : Subsingleton (OctreeCoord 0) :=
  ⟨octreeCoord_zero_eq⟩

/-- There are $8^l$ octree coordinates at level $l$. -/
theorem card_octreeCoord (l : ℕ) : Fintype.card (OctreeCoord l) = 8 ^ l := by
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← pow_mul]
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  rw [h8, ← pow_mul, mul_comm]

/-- Subcube of `B` at level `l` indexed by `i : OctreeCoord l`. -/
noncomputable def Cube3D.subcube (B : Cube3D) (l : ℕ) (i : OctreeCoord l) : Cube3D where
  origin := WithLp.toLp 2 (fun d ↦ B.origin d + (i d : ℝ) * (B.side / 2 ^ l))
  side := B.side / 2 ^ l
  side_pos := div_pos B.side_pos (pow_pos zero_lt_two l)

/-- Coordinate value of the origin of `B.subcube l i`. -/
@[simp, grind =]
theorem Cube3D.subcube_origin_apply (B : Cube3D) (l : ℕ) (i : OctreeCoord l) (d : Fin 3) :
    (B.subcube l i).origin d = B.origin d + (i d : ℝ) * (B.side / 2 ^ l) := rfl

/-- Side length of `B.subcube l i`. -/
@[simp, grind =]
theorem Cube3D.subcube_side (B : Cube3D) (l : ℕ) (i : OctreeCoord l) :
    (B.subcube l i).side = B.side / 2 ^ l := rfl

/-- Level `0` subcube coincides with the root cube `B`. -/
@[simp]
theorem Cube3D.subcube_zero (B : Cube3D) (i : OctreeCoord 0) : B.subcube 0 i = B := by
  ext d
  · simp
  · simp

/-- Parent coordinate at level `l` of a level `l + 1` coordinate. -/
def parentCoord {l : ℕ} (i : OctreeCoord (l + 1)) : OctreeCoord l :=
  fun d ↦ ⟨(i d).val / 2, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (i d).isLt (pow_succ' 2 l))⟩

/-- Evaluation of `parentCoord`. -/
@[simp, grind =]
theorem parentCoord_apply {l : ℕ} (i : OctreeCoord (l + 1)) (d : Fin 3) :
    (parentCoord i d).val = (i d).val / 2 := rfl

/-- Child coordinate of `i : OctreeCoord l` specified by binary offsets `b : Fin 3 → Fin 2`. -/
def childCoord {l : ℕ} (i : OctreeCoord l) (b : Fin 3 → Fin 2) : OctreeCoord (l + 1) :=
  fun d ↦ ⟨2 * (i d).val + (b d).val, by
    have hi := (i d).isLt
    have hb := (b d).isLt
    rw [pow_succ']
    omega⟩

/-- Evaluation of `childCoord`. -/
@[simp, grind =]
theorem childCoord_apply {l : ℕ} (i : OctreeCoord l) (b : Fin 3 → Fin 2) (d : Fin 3) :
    (childCoord i b d).val = 2 * (i d).val + (b d).val := rfl

/-- `parentCoord` is a left inverse to `childCoord i`. -/
@[simp]
theorem parentCoord_childCoord {l : ℕ} (i : OctreeCoord l) (b : Fin 3 → Fin 2) :
    parentCoord (childCoord i b) = i := by
  ext d
  have hb : (b d).val < 2 := (b d).isLt
  simp only [parentCoord_apply, childCoord_apply]
  omega

/-- `childCoord i` is injective on binary octant offsets. -/
theorem childCoord_injective {l : ℕ} (i : OctreeCoord l) :
    Function.Injective (childCoord i) := by
  intro b₁ b₂ h
  ext d
  have hd := congrArg (fun f ↦ (f d).val) h
  simp only [childCoord_apply] at hd
  omega

/-- The `Finset` of all $8$ children at level `l + 1` of `i : OctreeCoord l`. -/
def childCoords {l : ℕ} (i : OctreeCoord l) : Finset (OctreeCoord (l + 1)) :=
  Finset.univ.filter (fun j ↦ parentCoord j = i)

/-- Membership in `childCoords i` characterizes children of `i`. -/
@[simp, grind =]
theorem mem_childCoords {l : ℕ} {i : OctreeCoord l} {j : OctreeCoord (l + 1)} :
    j ∈ childCoords i ↔ parentCoord j = i := by
  simp [childCoords]

/-- `childCoords i` equals the image of `Fin 3 → Fin 2` under `childCoord i`. -/
theorem childCoords_eq_image {l : ℕ} (i : OctreeCoord l) :
    childCoords i = Finset.univ.image (childCoord i) := by
  ext j
  simp only [mem_childCoords, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hj
    refine ⟨fun d ↦ ⟨(j d).val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    ext d
    have hdj := congrArg (fun f ↦ (f d).val) hj
    simp only [parentCoord_apply] at hdj
    simp only [childCoord_apply, ← hdj]
    exact Nat.div_add_mod (j d).val 2
  · rintro ⟨b, rfl⟩
    exact parentCoord_childCoord i b

/-- Every node `i : OctreeCoord l` has exactly $8$ children. -/
@[simp]
theorem card_childCoords {l : ℕ} (i : OctreeCoord l) : (childCoords i).card = 8 := by
  rw [childCoords_eq_image, Finset.card_image_of_injective _ (childCoord_injective i)]
  simp

/-- The `Finset` of the $7$ siblings of `i : OctreeCoord (l + 1)`. -/
def siblings {l : ℕ} (i : OctreeCoord (l + 1)) : Finset (OctreeCoord (l + 1)) :=
  (childCoords (parentCoord i)).erase i

/-- Membership characterization of `siblings i`. -/
@[simp, grind =]
theorem mem_siblings {l : ℕ} {i j : OctreeCoord (l + 1)} :
    j ∈ siblings i ↔ parentCoord j = parentCoord i ∧ j ≠ i := by
  simp [siblings, and_comm]

/-- Every node at level `l + 1` has exactly $7$ siblings. -/
@[simp]
theorem card_siblings {l : ℕ} (i : OctreeCoord (l + 1)) : (siblings i).card = 7 := by
  have hi : i ∈ childCoords (parentCoord i) := by simp
  rw [siblings, Finset.card_erase_of_mem hi, card_childCoords]

/-- Ancestor of `i : OctreeCoord l` at level `k ≤ l`. -/
def ancCoord {l : ℕ} (k : ℕ) (hk : k ≤ l) (i : OctreeCoord l) : OctreeCoord k :=
  fun d ↦ ⟨(i d).val / 2 ^ (l - k), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (i d).isLt (by
    rw [← pow_add, Nat.sub_add_cancel hk]))⟩

/-- Evaluation of `ancCoord`. -/
@[simp, grind =]
theorem ancCoord_apply {l : ℕ} (k : ℕ) (hk : k ≤ l) (i : OctreeCoord l) (d : Fin 3) :
    (ancCoord k hk i d).val = (i d).val / 2 ^ (l - k) := rfl

/-- `ancCoord` at the same level is the identity. -/
@[simp]
theorem ancCoord_self {l : ℕ} (hk : l ≤ l) (i : OctreeCoord l) :
    ancCoord l hk i = i := by
  ext d
  simp

/-- `ancCoord` at level `0` is unique (`0`). -/
theorem ancCoord_zero_eq {l : ℕ} (i j : OctreeCoord l) :
    ancCoord 0 (Nat.zero_le l) i = ancCoord 0 (Nat.zero_le l) j := by
  ext d
  simp

/-- `parentCoord` of an ancestor at level `k + 1` equals the ancestor at level `k`. -/
@[simp]
theorem parentCoord_ancCoord {l k : ℕ} (hk : k + 1 ≤ l) (i : OctreeCoord l) :
    parentCoord (ancCoord (k + 1) hk i) = ancCoord k (Nat.le_of_succ_le hk) i := by
  ext d
  simp only [parentCoord_apply, ancCoord_apply, Nat.div_div_eq_div_mul]
  have hexp : l - (k + 1) + 1 = l - k := by omega
  rw [← pow_succ, hexp]

/-- Nesting of `subcube` into its `parentCoord` cube. -/
theorem Cube3D.subcube_succ_subset_parent (B : Cube3D) {l : ℕ} (i : OctreeCoord (l + 1)) :
    (B.subcube (l + 1) i).toSet ⊆ (B.subcube l (parentCoord i)).toSet := by
  intro x hx d
  have hxd := hx d
  simp only [subcube_origin_apply, subcube_side, parentCoord_apply] at hxd ⊢
  have hs : (0 : ℝ) < B.side / 2 ^ (l + 1) := div_pos B.side_pos (pow_pos zero_lt_two (l + 1))
  have hpow : B.side / 2 ^ l = 2 * (B.side / 2 ^ (l + 1)) := by
    rw [pow_succ']
    ring
  have hdiv : 2 * ((i d).val / 2) ≤ (i d).val := Nat.mul_div_le (i d).val 2
  have hdiv2 : (i d).val + 1 ≤ 2 * ((i d).val / 2 + 1) := by omega
  have hdiv_r : (2 : ℝ) * (((i d).val / 2 : ℕ) : ℝ) ≤ ((i d).val : ℝ) := by
    exact_mod_cast hdiv
  have hdiv2_r : ((i d).val : ℝ) + 1 ≤ 2 * ((((i d).val / 2 : ℕ) : ℝ) + 1) := by
    exact_mod_cast hdiv2
  constructor
  · calc
      B.origin d + ((i d).val / 2 : ℕ) * (B.side / 2 ^ l)
        = B.origin d + (2 * ((i d).val / 2 : ℕ)) * (B.side / 2 ^ (l + 1)) := by
            rw [hpow]; ring
      _ ≤ B.origin d + (i d : ℝ) * (B.side / 2 ^ (l + 1)) := by nlinarith
      _ ≤ x d := hxd.1
  · calc
      x d ≤ B.origin d + (i d : ℝ) * (B.side / 2 ^ (l + 1)) + B.side / 2 ^ (l + 1) := hxd.2
      _ = B.origin d + ((i d : ℝ) + 1) * (B.side / 2 ^ (l + 1)) := by ring
      _ ≤ B.origin d + (2 * ((((i d).val / 2 : ℕ) : ℝ) + 1)) * (B.side / 2 ^ (l + 1)) := by
            nlinarith
      _ = B.origin d + ((i d).val / 2 : ℕ) * (B.side / 2 ^ l) + B.side / 2 ^ l := by
            rw [hpow]; ring

/-- Nesting of `subcube` into any ancestor subcube `ancCoord k hk i`. -/
theorem Cube3D.subcube_subset_ancCoord (B : Cube3D) {l : ℕ} (k : ℕ) (hk : k ≤ l)
    (i : OctreeCoord l) :
    (B.subcube l i).toSet ⊆ (B.subcube k (ancCoord k hk i)).toSet := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp
    · have hk' : k ≤ l := Nat.lt_succ_iff.mp hlt
      have hsub := B.subcube_succ_subset_parent i
      have hanc := ih hk' (parentCoord i)
      have heq : ancCoord k hk' (parentCoord i) = ancCoord k hk i := by
        ext d
        simp only [ancCoord_apply, parentCoord_apply, Nat.div_div_eq_div_mul]
        have hexp : l - k + 1 = l + 1 - k := by omega
        rw [← pow_succ', hexp]
      rw [heq] at hanc
      exact hsub.trans hanc

/-- Every subcube lies inside the root cube `B`. -/
theorem Cube3D.subcube_subset_cube (B : Cube3D) (l : ℕ) (i : OctreeCoord l) :
    (B.subcube l i).toSet ⊆ B.toSet := by
  have h := B.subcube_subset_ancCoord 0 (Nat.zero_le l) i
  rwa [B.subcube_zero] at h

/-- Covering of `B.toSet` by the $8^l$ subcubes at level `l`. -/
theorem Cube3D.iUnion_subcube_eq (B : Cube3D) (l : ℕ) :
    (⋃ i : OctreeCoord l, (B.subcube l i).toSet) = B.toSet := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (B.subcube_subset_cube l)
  · intro x hx
    have hs : 0 < B.side / 2 ^ l := div_pos B.side_pos (pow_pos zero_lt_two l)
    let f : Fin 3 → ℕ := fun d ↦
      min (Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l))) (2 ^ l - 1)
    have hf_lt : ∀ d, f d < 2 ^ l := by
      intro d
      have hp : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
      exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hp zero_lt_one)
    let i : OctreeCoord l := fun d ↦ ⟨f d, hf_lt d⟩
    refine Set.mem_iUnion.mpr ⟨i, fun d ↦ ?_⟩
    have hxd := hx d
    have hdiv_nonneg : 0 ≤ (x d - B.origin d) / (B.side / 2 ^ l) :=
      div_nonneg (sub_nonneg.mpr hxd.1) hs.le
    have hdiv_le : (x d - B.origin d) / (B.side / 2 ^ l) ≤ (2 ^ l : ℕ) := by
      rw [div_le_iff₀ hs]
      have hmul : ((2 ^ l : ℕ) : ℝ) * (B.side / 2 ^ l) = B.side := by
        push_cast
        field_simp
      linarith [hxd.2]
    have hfloor_le : (Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) : ℝ) ≤
        (x d - B.origin d) / (B.side / 2 ^ l) :=
      Nat.floor_le hdiv_nonneg
    have hlower_nat : f d ≤ Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) :=
      Nat.min_le_left _ _
    have hlower_real : (f d : ℝ) ≤ (x d - B.origin d) / (B.side / 2 ^ l) :=
      le_trans (by exact_mod_cast hlower_nat) hfloor_le
    have hupper_real : (x d - B.origin d) / (B.side / 2 ^ l) ≤ (f d : ℝ) + 1 := by
      by_cases hlt : Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) ≤ 2 ^ l - 1
      · have hmin : f d = Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) :=
          Nat.min_eq_left hlt
        rw [hmin]
        exact (Nat.lt_floor_add_one _).le
      · have hge : 2 ^ l ≤ Nat.floor ((x d - B.origin d) / (B.side / 2 ^ l)) := by omega
        have hmin : f d = 2 ^ l - 1 := Nat.min_eq_right (by omega)
        rw [hmin]
        have hpow_ge : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by decide)
        have hcast : ((2 ^ l - 1 : ℕ) : ℝ) + 1 = ((2 ^ l : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hpow_ge
        rw [hcast]
        exact hdiv_le
    simp only [subcube_origin_apply, subcube_side]
    constructor
    · rw [le_div_iff₀ hs] at hlower_real
      change (i d : ℝ) * (B.side / 2 ^ l) ≤ x d - B.origin d at hlower_real
      linarith
    · rw [div_le_iff₀ hs] at hupper_real
      change x d - B.origin d ≤ ((i d : ℝ) + 1) * (B.side / 2 ^ l) at hupper_real
      linarith

/-- Upper bound on pairwise distances inside a cube `C : Cube3D`. -/
theorem Cube3D.dist_le_side_mul_sqrt_three (C : Cube3D) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ C.toSet) (hy : y ∈ C.toSet) :
    dist x y ≤ C.side * Real.sqrt 3 := by
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ d : Fin 3, dist (x d) (y d) ^ 2 ≤ C.side ^ 2 := by
    intro d
    rw [Real.dist_eq]
    have h1 := (hx d).1
    have h2 := (hx d).2
    have h3 := (hy d).1
    have h4 := (hy d).2
    have habs : |x d - y d| ≤ C.side := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact sq_le_sq' (by linarith [abs_nonneg (x d - y d)]) habs
  have hsum : ∑ d : Fin 3, dist (x d) (y d) ^ 2 ≤ 3 * C.side ^ 2 := by
    calc
      ∑ d : Fin 3, dist (x d) (y d) ^ 2 ≤ ∑ _d : Fin 3, C.side ^ 2 :=
        Finset.sum_le_sum (fun d _ ↦ hcoord d)
      _ = 3 * C.side ^ 2 := by norm_num
  calc
    Real.sqrt (∑ d : Fin 3, dist (x d) (y d) ^ 2)
      ≤ Real.sqrt (3 * C.side ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C.side * Real.sqrt 3 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq C.side_pos.le, mul_comm]

/-- Every `Cube3D.toSet` is bounded. -/
theorem Cube3D.isBounded_toSet (C : Cube3D) : Bornology.IsBounded C.toSet :=
  Metric.isBounded_iff.mpr ⟨C.side * Real.sqrt 3, fun _ hx _ hy ↦
    C.dist_le_side_mul_sqrt_three hx hy⟩

/-- Exact diameter of `C.toSet`: $\mathrm{diam}(C) = s\sqrt{3}$. -/
@[simp]
theorem Cube3D.diam (C : Cube3D) : Metric.diam C.toSet = C.side * Real.sqrt 3 := by
  apply le_antisymm
  · exact Metric.diam_le_of_forall_dist_le (mul_nonneg C.side_pos.le (Real.sqrt_nonneg 3))
      (fun _ hx _ hy ↦ C.dist_le_side_mul_sqrt_three hx hy)
  · let opp : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun d ↦ C.origin d + C.side)
    have hopp : opp ∈ C.toSet := fun d ↦ ⟨by simp [opp, C.side_pos.le], by simp [opp]⟩
    have hdist : dist C.origin opp = C.side * Real.sqrt 3 := by
      rw [EuclideanSpace.dist_eq]
      have hsum : ∑ d : Fin 3, dist (C.origin d) (opp d) ^ 2 = 3 * C.side ^ 2 := by
        simp [opp, abs_of_pos C.side_pos]
      rw [hsum, Real.sqrt_mul (by norm_num), Real.sqrt_sq C.side_pos.le, mul_comm]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem C.isBounded_toSet C.origin_mem_toSet hopp

/-- Distance from any point in `C.toSet` to `C.center` is at most $s\sqrt{3}/2$. -/
theorem Cube3D.dist_center_le (C : Cube3D) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ C.toSet) :
    dist x C.center ≤ C.side * Real.sqrt 3 / 2 := by
  rw [EuclideanSpace.dist_eq]
  have hcoord : ∀ d : Fin 3, dist (x d) (C.center d) ^ 2 ≤ (C.side / 2) ^ 2 := by
    intro d
    rw [Real.dist_eq, C.center_apply]
    have h1 := (hx d).1
    have h2 := (hx d).2
    have habs : |x d - (C.origin d + C.side / 2)| ≤ C.side / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact sq_le_sq' (by linarith [abs_nonneg (x d - (C.origin d + C.side / 2))]) habs
  have hsum : ∑ d : Fin 3, dist (x d) (C.center d) ^ 2 ≤ 3 * (C.side / 2) ^ 2 := by
    calc
      ∑ d : Fin 3, dist (x d) (C.center d) ^ 2 ≤ ∑ _d : Fin 3, (C.side / 2) ^ 2 :=
        Finset.sum_le_sum (fun d _ ↦ hcoord d)
      _ = 3 * (C.side / 2) ^ 2 := by norm_num
  calc
    Real.sqrt (∑ d : Fin 3, dist (x d) (C.center d) ^ 2)
      ≤ Real.sqrt (3 * (C.side / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C.side * Real.sqrt 3 / 2 := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (div_pos C.side_pos zero_lt_two).le]
      ring

/-- Infimum Euclidean distance between two sets in $\mathbb{R}^3$. -/
noncomputable def setDist (X Y : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ X, ∃ y ∈ Y, d = dist x y}

/-- Definitional expansion of `setDist`. -/
theorem setDist_def (X Y : Set (EuclideanSpace ℝ (Fin 3))) :
    setDist X Y = sInf {d : ℝ | ∃ x ∈ X, ∃ y ∈ Y, d = dist x y} := rfl

/-- Strong admissibility condition `\eqref{eq:adm}` with parameter `η`, guarded by nonemptiness and
boundedness of `X` and `Y`. -/
def IsStronglyAdmissible (η : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
    max (Metric.diam X) (Metric.diam Y) ≤ η * setDist X Y

/-- Definitional characterization of `IsStronglyAdmissible`. -/
@[simp, grind =]
theorem isStronglyAdmissible_iff (η : ℝ) (X Y : Set (EuclideanSpace ℝ (Fin 3))) :
    IsStronglyAdmissible η X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Bornology.IsBounded X ∧ Bornology.IsBounded Y ∧
        max (Metric.diam X) (Metric.diam Y) ≤ η * setDist X Y := Iff.rfl

/-- Well-separation predicate for two octree coordinates at level `l`: at least one coordinate
differs by at least `2`. -/
def isWellSeparated {l : ℕ} (i j : OctreeCoord l) : Prop :=
  ∃ d : Fin 3, 2 ≤ Int.natAbs ((i d : ℤ) - (j d : ℤ))

/-- Definitional characterization of `isWellSeparated`. -/
@[simp, grind =]
theorem isWellSeparated_iff {l : ℕ} (i j : OctreeCoord l) :
    isWellSeparated i j ↔ ∃ d : Fin 3, 2 ≤ Int.natAbs ((i d : ℤ) - (j d : ℤ)) := Iff.rfl

/-- Decidability of `isWellSeparated`. -/
instance instDecidableRelIsWellSeparated {l : ℕ} :
    DecidableRel (@isWellSeparated l) :=
  fun i j ↦ inferInstanceAs (Decidable (∃ d : Fin 3, 2 ≤ Int.natAbs ((i d : ℤ) - (j d : ℤ))))

/-- Two level-`l` subcubes intersect iff all three coordinate index differences are at most `1`. -/
theorem Cube3D.subcube_inter_nonempty_iff (B : Cube3D) {l : ℕ} (i j : OctreeCoord l) :
    ((B.subcube l i).toSet ∩ (B.subcube l j).toSet).Nonempty ↔
      ∀ d : Fin 3, Int.natAbs ((i d : ℤ) - (j d : ℤ)) ≤ 1 := by
  let s : ℝ := B.side / 2 ^ l
  have hs : 0 < s := div_pos B.side_pos (pow_pos zero_lt_two l)
  constructor
  · rintro ⟨x, hxi, hxj⟩ d
    by_contra hgt
    have hge : 2 ≤ Int.natAbs ((i d : ℤ) - (j d : ℤ)) := by omega
    have hxi_d := hxi d
    have hxj_d := hxj d
    simp only [subcube_origin_apply, subcube_side] at hxi_d hxj_d
    rcases le_total (i d).val (j d).val with hij | hji
    · have hij2 : ((i d).val : ℝ) + 2 ≤ ((j d).val : ℝ) := by
        exact_mod_cast (show (i d).val + 2 ≤ (j d).val by omega)
      nlinarith
    · have hji2 : ((j d).val : ℝ) + 2 ≤ ((i d).val : ℝ) := by
        exact_mod_cast (show (j d).val + 2 ≤ (i d).val by omega)
      nlinarith
  · intro hle
    refine ⟨WithLp.toLp 2 (fun d ↦ B.origin d + (max (i d).val (j d).val : ℝ) * s), ?_, ?_⟩
    · intro d
      simp only [subcube_origin_apply, subcube_side]
      have hd := hle d
      have h1 : (i d).val ≤ max (i d).val (j d).val := le_max_left _ _
      have h2 : max (i d).val (j d).val ≤ (i d).val + 1 := by omega
      have h1r : ((i d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by exact_mod_cast h1
      have h2r : (max (i d).val (j d).val : ℝ) ≤ ((i d).val : ℝ) + 1 := by exact_mod_cast h2
      constructor <;> nlinarith
    · intro d
      simp only [subcube_origin_apply, subcube_side]
      have hd := hle d
      have h1 : (j d).val ≤ max (i d).val (j d).val := le_max_right _ _
      have h2 : max (i d).val (j d).val ≤ (j d).val + 1 := by omega
      have h1r : ((j d).val : ℝ) ≤ (max (i d).val (j d).val : ℝ) := by exact_mod_cast h1
      have h2r : (max (i d).val (j d).val : ℝ) ≤ ((j d).val : ℝ) + 1 := by exact_mod_cast h2
      constructor <;> nlinarith

/-- Two level-`l` subcubes are disjoint iff their octree coordinates are well-separated. -/
theorem Cube3D.disjoint_subcube_iff_isWellSeparated (B : Cube3D) {l : ℕ}
    (i j : OctreeCoord l) :
    Disjoint (B.subcube l i).toSet (B.subcube l j).toSet ↔ isWellSeparated i j := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    B.subcube_inter_nonempty_iff, isWellSeparated_iff]
  push Not
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, by omega⟩

/-- Any two points in well-separated level-`l` subcubes are separated by at least `B.side / 2 ^ l`.
-/
theorem Cube3D.subcube_side_le_dist_of_isWellSeparated (B : Cube3D) {l : ℕ}
    {i j : OctreeCoord l} (hij : isWellSeparated i j) {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (B.subcube l i).toSet) (hy : y ∈ (B.subcube l j).toSet) :
    B.side / 2 ^ l ≤ dist x y := by
  rcases hij with ⟨d, hd⟩
  have hxd := hx d
  have hyd := hy d
  simp only [subcube_origin_apply, subcube_side] at hxd hyd
  have hcoord : B.side / 2 ^ l ≤ dist (x d) (y d) := by
    rw [Real.dist_eq]
    rcases le_total (i d).val (j d).val with hij_le | hji_le
    · have hij2 : ((i d).val : ℝ) + 2 ≤ ((j d).val : ℝ) := by
        exact_mod_cast (show (i d).val + 2 ≤ (j d).val by omega)
      have hsub : B.side / 2 ^ l ≤ y d - x d := by nlinarith
      exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    · have hji2 : ((j d).val : ℝ) + 2 ≤ ((i d).val : ℝ) := by
        exact_mod_cast (show (j d).val + 2 ≤ (i d).val by omega)
      have hsub : B.side / 2 ^ l ≤ x d - y d := by nlinarith
      exact hsub.trans (le_abs_self _)
  calc
    B.side / 2 ^ l ≤ dist (x d) (y d) := hcoord
    _ = Real.sqrt (dist (x d) (y d) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (∑ k : Fin 3, dist (x k) (y k) ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (dist (x k) (y k))) (Finset.mem_univ d)
    _ = dist x y := (EuclideanSpace.dist_eq x y).symm

/-- For well-separated level-`l` subcubes, `setDist` is at least `B.side / 2 ^ l`. -/
theorem Cube3D.subcube_side_le_setDist_of_isWellSeparated (B : Cube3D) {l : ℕ}
    {i j : OctreeCoord l} (hij : isWellSeparated i j) :
    B.side / 2 ^ l ≤ setDist (B.subcube l i).toSet (B.subcube l j).toSet := by
  rw [setDist_def]
  apply le_csInf
  · exact ⟨dist (B.subcube l i).origin (B.subcube l j).origin,
      (B.subcube l i).origin, (B.subcube l i).origin_mem_toSet,
      (B.subcube l j).origin, (B.subcube l j).origin_mem_toSet, rfl⟩
  · rintro d ⟨x, hx, y, hy, rfl⟩
    exact B.subcube_side_le_dist_of_isWellSeparated hij hx hy

/-- Equivalence between strong admissibility with $\eta = \sqrt{3}$ (`\eqref{eq:adm}`) and
well-separation for level-`l` subcubes. -/
theorem Cube3D.isStronglyAdmissible_sqrt3_subcube_iff (B : Cube3D) {l : ℕ}
    (i j : OctreeCoord l) :
    IsStronglyAdmissible (Real.sqrt 3) (B.subcube l i).toSet (B.subcube l j).toSet ↔
      isWellSeparated i j := by
  constructor
  · rintro ⟨_, _, _, _, hadm⟩
    by_contra hnot
    have hnot_all : ∀ d : Fin 3, Int.natAbs ((i d : ℤ) - (j d : ℤ)) ≤ 1 := by
      intro d
      by_contra hgt
      exact hnot ⟨d, by omega⟩
    obtain ⟨z, hzi, hzj⟩ := (B.subcube_inter_nonempty_iff i j).mpr hnot_all
    have hdist_zero : setDist (B.subcube l i).toSet (B.subcube l j).toSet = 0 := by
      apply le_antisymm
      · exact csInf_le ⟨0, fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg⟩
          ⟨z, hzi, z, hzj, (dist_self z).symm⟩
      · exact le_csInf ⟨0, z, hzi, z, hzj, (dist_self z).symm⟩
          (fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ dist_nonneg)
    simp only [hdist_zero, mul_zero, Cube3D.diam, Cube3D.subcube_side, max_self] at hadm
    have hpos : 0 < B.side / 2 ^ l * Real.sqrt 3 :=
      mul_pos (div_pos B.side_pos (pow_pos zero_lt_two l)) (Real.sqrt_pos.mpr (by norm_num))
    linarith
  · intro hij
    refine ⟨(B.subcube l i).toSet_nonempty, (B.subcube l j).toSet_nonempty,
      (B.subcube l i).isBounded_toSet, (B.subcube l j).isBounded_toSet, ?_⟩
    simp only [Cube3D.diam, Cube3D.subcube_side, max_self]
    have hle := B.subcube_side_le_setDist_of_isWellSeparated hij
    have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    calc
      B.side / 2 ^ l * Real.sqrt 3 = Real.sqrt 3 * (B.side / 2 ^ l) := mul_comm _ _
      _ ≤ Real.sqrt 3 * setDist (B.subcube l i).toSet (B.subcube l j).toSet :=
        mul_le_mul_of_nonneg_left hle hsq

end OctreeGeometry

end Papers.arxiv_2307_16303
