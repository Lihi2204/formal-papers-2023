module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.VisibilityReflection

/-!
# Compound Symmetry Groups and Two-Disk Systems

Foundational definitions and basic operational API for compound symmetry groups on metric spaces,
planar multi-disk groups, and two-disk systems $GG_{n_1, n_2}(r_1, r_2)$:

* **General compound symmetry groups on metric spaces**: piecewise extension `piecewisePerm` of a
  subspace isometry `s ≃ᵢ s` by the identity outside `s`, left-to-right composition carrier
  `piecewiseLeftOp` and action `leftOpApply` in `(Equiv.Perm X)ᵐᵒᵖ` satisfying `ab(x) = b(a(x))`,
  subgroup closure `compoundSymmetryGroup`, and orbits `leftOpOrbit`.
* **Planar disk rotations, multi-disk systems, and two-disk systems**: standard disk centers
  `diskCenterLeft = (-1, 0)` and `diskCenterRight = (1, 0)`, closed-disk rotation isometries
  `planarDiskRotIsom`, clockwise `-2π / n` disk generators `diskRotGen`, multi-disk groups
  `multiDiskGroup`, two-disk generators `twoDiskLeftGen` and `twoDiskRightGen`, two-disk groups
  `twoDiskGroup` ($GG_{n_1, n_2}(r_1, r_2)$) and orbits `twoDiskOrbit`, and single-generator
  elements `singleGenElem` ($a^\alpha b^\beta$).

## Main declarations

* `Papers.arxiv_2302_12950.piecewisePerm`, `Papers.arxiv_2302_12950.piecewiseLeftOp`,
  `Papers.arxiv_2302_12950.leftOpApply`, `Papers.arxiv_2302_12950.compoundSymmetryGroup`,
  `Papers.arxiv_2302_12950.leftOpOrbit`.
* `Papers.arxiv_2302_12950.diskCenterLeft`, `Papers.arxiv_2302_12950.diskCenterRight`,
  `Papers.arxiv_2302_12950.planarDiskRotIsom`, `Papers.arxiv_2302_12950.diskRotGen`,
  `Papers.arxiv_2302_12950.multiDiskGroup`, `Papers.arxiv_2302_12950.twoDiskLeftGen`,
  `Papers.arxiv_2302_12950.twoDiskRightGen`, `Papers.arxiv_2302_12950.twoDiskGroup`,
  `Papers.arxiv_2302_12950.twoDiskOrbit`, `Papers.arxiv_2302_12950.singleGenElem`.

## Source correspondence

* Section "Definitions and Basic Properties of Two-Disk Systems": `piecewisePerm`,
  `piecewiseLeftOp`, `leftOpApply`, `compoundSymmetryGroup`, `leftOpOrbit`, `diskCenterLeft`,
  `diskCenterRight`, `planarDiskRotIsom`, `diskRotGen`, `twoDiskLeftGen`, `twoDiskRightGen`,
  `twoDiskGroup`, `twoDiskOrbit`.
* Section "Single-Generator Images": `singleGenElem`.
* Section "Summary and Conclusions": `multiDiskGroup`, `twoDiskGroup_eq_multiDiskGroup`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanSpace Real

namespace Papers.arxiv_2302_12950

open EuclideanGeometry

/-! ### Section 1: General Compound Symmetry Groups on Metric Spaces -/

section PiecewisePerm

variable {X : Type*} [PseudoMetricSpace X]

/-- Extends a subspace self-isometry `f : s ≃ᵢ s` to a permutation of the ambient space `X` by
acting as `f` on `s` and as the identity outside `s`. -/
noncomputable def piecewisePerm (s : Set X) (f : s ≃ᵢ s) : Equiv.Perm X :=
  @Equiv.Perm.ofSubtype X (· ∈ s) (Classical.decPred (· ∈ s)) f.toEquiv

/-- Definitional unfolding of `piecewisePerm`. -/
theorem piecewisePerm_def (s : Set X) (f : s ≃ᵢ s) :
    piecewisePerm s f =
      @Equiv.Perm.ofSubtype X (· ∈ s) (Classical.decPred (· ∈ s)) f.toEquiv := by
  rfl

/-- Inside `s`, `piecewisePerm s f` evaluates via `f`. -/
@[simp, grind =]
theorem piecewisePerm_apply_of_mem {s : Set X} (f : s ≃ᵢ s) {x : X} (hx : x ∈ s) :
    piecewisePerm s f x = f ⟨x, hx⟩ := by
  exact @Equiv.Perm.ofSubtype_apply_of_mem X (· ∈ s) (Classical.decPred (· ∈ s)) x f.toEquiv hx

/-- Outside `s`, `piecewisePerm s f` fixes `x`. -/
@[simp, grind =]
theorem piecewisePerm_apply_of_notMem {s : Set X} (f : s ≃ᵢ s) {x : X} (hx : x ∉ s) :
    piecewisePerm s f x = x := by
  exact @Equiv.Perm.ofSubtype_apply_of_not_mem X (· ∈ s) (Classical.decPred (· ∈ s)) x f.toEquiv hx

/-- Extending the identity subspace isometry produces the identity permutation `1`. -/
@[simp, grind =]
theorem piecewisePerm_refl (s : Set X) :
    piecewisePerm s (IsometryEquiv.refl s) = 1 := by
  exact (@Equiv.Perm.ofSubtype X (· ∈ s) (Classical.decPred (· ∈ s))).map_one

/-- Extending the inverse subspace isometry produces the inverse permutation. -/
@[simp, grind =]
theorem piecewisePerm_symm (s : Set X) (f : s ≃ᵢ s) :
    piecewisePerm s f.symm = (piecewisePerm s f)⁻¹ := by
  exact (@Equiv.Perm.ofSubtype X (· ∈ s) (Classical.decPred (· ∈ s))).map_inv f.toEquiv

/-- Extending the composition `f.trans g` reverses multiplication order in `Equiv.Perm X`. -/
theorem piecewisePerm_trans (s : Set X) (f g : s ≃ᵢ s) :
    piecewisePerm s (f.trans g) = piecewisePerm s g * piecewisePerm s f := by
  exact (@Equiv.Perm.ofSubtype X (· ∈ s) (Classical.decPred (· ∈ s))).map_mul g.toEquiv f.toEquiv

end PiecewisePerm

section CompoundSymmetry

variable {X : Type*}

/-- Left-to-right composition element in `(Equiv.Perm X)ᵐᵒᵖ` associated with a subspace isometry
`f : s ≃ᵢ s`. -/
noncomputable def piecewiseLeftOp [PseudoMetricSpace X] (s : Set X) (f : s ≃ᵢ s) :
    (Equiv.Perm X)ᵐᵒᵖ :=
  MulOpposite.op (piecewisePerm s f)

/-- Definitional unfolding of `piecewiseLeftOp`. -/
theorem piecewiseLeftOp_def [PseudoMetricSpace X] (s : Set X) (f : s ≃ᵢ s) :
    piecewiseLeftOp s f = MulOpposite.op (piecewisePerm s f) := by
  rfl

/-- `piecewiseLeftOp` sends the identity subspace isometry to `1`. -/
@[simp, grind =]
theorem piecewiseLeftOp_refl [PseudoMetricSpace X] (s : Set X) :
    piecewiseLeftOp s (IsometryEquiv.refl s) = 1 := by
  simp [piecewiseLeftOp_def]

/-- `piecewiseLeftOp` sends the inverse subspace isometry to the group inverse. -/
@[simp, grind =]
theorem piecewiseLeftOp_symm [PseudoMetricSpace X] (s : Set X) (f : s ≃ᵢ s) :
    piecewiseLeftOp s f.symm = (piecewiseLeftOp s f)⁻¹ := by
  simp [piecewiseLeftOp_def]

/-- `piecewiseLeftOp` sends left-to-right composition `f.trans g` to `piecewiseLeftOp s f *
piecewiseLeftOp s g`. -/
@[simp, grind =]
theorem piecewiseLeftOp_trans [PseudoMetricSpace X] (s : Set X) (f g : s ≃ᵢ s) :
    piecewiseLeftOp s (f.trans g) = piecewiseLeftOp s f * piecewiseLeftOp s g := by
  rw [piecewiseLeftOp_def, piecewisePerm_trans, MulOpposite.op_mul]
  rfl

/-- Evaluation of an element `g : (Equiv.Perm X)ᵐᵒᵖ` on `x : X`, satisfying left-to-right
composition `(g * h)(x) = h(g(x))`. -/
def leftOpApply (g : (Equiv.Perm X)ᵐᵒᵖ) (x : X) : X :=
  g.unop x

/-- Definitional unfolding of `leftOpApply`. -/
theorem leftOpApply_def (g : (Equiv.Perm X)ᵐᵒᵖ) (x : X) :
    leftOpApply g x = g.unop x := by
  rfl

/-- Extensionality for `(Equiv.Perm X)ᵐᵒᵖ` via `leftOpApply`. -/
theorem ext_leftOpApply {g h : (Equiv.Perm X)ᵐᵒᵖ}
    (H : ∀ x : X, leftOpApply g x = leftOpApply h x) : g = h :=
  MulOpposite.unop_injective (Equiv.ext H)

/-- Evaluating `1` via `leftOpApply` acts as the identity. -/
@[simp, grind =]
theorem leftOpApply_one (x : X) : leftOpApply (1 : (Equiv.Perm X)ᵐᵒᵖ) x = x := by
  rfl

/-- Left-to-right composition law `leftOpApply (g * h) x = leftOpApply h (leftOpApply g x)`. -/
@[simp, grind =]
theorem leftOpApply_mul (g h : (Equiv.Perm X)ᵐᵒᵖ) (x : X) :
    leftOpApply (g * h) x = leftOpApply h (leftOpApply g x) := by
  rfl

/-- Applying `g⁻¹` after `g` recovers `x`. -/
@[simp, grind =]
theorem leftOpApply_inv_apply (g : (Equiv.Perm X)ᵐᵒᵖ) (x : X) :
    leftOpApply g⁻¹ (leftOpApply g x) = x := by
  rw [← leftOpApply_mul, mul_inv_cancel, leftOpApply_one]

/-- Applying `g` after `g⁻¹` recovers `x`. -/
@[simp, grind =]
theorem leftOpApply_apply_inv (g : (Equiv.Perm X)ᵐᵒᵖ) (x : X) :
    leftOpApply g (leftOpApply g⁻¹ x) = x := by
  rw [← leftOpApply_mul, inv_mul_cancel, leftOpApply_one]

/-- For every `g : (Equiv.Perm X)ᵐᵒᵖ`, `leftOpApply g` is bijective on `X`. -/
theorem leftOpApply_bijective (g : (Equiv.Perm X)ᵐᵒᵖ) :
    Function.Bijective (leftOpApply g) := by
  exact g.unop.bijective

/-- Inside `s`, `leftOpApply (piecewiseLeftOp s f)` evaluates via `f`. -/
@[simp, grind =]
theorem leftOpApply_piecewiseLeftOp_of_mem [PseudoMetricSpace X] {s : Set X} (f : s ≃ᵢ s)
    {x : X} (hx : x ∈ s) :
    leftOpApply (piecewiseLeftOp s f) x = f ⟨x, hx⟩ := by
  simp [leftOpApply_def, piecewiseLeftOp_def, hx]

/-- Outside `s`, `leftOpApply (piecewiseLeftOp s f)` fixes `x`. -/
@[simp, grind =]
theorem leftOpApply_piecewiseLeftOp_of_notMem [PseudoMetricSpace X] {s : Set X} (f : s ≃ᵢ s)
    {x : X} (hx : x ∉ s) :
    leftOpApply (piecewiseLeftOp s f) x = x := by
  simp [leftOpApply_def, piecewiseLeftOp_def, hx]

/-- The compound symmetry group generated by an indexed family of subspace self-isometries
`f : ∀ i, s i ≃ᵢ s i`, realized as a subgroup of `(Equiv.Perm X)ᵐᵒᵖ` under left-to-right
composition. -/
noncomputable def compoundSymmetryGroup [PseudoMetricSpace X] {ι : Type*} (s : ι → Set X)
    (f : ∀ i, s i ≃ᵢ s i) : Subgroup ((Equiv.Perm X)ᵐᵒᵖ) :=
  Subgroup.closure (Set.range fun i ↦ piecewiseLeftOp (s i) (f i))

/-- Definitional unfolding of `compoundSymmetryGroup`. -/
theorem compoundSymmetryGroup_def [PseudoMetricSpace X] {ι : Type*} (s : ι → Set X)
    (f : ∀ i, s i ≃ᵢ s i) :
    compoundSymmetryGroup s f =
      Subgroup.closure (Set.range fun i ↦ piecewiseLeftOp (s i) (f i)) := by
  rfl

/-- Each generator `piecewiseLeftOp (s i) (f i)` belongs to `compoundSymmetryGroup s f`. -/
theorem piecewiseLeftOp_mem_compoundSymmetryGroup [PseudoMetricSpace X] {ι : Type*} (s : ι → Set X)
    (f : ∀ i, s i ≃ᵢ s i) (i : ι) :
    piecewiseLeftOp (s i) (f i) ∈ compoundSymmetryGroup s f := by
  exact Subgroup.subset_closure (Set.mem_range_self i)

/-- The orbit of a point `x : X` under a subgroup `G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)` acting via
`leftOpApply`. -/
def leftOpOrbit (G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)) (x : X) : Set X :=
  {y | ∃ g ∈ G, leftOpApply g x = y}

/-- Definitional unfolding of `leftOpOrbit`. -/
theorem leftOpOrbit_def (G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)) (x : X) :
    leftOpOrbit G x = {y | ∃ g ∈ G, leftOpApply g x = y} := by
  rfl

/-- Membership characterization for `leftOpOrbit`. -/
@[simp, grind =]
theorem mem_leftOpOrbit_iff {G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)} {x y : X} :
    y ∈ leftOpOrbit G x ↔ ∃ g ∈ G, leftOpApply g x = y := by
  rfl

/-- Every point belongs to its own `leftOpOrbit`. -/
theorem self_mem_leftOpOrbit (G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)) (x : X) :
    x ∈ leftOpOrbit G x := by
  exact ⟨1, G.one_mem, leftOpApply_one x⟩

/-- For any `g ∈ G`, `leftOpApply g x` belongs to `leftOpOrbit G x`. -/
theorem leftOpApply_mem_leftOpOrbit {G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)} {g : (Equiv.Perm X)ᵐᵒᵖ}
    (hg : g ∈ G) (x : X) :
    leftOpApply g x ∈ leftOpOrbit G x := by
  exact ⟨g, hg, rfl⟩

/-- If `y` lies in `leftOpOrbit G x`, then `leftOpOrbit G y = leftOpOrbit G x`. -/
theorem leftOpOrbit_eq_of_mem {G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)} {x y : X}
    (hy : y ∈ leftOpOrbit G x) :
    leftOpOrbit G y = leftOpOrbit G x := by
  rcases hy with ⟨g, hg, rfl⟩
  ext z
  simp only [mem_leftOpOrbit_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g * h, G.mul_mem hg hh, leftOpApply_mul g h x⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, by rw [leftOpApply_mul, leftOpApply_inv_apply]⟩

/-- Every orbit of a finite subgroup `G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)` is finite. -/
theorem finite_leftOpOrbit_of_finite (G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)) [Finite G] (x : X) :
    (leftOpOrbit G x).Finite := by
  refine (Set.finite_range (fun g : G ↦ leftOpApply (g : (Equiv.Perm X)ᵐᵒᵖ) x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨⟨g, hg⟩, rfl⟩

/-- If some point has an infinite orbit under `G`, then `G` is infinite. -/
theorem infinite_of_infinite_leftOpOrbit {G : Subgroup ((Equiv.Perm X)ᵐᵒᵖ)} {x : X}
    (h : (leftOpOrbit G x).Infinite) : Infinite G := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact h (finite_leftOpOrbit_of_finite G x)

end CompoundSymmetry

/-! ### Section 2: Planar Disk Rotations, Multi-Disk Systems, and Two-Disk Systems -/

section TwoDiskSystems

/-- Standard center `(-1, 0)` of the left disk in a normalized two-disk system. -/
noncomputable def diskCenterLeft : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]

/-- Definitional unfolding of `diskCenterLeft`. -/
theorem diskCenterLeft_def : diskCenterLeft = !₂[-1, 0] := by
  rfl

/-- Standard center `(1, 0)` of the right disk in a normalized two-disk system. -/
noncomputable def diskCenterRight : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

/-- Definitional unfolding of `diskCenterRight`. -/
theorem diskCenterRight_def : diskCenterRight = !₂[1, 0] := by
  rfl

/-- First coordinate of `diskCenterLeft`. -/
@[simp, grind =]
theorem diskCenterLeft_apply_zero : diskCenterLeft 0 = -1 := by
  rfl

/-- Second coordinate of `diskCenterLeft`. -/
@[simp, grind =]
theorem diskCenterLeft_apply_one : diskCenterLeft 1 = 0 := by
  rfl

/-- First coordinate of `diskCenterRight`. -/
@[simp, grind =]
theorem diskCenterRight_apply_zero : diskCenterRight 0 = 1 := by
  rfl

/-- Second coordinate of `diskCenterRight`. -/
@[simp, grind =]
theorem diskCenterRight_apply_one : diskCenterRight 1 = 0 := by
  rfl

/-- Under `planarComplexEquiv`, `diskCenterLeft` maps to `-1 : ℂ`. -/
@[grind =]
theorem planarComplexEquiv_diskCenterLeft : planarComplexEquiv diskCenterLeft = -1 := by
  simp [diskCenterLeft_def, planarComplexEquiv_apply]

/-- Under `planarComplexEquiv`, `diskCenterRight` maps to `1 : ℂ`. -/
@[grind =]
theorem planarComplexEquiv_diskCenterRight : planarComplexEquiv diskCenterRight = 1 := by
  simp [diskCenterRight_def, planarComplexEquiv_apply]

/-- The Euclidean distance between `diskCenterLeft` and `diskCenterRight` equals `2`. -/
theorem dist_diskCenterLeft_diskCenterRight : dist diskCenterLeft diskCenterRight = 2 := by
  rw [← planarComplexEquiv.isometry.dist_eq, planarComplexEquiv_diskCenterLeft,
    planarComplexEquiv_diskCenterRight, dist_eq_norm]
  norm_num

/-- The two standard disk centers `(-1, 0)` and `(1, 0)` are distinct. -/
theorem diskCenterLeft_ne_diskCenterRight : diskCenterLeft ≠ diskCenterRight := by
  intro h
  have hd := dist_diskCenterLeft_diskCenterRight
  rw [h, dist_self] at hd
  norm_num at hd

private lemma closedBall_rot_mem {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (θ : ℝ)
    (hx : x ∈ Metric.closedBall c r) :
    c + planarRot θ (x - c) ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, LinearIsometryEquiv.norm_map,
    ← dist_eq_norm]
  exact Metric.mem_closedBall.mp hx

/-- Affine rotation `x ↦ c + planarRot θ (x - c)` about `c` by angle `θ` restricted to the closed
disk `Metric.closedBall c r` as a subspace self-isometry. -/
noncomputable def planarDiskRotIsom (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    Metric.closedBall c r ≃ᵢ Metric.closedBall c r where
  toFun x := ⟨c + planarRot θ (x.1 - c), closedBall_rot_mem θ x.2⟩
  invFun x := ⟨c + planarRot (-θ) (x.1 - c), closedBall_rot_mem (-θ) x.2⟩
  left_inv x := by
    ext1
    simp [← planarRot_add]
  right_inv x := by
    ext1
    simp [← planarRot_add]
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (c + planarRot θ (x.1 - c)) (c + planarRot θ (y.1 - c)) = dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub,
      LinearIsometryEquiv.norm_map, sub_sub_sub_cancel_right]

/-- Definitional unfolding of `planarDiskRotIsom` on underlying points. -/
theorem planarDiskRotIsom_def (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ)
    (x : Metric.closedBall c r) :
    (planarDiskRotIsom c r θ x : EuclideanSpace ℝ (Fin 2)) = c + planarRot θ (x.1 - c) := by
  rfl

/-- Coercion formula for `planarDiskRotIsom`. -/
@[simp, grind =]
theorem coe_planarDiskRotIsom_apply (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ)
    (x : Metric.closedBall c r) :
    (planarDiskRotIsom c r θ x : EuclideanSpace ℝ (Fin 2)) = c + planarRot θ (x.1 - c) := by
  rfl

/-- `planarDiskRotIsom c r 0` is the identity isometry on `Metric.closedBall c r`. -/
theorem planarDiskRotIsom_zero (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planarDiskRotIsom c r 0 = IsometryEquiv.refl (Metric.closedBall c r) :=
  IsometryEquiv.ext fun x ↦ Subtype.ext (by simp; rfl)

private lemma planarDiskRotIsom_symm (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ) :
    (planarDiskRotIsom c r θ).symm = planarDiskRotIsom c r (-θ) :=
  IsometryEquiv.ext fun _ ↦ Subtype.ext rfl

private lemma planarDiskRotIsom_trans (c : EuclideanSpace ℝ (Fin 2)) (r θ₁ θ₂ : ℝ) :
    (planarDiskRotIsom c r θ₁).trans (planarDiskRotIsom c r θ₂) =
      planarDiskRotIsom c r (θ₁ + θ₂) :=
  IsometryEquiv.ext fun x ↦ Subtype.ext (by simp [← planarRot_add, add_comm θ₁ θ₂])

private lemma piecewiseLeftOp_planarDiskRotIsom_npow (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ)
    (m : ℕ) :
    piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r θ) ^ m =
      piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r (m * θ)) := by
  induction m with
  | zero =>
    simp [planarDiskRotIsom_zero]
  | succ m ih =>
    rw [pow_succ, ih, ← piecewiseLeftOp_trans, planarDiskRotIsom_trans]
    push_cast
    ring_nf

private lemma piecewiseLeftOp_planarDiskRotIsom_zpow (c : EuclideanSpace ℝ (Fin 2)) (r θ : ℝ)
    (k : ℤ) :
    piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r θ) ^ k =
      piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r (k * θ)) := by
  cases k with
  | ofNat m =>
    simpa using piecewiseLeftOp_planarDiskRotIsom_npow c r θ m
  | negSucc m =>
    rw [zpow_negSucc, piecewiseLeftOp_planarDiskRotIsom_npow, ← piecewiseLeftOp_symm,
      planarDiskRotIsom_symm]
    push_cast
    ring_nf

/-- Piecewise clockwise rotation of the closed disk `Metric.closedBall c r` by angle `-2π / n` in
`(Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ`. -/
noncomputable def diskRotGen (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (n : ℕ) :
    (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ :=
  piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r (-2 * Real.pi / n))

/-- Definitional unfolding of `diskRotGen`. -/
theorem diskRotGen_def (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (n : ℕ) :
    diskRotGen c r n =
      piecewiseLeftOp (Metric.closedBall c r) (planarDiskRotIsom c r (-2 * Real.pi / n)) := by
  rfl

/-- Inside `Metric.closedBall c r`, `diskRotGen c r n` rotates about `c` by `-2π / n`. -/
@[simp, grind =]
theorem leftOpApply_diskRotGen_of_mem {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall c r) :
    leftOpApply (diskRotGen c r n) x = c + planarRot (-2 * Real.pi / n) (x - c) := by
  simp [diskRotGen_def, hx]

/-- Outside `Metric.closedBall c r`, `diskRotGen c r n` fixes `x`. -/
@[simp, grind =]
theorem leftOpApply_diskRotGen_of_notMem {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall c r) :
    leftOpApply (diskRotGen c r n) x = x := by
  simp [diskRotGen_def, hx]

/-- Inside `Metric.closedBall c r`, the integer power `diskRotGen c r n ^ k` rotates about `c` by
`k * (-2π / n)`. -/
theorem leftOpApply_diskRotGen_zpow_of_mem {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ} (k : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall c r) :
    leftOpApply (diskRotGen c r n ^ k) x = c + planarRot (k * (-2 * Real.pi / n)) (x - c) := by
  rw [diskRotGen_def, piecewiseLeftOp_planarDiskRotIsom_zpow]
  simp [hx]

/-- Outside `Metric.closedBall c r`, the integer power `diskRotGen c r n ^ k` fixes `x`. -/
theorem leftOpApply_diskRotGen_zpow_of_notMem {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ}
    (k : ℤ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall c r) :
    leftOpApply (diskRotGen c r n ^ k) x = x := by
  rw [diskRotGen_def, piecewiseLeftOp_planarDiskRotIsom_zpow]
  simp [hx]

private lemma planarRot_neg_two_pi :
    planarRot (-2 * Real.pi) = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [planarRot_def, show ((-2 * Real.pi : ℝ) : Real.Angle) = 0 by
    rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.Angle.coe_neg,
      Real.Angle.coe_two_pi, neg_zero],
    Orientation.rotation_zero]

/-- The `n`-th power of `diskRotGen c r n` equals `1` for every `n : ℕ`. -/
@[simp, grind =]
theorem diskRotGen_pow_self (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (n : ℕ) :
    diskRotGen c r n ^ n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact pow_zero _
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [diskRotGen_def, piecewiseLeftOp_planarDiskRotIsom_npow,
      mul_div_cancel₀ _ hn']
    have hrot : planarDiskRotIsom c r (-2 * Real.pi) =
        IsometryEquiv.refl (Metric.closedBall c r) :=
      IsometryEquiv.ext fun x ↦ Subtype.ext (by
        rw [coe_planarDiskRotIsom_apply, planarRot_neg_two_pi]
        simp
        rfl)
    rw [hrot, piecewiseLeftOp_refl]

/-- Multi-disk compound symmetry group generated by clockwise `-2π / n i` rotations of closed
planar disks `Metric.closedBall (c i) (r i)`. -/
noncomputable def multiDiskGroup {ι : Type*} (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ)
    (n : ι → ℕ) : Subgroup ((Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) :=
  compoundSymmetryGroup (fun i ↦ Metric.closedBall (c i) (r i))
    (fun i ↦ planarDiskRotIsom (c i) (r i) (-2 * Real.pi / n i))

/-- Definitional unfolding of `multiDiskGroup`. -/
theorem multiDiskGroup_def {ι : Type*} (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ) (n : ι → ℕ) :
    multiDiskGroup c r n =
      compoundSymmetryGroup (fun i ↦ Metric.closedBall (c i) (r i))
        (fun i ↦ planarDiskRotIsom (c i) (r i) (-2 * Real.pi / n i)) := by
  rfl

/-- Each disk rotation generator `diskRotGen (c i) (r i) (n i)` belongs to `multiDiskGroup c r n`.
-/
theorem diskRotGen_mem_multiDiskGroup {ι : Type*} (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ)
    (n : ι → ℕ) (i : ι) :
    diskRotGen (c i) (r i) (n i) ∈ multiDiskGroup c r n := by
  exact piecewiseLeftOp_mem_compoundSymmetryGroup _ _ i

/-- Left-disk rotation generator $a$ of a two-disk system, rotating `Metric.closedBall (-1, 0) r₁`
by `-2π / n₁`. -/
noncomputable def twoDiskLeftGen (r₁ : ℝ) (n₁ : ℕ) :
    (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ :=
  diskRotGen diskCenterLeft r₁ n₁

/-- Definitional unfolding of `twoDiskLeftGen`. -/
theorem twoDiskLeftGen_def (r₁ : ℝ) (n₁ : ℕ) :
    twoDiskLeftGen r₁ n₁ = diskRotGen diskCenterLeft r₁ n₁ := by
  rfl

/-- Inside the left disk, `twoDiskLeftGen r₁ n₁` rotates about `diskCenterLeft` by `-2π / n₁`. -/
@[simp, grind =]
theorem leftOpApply_twoDiskLeftGen_of_mem {r₁ : ℝ} {n₁ : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall diskCenterLeft r₁) :
    leftOpApply (twoDiskLeftGen r₁ n₁) x =
      diskCenterLeft + planarRot (-2 * Real.pi / n₁) (x - diskCenterLeft) := by
  exact leftOpApply_diskRotGen_of_mem hx

/-- Outside the left disk, `twoDiskLeftGen r₁ n₁` fixes `x`. -/
@[simp, grind =]
theorem leftOpApply_twoDiskLeftGen_of_notMem {r₁ : ℝ} {n₁ : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall diskCenterLeft r₁) :
    leftOpApply (twoDiskLeftGen r₁ n₁) x = x := by
  exact leftOpApply_diskRotGen_of_notMem hx

/-- Inside the left disk, `twoDiskLeftGen r₁ n₁ ^ k` rotates about `diskCenterLeft` by
`k * (-2π / n₁)`. -/
theorem leftOpApply_twoDiskLeftGen_zpow_of_mem {r₁ : ℝ} {n₁ : ℕ} (k : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall diskCenterLeft r₁) :
    leftOpApply (twoDiskLeftGen r₁ n₁ ^ k) x =
      diskCenterLeft + planarRot (k * (-2 * Real.pi / n₁)) (x - diskCenterLeft) := by
  exact leftOpApply_diskRotGen_zpow_of_mem k hx

/-- Outside the left disk, `twoDiskLeftGen r₁ n₁ ^ k` fixes `x`. -/
theorem leftOpApply_twoDiskLeftGen_zpow_of_notMem {r₁ : ℝ} {n₁ : ℕ} (k : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall diskCenterLeft r₁) :
    leftOpApply (twoDiskLeftGen r₁ n₁ ^ k) x = x := by
  exact leftOpApply_diskRotGen_zpow_of_notMem k hx

/-- The `n₁`-th power of `twoDiskLeftGen r₁ n₁` equals `1`. -/
@[simp, grind =]
theorem twoDiskLeftGen_pow_self (r₁ : ℝ) (n₁ : ℕ) :
    twoDiskLeftGen r₁ n₁ ^ n₁ = 1 := by
  exact diskRotGen_pow_self diskCenterLeft r₁ n₁

/-- Right-disk rotation generator $b$ of a two-disk system, rotating `Metric.closedBall (1, 0) r₂`
by `-2π / n₂`. -/
noncomputable def twoDiskRightGen (r₂ : ℝ) (n₂ : ℕ) :
    (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ :=
  diskRotGen diskCenterRight r₂ n₂

/-- Definitional unfolding of `twoDiskRightGen`. -/
theorem twoDiskRightGen_def (r₂ : ℝ) (n₂ : ℕ) :
    twoDiskRightGen r₂ n₂ = diskRotGen diskCenterRight r₂ n₂ := by
  rfl

/-- Inside the right disk, `twoDiskRightGen r₂ n₂` rotates about `diskCenterRight` by `-2π / n₂`.
-/
@[simp, grind =]
theorem leftOpApply_twoDiskRightGen_of_mem {r₂ : ℝ} {n₂ : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.closedBall diskCenterRight r₂) :
    leftOpApply (twoDiskRightGen r₂ n₂) x =
      diskCenterRight + planarRot (-2 * Real.pi / n₂) (x - diskCenterRight) := by
  exact leftOpApply_diskRotGen_of_mem hx

/-- Outside the right disk, `twoDiskRightGen r₂ n₂` fixes `x`. -/
@[simp, grind =]
theorem leftOpApply_twoDiskRightGen_of_notMem {r₂ : ℝ} {n₂ : ℕ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.closedBall diskCenterRight r₂) :
    leftOpApply (twoDiskRightGen r₂ n₂) x = x := by
  exact leftOpApply_diskRotGen_of_notMem hx

/-- Inside the right disk, `twoDiskRightGen r₂ n₂ ^ k` rotates about `diskCenterRight` by
`k * (-2π / n₂)`. -/
theorem leftOpApply_twoDiskRightGen_zpow_of_mem {r₂ : ℝ} {n₂ : ℕ} (k : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall diskCenterRight r₂) :
    leftOpApply (twoDiskRightGen r₂ n₂ ^ k) x =
      diskCenterRight + planarRot (k * (-2 * Real.pi / n₂)) (x - diskCenterRight) := by
  exact leftOpApply_diskRotGen_zpow_of_mem k hx

/-- Outside the right disk, `twoDiskRightGen r₂ n₂ ^ k` fixes `x`. -/
theorem leftOpApply_twoDiskRightGen_zpow_of_notMem {r₂ : ℝ} {n₂ : ℕ} (k : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Metric.closedBall diskCenterRight r₂) :
    leftOpApply (twoDiskRightGen r₂ n₂ ^ k) x = x := by
  exact leftOpApply_diskRotGen_zpow_of_notMem k hx

/-- The `n₂`-th power of `twoDiskRightGen r₂ n₂` equals `1`. -/
@[simp, grind =]
theorem twoDiskRightGen_pow_self (r₂ : ℝ) (n₂ : ℕ) :
    twoDiskRightGen r₂ n₂ ^ n₂ = 1 := by
  exact diskRotGen_pow_self diskCenterRight r₂ n₂

/-- The two-disk compound symmetry group $GG_{n_1, n_2}(r_1, r_2)$, generated by `twoDiskLeftGen`
and `twoDiskRightGen` under left-to-right composition. -/
noncomputable def twoDiskGroup (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    Subgroup ((Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) :=
  Subgroup.closure {twoDiskLeftGen r₁ n₁, twoDiskRightGen r₂ n₂}

/-- Definitional unfolding of `twoDiskGroup`. -/
theorem twoDiskGroup_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskGroup n₁ n₂ r₁ r₂ =
      Subgroup.closure {twoDiskLeftGen r₁ n₁, twoDiskRightGen r₂ n₂} := by
  rfl

/-- The left generator $a$ belongs to `twoDiskGroup n₁ n₂ r₁ r₂`. -/
theorem twoDiskLeftGen_mem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskLeftGen r₁ n₁ ∈ twoDiskGroup n₁ n₂ r₁ r₂ := by
  exact Subgroup.subset_closure (by simp)

/-- The right generator $b$ belongs to `twoDiskGroup n₁ n₂ r₁ r₂`. -/
theorem twoDiskRightGen_mem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskRightGen r₂ n₂ ∈ twoDiskGroup n₁ n₂ r₁ r₂ := by
  exact Subgroup.subset_closure (by simp)

/-- `twoDiskGroup n₁ n₂ r₁ r₂` coincides with the two-element specialization of `multiDiskGroup` at
centers `![diskCenterLeft, diskCenterRight]`, radii `![r₁, r₂]`, and orders `![n₁, n₂]`. -/
theorem twoDiskGroup_eq_multiDiskGroup (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskGroup n₁ n₂ r₁ r₂ =
      multiDiskGroup ![diskCenterLeft, diskCenterRight] ![r₁, r₂] ![n₁, n₂] := by
  rw [twoDiskGroup_def, multiDiskGroup_def, compoundSymmetryGroup_def]
  congr 1
  ext g
  simp [Fin.exists_fin_two, twoDiskLeftGen_def, twoDiskRightGen_def, diskRotGen_def, eq_comm]

/-- The orbit of a planar point `x` under the two-disk group $GG_{n_1, n_2}(r_1, r_2)$. -/
noncomputable def twoDiskOrbit (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  leftOpOrbit (twoDiskGroup n₁ n₂ r₁ r₂) x

/-- Definitional unfolding of `twoDiskOrbit`. -/
theorem twoDiskOrbit_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    twoDiskOrbit n₁ n₂ r₁ r₂ x = leftOpOrbit (twoDiskGroup n₁ n₂ r₁ r₂) x := by
  rfl

/-- Membership characterization for `twoDiskOrbit`. -/
@[simp, grind =]
theorem mem_twoDiskOrbit_iff {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ twoDiskOrbit n₁ n₂ r₁ r₂ x ↔
      ∃ g ∈ twoDiskGroup n₁ n₂ r₁ r₂, leftOpApply g x = y := by
  rfl

/-- Single-generator dynamical element $a^\alpha b^\beta \in GG_{n_1, n_2}(r_1, r_2)$. -/
noncomputable def singleGenElem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (α β : ℤ) :
    twoDiskGroup n₁ n₂ r₁ r₂ :=
  ⟨twoDiskLeftGen r₁ n₁ ^ α * twoDiskRightGen r₂ n₂ ^ β,
    Subgroup.mul_mem _
      (Subgroup.zpow_mem _ (twoDiskLeftGen_mem n₁ n₂ r₁ r₂) α)
      (Subgroup.zpow_mem _ (twoDiskRightGen_mem n₁ n₂ r₁ r₂) β)⟩

/-- Definitional unfolding of `singleGenElem`. -/
theorem singleGenElem_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (α β : ℤ) :
    singleGenElem n₁ n₂ r₁ r₂ α β =
      ⟨twoDiskLeftGen r₁ n₁ ^ α * twoDiskRightGen r₂ n₂ ^ β,
        Subgroup.mul_mem _
          (Subgroup.zpow_mem _ (twoDiskLeftGen_mem n₁ n₂ r₁ r₂) α)
          (Subgroup.zpow_mem _ (twoDiskRightGen_mem n₁ n₂ r₁ r₂) β)⟩ := by
  rfl

/-- Coercion of `singleGenElem n₁ n₂ r₁ r₂ α β` to `(Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ`.
-/
@[simp, grind =]
theorem coe_singleGenElem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (α β : ℤ) :
    (singleGenElem n₁ n₂ r₁ r₂ α β : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) =
      twoDiskLeftGen r₁ n₁ ^ α * twoDiskRightGen r₂ n₂ ^ β := by
  rfl

end TwoDiskSystems

end Papers.arxiv_2302_12950
