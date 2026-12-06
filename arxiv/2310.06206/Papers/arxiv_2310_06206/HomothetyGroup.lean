module

public import PaperLib.GroupTheory.Coset.Helly
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complex Homothety Groups, Coset Structure, and Circle Helly Bridges

This module develops the Section 2 homothety-group and coset infrastructure and the Section 3
Helly-type theorem bridges for Arocha–Bracho–Montejano,
*Complex homothetic sections and projections through a Helly type theorem for cosets of
$\mathbb{S}^1$* (`main.tex`), together with shared complex plane
and orthogonal decomposition lemmas and an explicit witness in `EuclideanSpace ℂ (Fin 3)`.

## Main declarations

- **Homothety subgroup $H(K)$ and closedness**:
  `homothetySubgroup`, `homothetySubgroup_def`, `mem_homothetySubgroup_iff`,
  `homothetySubgroup_empty`, `homothetySubgroup_singleton_zero`, `homothetySubgroup_smul_circle`,
  `homothetySubgroup_smul_unit_complex`, `homothetySubgroup_smul_real_pos`,
  `isClosed_homothetySubgroup`, `closedHomothetySubgroup`, `closedHomothetySubgroup_def`,
  `coe_closedHomothetySubgroup`.
- **Homothety coset $H(K_1, K_2)$ (Eq. (3))**:
  `homothetySet`, `homothetySet_def`, `mem_homothetySet_iff`, `homothetySet_self`,
  `homothetySet_empty_left`, `homothetySet_empty_right`, `homothetySet_smul_circle_left`,
  `homothetySet_smul_circle_right`, `homothetySet_smul_unit_complex`,
  `leftCoset_homothetySubgroup_eq`, `isMulCoset_homothetySet`, `isClosed_homothetySet`,
  `isMulCoset_and_isClosed_homothetySet`.
- **Subspace intersections (Eq. (1)), orthogonal projections (Eq. (2)), and line
  decompositions (Lemma 1)**:
  `homothetySubgroup_le_inter`, `homothetySet_subset_inter`, `smul_starProjection`,
  `homothetySubgroup_le_image_starProjection`, `homothetySubgroup_le_closure_image_starProjection`,
  `homothetySet_subset_image_starProjection`, `homothetySet_subset_closure_image_starProjection`,
  `homothetySubgroup_eq_iInter_lines`, `coe_homothetySubgroup_eq_iInter_lines`,
  `homothetySet_eq_iInter_lines`, `homothetySubgroup_eq_iInter_lines_euclidean`.
- **Section 3 Helly-type bridges**:
  `helly_series` (Lemma 2), `helly_three_circle` (Lemma 3),
  `helly_circle_cosets` and `helly_circle_cosets_iInter` (Theorem 2),
  `helly_int_cosets` (Theorem 4).
- **Shared complex plane and orthogonal line helpers**:
  `exists_finrank_eq_two_sup_lines`, `exists_finrank_eq_two_of_ne_zero`,
  `orthogonal_line_split_of_finrank_eq_two`.
- **Concrete witness in `EuclideanSpace ℂ (Fin 3)`**:
  `witnessICircle`, `witnessBasisVec`, `witnessSet₁`, `witnessSet₂`, `isClosed_witnessSet₁`,
  `isClosed_witnessSet₂`, `witnessICircle_smul_witnessSet₁`, `homothetySubgroup_witnessSet₁`,
  `homothetySet_witnessSet₁_witnessSet₂`, `witnessSet_homothetySet_nontrivial_closed_coset`.

## Source correspondence

- `main.tex`:
  - Section 2 (`H(K)`, lines 149–151): `homothetySubgroup`, `isClosed_homothetySubgroup`,
    `closedHomothetySubgroup`.
  - Eq. (1) (lines 153–155): `homothetySubgroup_le_inter`, `homothetySet_subset_inter`.
  - Eq. (2) (lines 156–162): `smul_starProjection`,
    `homothetySubgroup_le_image_starProjection`,
    `homothetySubgroup_le_closure_image_starProjection`,
    `homothetySet_subset_image_starProjection`, `homothetySet_subset_closure_image_starProjection`.
  - Eq. (3) (lines 164–171): `homothetySet`, `leftCoset_homothetySubgroup_eq`,
    `isMulCoset_homothetySet`, `isClosed_homothetySet`, `isMulCoset_and_isClosed_homothetySet`.
  - Lemma 1 (lines 173–181): `homothetySubgroup_eq_iInter_lines`,
    `coe_homothetySubgroup_eq_iInter_lines`, `homothetySet_eq_iInter_lines`,
    `homothetySubgroup_eq_iInter_lines_euclidean`.
  - Lemma 2 (lines 187–189): `helly_series`.
  - Lemma 3 (lines 203–204): `helly_three_circle`.
  - Theorem 2 (lines 125–127): `helly_circle_cosets`,
    `helly_circle_cosets_iInter`.
  - Theorem 4 (lines 237–239): `helly_int_cosets`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2310_06206

/-! ### Homothety subgroups and homothety cosets -/

section Algebraic

variable {V : Type*} [AddCommMonoid V] [Module ℂ V]

private lemma circle_smul_set_empty (z : Circle) : z • (∅ : Set V) = ∅ := by
  rw [Circle.smul_def, Set.smul_set_empty]

private lemma circle_smul_set_eq_empty_iff (z : Circle) {K : Set V} : z • K = ∅ ↔ K = ∅ := by
  rw [Circle.smul_def z K, Set.smul_set_eq_empty]

private lemma circle_smul_set_inter (z : Circle) (S T : Set V) :
    z • (S ∩ T) = z • S ∩ z • T := by
  simp only [Circle.smul_def]
  exact Set.smul_set_inter₀ z.coe_ne_zero

private lemma circle_mem_smul_set_iff (z : Circle) (x : V) (S : Set V) :
    x ∈ z • S ↔ z⁻¹ • x ∈ S := by
  simp only [Circle.smul_def, Circle.coe_inv]
  exact Set.mem_smul_set_iff_inv_smul_mem₀ z.coe_ne_zero S x

private lemma circle_smul_mem_smul_set (z : Circle) {x : V} {S : Set V} (hx : x ∈ S) :
    z • x ∈ z • S := by
  rw [Circle.smul_def]
  exact Set.smul_mem_smul_set hx

/-- The complex homothety subgroup `H(K) = {z ∈ Circle | z • K = K}` of a subset `K ⊆ V`. -/
def homothetySubgroup (K : Set V) : Subgroup Circle where
  carrier := {z : Circle | z • K = K}
  one_mem' := one_smul Circle K
  mul_mem' {a b} ha hb := by
    change (a * b) • K = K
    rw [mul_smul, hb, ha]
  inv_mem' {z} hz := by
    change z⁻¹ • K = K
    have hz' : z • K = K := hz
    calc z⁻¹ • K = z⁻¹ • (z • K) := by rw [hz']
      _ = K := inv_smul_smul z K

lemma homothetySubgroup_def (K : Set V) :
    (homothetySubgroup K : Set Circle) = {z : Circle | z • K = K} := by
  rfl

@[simp, grind =]
theorem mem_homothetySubgroup_iff {K : Set V} {z : Circle} :
    z ∈ homothetySubgroup K ↔ z • K = K := by
  rfl

@[simp]
theorem homothetySubgroup_empty : homothetySubgroup (∅ : Set V) = ⊤ := by
  ext z
  simp [circle_smul_set_empty]

@[simp]
theorem homothetySubgroup_singleton_zero : homothetySubgroup ({0} : Set V) = ⊤ := by
  ext z
  simp [Circle.smul_def]

private lemma smul_comm_circle_complex (z : Circle) (c : ℂ) (K : Set V) :
    z • (c • K) = c • (z • K) := by
  ext x
  simp only [Circle.smul_def, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨(z : ℂ) • y, ⟨y, hy, rfl⟩, (smul_comm (z : ℂ) c y).symm⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨c • y, ⟨y, hy, rfl⟩, smul_comm (z : ℂ) c y⟩

private lemma smul_set_eq_iff_of_ne_zero {c : ℂ} (hc : c ≠ 0) {A B : Set V} :
    c • A = c • B ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg (c • ·) h⟩
  simpa [inv_smul_smul₀ hc] using congrArg (c⁻¹ • ·) h

/-- Rotating a set by a fixed element of `Circle` preserves its homothety subgroup. -/
@[simp]
theorem homothetySubgroup_smul_circle (w : Circle) (K : Set V) :
    homothetySubgroup (w • K) = homothetySubgroup K := by
  ext z
  simp only [mem_homothetySubgroup_iff]
  rw [← mul_smul, mul_comm z w, mul_smul]
  exact ⟨fun h ↦ by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h, fun h ↦ congrArg (w • ·) h⟩

/-- Scaling a set by a nonzero complex number preserves its homothety subgroup. -/
theorem homothetySubgroup_smul_unit_complex {c : ℂ} (hc : c ≠ 0) (K : Set V) :
    homothetySubgroup (c • K) = homothetySubgroup K := by
  ext z
  simp only [mem_homothetySubgroup_iff, smul_comm_circle_complex]
  exact smul_set_eq_iff_of_ne_zero hc

/-- Scaling a set by a positive real number preserves its homothety subgroup. -/
theorem homothetySubgroup_smul_real_pos {r : ℝ} (hr : 0 < r) (K : Set V) :
    homothetySubgroup ((r : ℂ) • K) = homothetySubgroup K :=
  homothetySubgroup_smul_unit_complex (Complex.ofReal_ne_zero.mpr hr.ne') K

/-- The set `H(K₁, K₂) = {z ∈ Circle | z • K₁ = K₂}` of unit complex homotheties taking `K₁`
to `K₂`. -/
def homothetySet (K₁ K₂ : Set V) : Set Circle :=
  {z : Circle | z • K₁ = K₂}

lemma homothetySet_def (K₁ K₂ : Set V) :
    homothetySet K₁ K₂ = {z : Circle | z • K₁ = K₂} := by
  rfl

@[simp, grind =]
theorem mem_homothetySet_iff {K₁ K₂ : Set V} {z : Circle} :
    z ∈ homothetySet K₁ K₂ ↔ z • K₁ = K₂ := by
  rfl

@[simp]
theorem homothetySet_self (K : Set V) :
    homothetySet K K = (homothetySubgroup K : Set Circle) := by
  rfl

/-- If `K₂` is nonempty, no homothety maps `∅` onto `K₂`. -/
theorem homothetySet_empty_left {K₂ : Set V} (hK₂ : K₂.Nonempty) :
    homothetySet (∅ : Set V) K₂ = ∅ := by
  ext z
  simp [circle_smul_set_empty, hK₂.ne_empty.symm]

/-- If `K₁` is nonempty, no homothety maps `K₁` onto `∅`. -/
theorem homothetySet_empty_right {K₁ : Set V} (hK₁ : K₁.Nonempty) :
    homothetySet K₁ (∅ : Set V) = ∅ := by
  ext z
  simp [circle_smul_set_eq_empty_iff, hK₁.ne_empty]

/-- Translating the first set by `w : Circle` translates `homothetySet` on the left by `w⁻¹`. -/
@[simp]
theorem homothetySet_smul_circle_left (w : Circle) (K₁ K₂ : Set V) :
    homothetySet (w • K₁) K₂ = w⁻¹ • homothetySet K₁ K₂ := by
  ext z
  simp only [mem_homothetySet_iff, Set.mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul]
  rw [← mul_smul, mul_comm z w]

/-- Translating the second set by `w : Circle` translates `homothetySet` on the left by `w`. -/
@[simp]
theorem homothetySet_smul_circle_right (w : Circle) (K₁ K₂ : Set V) :
    homothetySet K₁ (w • K₂) = w • homothetySet K₁ K₂ := by
  ext z
  simp only [mem_homothetySet_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
  exact ⟨fun h ↦ by simpa [← mul_smul] using congrArg (w⁻¹ • ·) h,
    fun h ↦ by simpa [← mul_smul] using congrArg (w • ·) h⟩

/-- Simultaneously scaling `K₁` and `K₂` by a nonzero complex number preserves `homothetySet`. -/
theorem homothetySet_smul_unit_complex {c : ℂ} (hc : c ≠ 0) (K₁ K₂ : Set V) :
    homothetySet (c • K₁) (c • K₂) = homothetySet K₁ K₂ := by
  ext z
  simp only [mem_homothetySet_iff, smul_comm_circle_complex]
  exact smul_set_eq_iff_of_ne_zero hc

/-- Coset identity (Eq. (3)): if `z₀ ∈ homothetySet K₁ K₂`, then
`homothetySet K₁ K₂ = z₀ • homothetySubgroup K₁`. -/
theorem leftCoset_homothetySubgroup_eq {K₁ K₂ : Set V} {z₀ : Circle}
    (hz₀ : z₀ ∈ homothetySet K₁ K₂) :
    z₀ • (homothetySubgroup K₁ : Set Circle) = homothetySet K₁ K₂ := by
  ext z
  simp only [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    mem_homothetySubgroup_iff, mem_homothetySet_iff]
  rw [mem_homothetySet_iff] at hz₀
  constructor
  · intro hz
    calc z • K₁ = (z₀ * (z₀⁻¹ * z)) • K₁ := by simp
      _ = z₀ • ((z₀⁻¹ * z) • K₁) := mul_smul _ _ _
      _ = z₀ • K₁ := by rw [hz]
      _ = K₂ := hz₀
  · intro hz
    rw [mul_smul, hz, ← hz₀, inv_smul_smul]

/-- Whenever `homothetySet K₁ K₂` is nonempty, it is a coset in `Circle`. -/
theorem isMulCoset_homothetySet {K₁ K₂ : Set V} (hne : (homothetySet K₁ K₂).Nonempty) :
    Subgroup.IsMulCoset (homothetySet K₁ K₂) := by
  obtain ⟨z₀, hz₀⟩ := hne
  rw [← leftCoset_homothetySubgroup_eq hz₀]
  exact Subgroup.isMulCoset_leftCoset z₀ (homothetySubgroup K₁)

end Algebraic

section Topological

variable {V : Type*} [TopologicalSpace V] [AddCommMonoid V] [Module ℂ V] [ContinuousSMul ℂ V]

/-- If `K₁` and `K₂` are closed subsets of `V`, then `homothetySet K₁ K₂` is closed in `Circle`. -/
theorem isClosed_homothetySet {K₁ K₂ : Set V} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) :
    IsClosed (homothetySet K₁ K₂) := by
  have h_eq : homothetySet K₁ K₂ =
      (⋂ x ∈ K₁, {z : Circle | z • x ∈ K₂}) ∩ (⋂ x ∈ K₂, {z : Circle | z⁻¹ • x ∈ K₁}) := by
    ext z
    simp only [mem_homothetySet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [← hz]
        exact circle_smul_mem_smul_set z hx
      · rw [← hz] at hx
        exact (circle_mem_smul_set_iff z x K₁).mp hx
    · rintro ⟨h1, h2⟩
      refine Set.Subset.antisymm ?_ ?_
      · rw [Circle.smul_def]
        rintro _ ⟨x, hx, rfl⟩
        exact h1 x hx
      · intro x hx
        exact (circle_mem_smul_set_iff z x K₁).mpr (h2 x hx)
  rw [h_eq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      hK₂.preimage (continuous_id.smul continuous_const)
  · exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      hK₁.preimage (continuous_inv.smul continuous_const)

/-- If `K ⊆ V` is closed, then its homothety subgroup `homothetySubgroup K` is closed in
`Circle`. -/
theorem isClosed_homothetySubgroup {K : Set V} (hK : IsClosed K) :
    IsClosed (homothetySubgroup K : Set Circle) :=
  homothetySet_self K ▸ isClosed_homothetySet hK hK

/-- The homothety subgroup of a closed set `K ⊆ V`, bundled as a `ClosedSubgroup Circle`. -/
def closedHomothetySubgroup {K : Set V} (hK : IsClosed K) : ClosedSubgroup Circle where
  toSubgroup := homothetySubgroup K
  isClosed' := isClosed_homothetySubgroup hK

lemma closedHomothetySubgroup_def {K : Set V} (hK : IsClosed K) :
    closedHomothetySubgroup hK =
      ⟨homothetySubgroup K, isClosed_homothetySubgroup hK⟩ := by
  rfl

@[simp]
lemma coe_closedHomothetySubgroup {K : Set V} (hK : IsClosed K) :
    (closedHomothetySubgroup hK : Subgroup Circle) = homothetySubgroup K := by
  rfl

/-- If `K₁` and `K₂` are closed subsets and `homothetySet K₁ K₂` is nonempty, then
`homothetySet K₁ K₂` is a closed coset in `Circle`. -/
theorem isMulCoset_and_isClosed_homothetySet {K₁ K₂ : Set V} (hK₁ : IsClosed K₁)
    (hK₂ : IsClosed K₂) (hne : (homothetySet K₁ K₂).Nonempty) :
    Subgroup.IsMulCoset (homothetySet K₁ K₂) ∧ IsClosed (homothetySet K₁ K₂) :=
  ⟨isMulCoset_homothetySet hne, isClosed_homothetySet hK₁ hK₂⟩

end Topological

/-! ### Subspace sections, orthogonal projections, and complex lines -/

section SubspaceAndProjection

private lemma circle_smul_submodule {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (z : Circle) (Δ : Submodule ℂ V) : z • (Δ : Set V) = (Δ : Set V) := by
  ext x
  simp only [Circle.smul_def, Set.mem_smul_set, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact Δ.smul_mem (z : ℂ) hy
  · intro hx
    refine ⟨(z⁻¹ : Circle) • x, Δ.smul_mem (z⁻¹ : ℂ) hx, ?_⟩
    rw [← Circle.smul_def, smul_inv_smul]

/-- Two-set form of subspace section monotonicity (Eq. `(1)`): any homothety mapping `K₁` to `K₂`
maps `Δ ∩ K₁` to `Δ ∩ K₂`. -/
theorem homothetySet_subset_inter {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (Δ : Submodule ℂ V) (K₁ K₂ : Set V) :
    homothetySet K₁ K₂ ⊆ homothetySet ((Δ : Set V) ∩ K₁) ((Δ : Set V) ∩ K₂) := by
  intro z hz
  rw [mem_homothetySet_iff] at hz ⊢
  rw [circle_smul_set_inter, circle_smul_submodule, hz]

/-- Subspace section monotonicity (Eq. `(1)`): `H(K) ≤ H(Δ ∩ K)` for every complex subspace
`Δ`. -/
theorem homothetySubgroup_le_inter {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (Δ : Submodule ℂ V) (K : Set V) :
    homothetySubgroup K ≤ homothetySubgroup ((Δ : Set V) ∩ K) :=
  homothetySet_subset_inter Δ K K

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Complex linearity of orthogonal projection (Eq. (2)):
`z • Δ.starProjection x = Δ.starProjection (z • x)`. -/
theorem smul_starProjection (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection] (z : ℂ) (x : E) :
    z • Δ.starProjection x = Δ.starProjection (z • x) :=
  (Δ.starProjection.map_smul z x).symm

private lemma circle_smul_image_starProjection (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection]
    (z : Circle) (K : Set E) :
    z • (Δ.starProjection '' K) = Δ.starProjection '' (z • K) := by
  ext y
  simp only [Circle.smul_def, Set.mem_smul_set, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(z : ℂ) • x, ⟨x, hx, rfl⟩, (smul_starProjection Δ (z : ℂ) x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Δ.starProjection x, ⟨x, hx, rfl⟩, smul_starProjection Δ (z : ℂ) x⟩

/-- Orthogonal projection monotonicity for homothety sets (Eq. (2)):
`H(K₁, K₂) ⊆ H(π_Δ(K₁), π_Δ(K₂))`. -/
theorem homothetySet_subset_image_starProjection (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection]
    (K₁ K₂ : Set E) :
    homothetySet K₁ K₂ ⊆ homothetySet (Δ.starProjection '' K₁) (Δ.starProjection '' K₂) := by
  intro z hz
  rw [mem_homothetySet_iff] at hz ⊢
  rw [circle_smul_image_starProjection, hz]

/-- Orthogonal projection monotonicity for homothety subgroups (Eq. (2)):
`H(K) ≤ H(π_Δ(K))`. -/
theorem homothetySubgroup_le_image_starProjection (Δ : Submodule ℂ E) [Δ.HasOrthogonalProjection]
    (K : Set E) :
    homothetySubgroup K ≤ homothetySubgroup (Δ.starProjection '' K) :=
  homothetySet_subset_image_starProjection Δ K K

private lemma circle_closure_smul (z : Circle) (S : Set E) :
    closure (z • S) = z • closure S := by
  simp only [Circle.smul_def]
  exact closure_smul₀' z.coe_ne_zero S

/-- Closure-of-projection monotonicity for homothety sets (Eq. (2)):
`H(K₁, K₂) ⊆ H(closure (π_Δ(K₁)), closure (π_Δ(K₂)))`. -/
theorem homothetySet_subset_closure_image_starProjection (Δ : Submodule ℂ E)
    [Δ.HasOrthogonalProjection] (K₁ K₂ : Set E) :
    homothetySet K₁ K₂ ⊆
      homothetySet (closure (Δ.starProjection '' K₁)) (closure (Δ.starProjection '' K₂)) := by
  intro z hz
  have hz' := homothetySet_subset_image_starProjection Δ K₁ K₂ hz
  rw [mem_homothetySet_iff] at hz' ⊢
  rw [← circle_closure_smul, hz']

/-- Closure-of-projection monotonicity for homothety subgroups (Eq. (2)):
`H(K) ≤ H(closure (π_Δ(K)))`. -/
theorem homothetySubgroup_le_closure_image_starProjection (Δ : Submodule ℂ E)
    [Δ.HasOrthogonalProjection] (K : Set E) :
    homothetySubgroup K ≤ homothetySubgroup (closure (Δ.starProjection '' K)) :=
  homothetySet_subset_closure_image_starProjection Δ K K

end Projection

section Lines

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private lemma smul_mem_of_forall_line_homothety {z : Circle} {K₁ K₂ : Set V}
    (hz : ∀ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
      z ∈ homothetySet ((L : Set V) ∩ K₁) ((L : Set V) ∩ K₂))
    {x : V} (hx0 : x ≠ 0) (hx : x ∈ K₁) : z • x ∈ K₂ := by
  let L : Submodule ℂ V := ℂ ∙ x
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hx0
  have hxL : x ∈ (L : Set V) ∩ K₁ := ⟨Submodule.mem_span_singleton_self x, hx⟩
  have hzx := circle_smul_mem_smul_set z hxL
  rw [mem_homothetySet_iff.mp (hz ⟨L, hL⟩)] at hzx
  exact hzx.2

private lemma mem_smul_of_forall_line_homothety {z : Circle} {K₁ K₂ : Set V}
    (hz : ∀ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
      z ∈ homothetySet ((L : Set V) ∩ K₁) ((L : Set V) ∩ K₂))
    {y : V} (hy0 : y ≠ 0) (hy : y ∈ K₂) : y ∈ z • K₁ := by
  let L : Submodule ℂ V := ℂ ∙ y
  have hL : Module.finrank ℂ L = 1 := finrank_span_singleton hy0
  have hyL : y ∈ (L : Set V) ∩ K₂ := ⟨Submodule.mem_span_singleton_self y, hy⟩
  rw [← mem_homothetySet_iff.mp (hz ⟨L, hL⟩)] at hyL
  have hy' := (circle_mem_smul_set_iff z y ((L : Set V) ∩ K₁)).mp hyL
  exact (circle_mem_smul_set_iff z y K₁).mpr hy'.2

/-- Line-intersection characterization of `H(K)` (Lemma 1): a unit complex number
preserves `K` if and only if it preserves `L ∩ K` for every complex line `L`. -/
theorem homothetySubgroup_eq_iInter_lines (K : Set V) :
    homothetySubgroup K =
      ⨅ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
        homothetySubgroup ((L : Set V) ∩ K) := by
  refine le_antisymm (le_iInf fun L ↦ homothetySubgroup_le_inter L.1 K) ?_
  intro z hz
  rw [Subgroup.mem_iInf] at hz
  rw [mem_homothetySubgroup_iff]
  have hz' : ∀ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
      z ∈ homothetySet ((L : Set V) ∩ K) ((L : Set V) ∩ K) := hz
  refine Set.Subset.antisymm ?_ ?_
  · rw [Circle.smul_def]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simpa [hx0] using hx
    · exact smul_mem_of_forall_line_homothety hz' hx0 hx
  · intro y hy
    by_cases hy0 : y = 0
    · exact (circle_mem_smul_set_iff z y K).mpr (by simpa [hy0] using hy)
    · exact mem_smul_of_forall_line_homothety hz' hy0 hy

/-- Carrier-set form of `homothetySubgroup_eq_iInter_lines` (Lemma 1). -/
theorem coe_homothetySubgroup_eq_iInter_lines (K : Set V) :
    (homothetySubgroup K : Set Circle) =
      ⋂ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
        (homothetySubgroup ((L : Set V) ∩ K) : Set Circle) := by
  rw [homothetySubgroup_eq_iInter_lines K, Subgroup.coe_iInf]

/-- Two-set line-intersection characterization (Lemma 1): when `V` is nontrivial,
`H(K₁, K₂) = ⋂_L H(L ∩ K₁, L ∩ K₂)` over all complex lines `L`. -/
theorem homothetySet_eq_iInter_lines [Nontrivial V] (K₁ K₂ : Set V) :
    homothetySet K₁ K₂ =
      ⋂ L : {L : Submodule ℂ V // Module.finrank ℂ L = 1},
        homothetySet ((L : Set V) ∩ K₁) ((L : Set V) ∩ K₂) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun L ↦ homothetySet_subset_inter L.1 K₁ K₂) ?_
  intro z hz
  rw [Set.mem_iInter] at hz
  rw [mem_homothetySet_iff]
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let L₀ : {L : Submodule ℂ V // Module.finrank ℂ L = 1} :=
    ⟨ℂ ∙ v₀, finrank_span_singleton hv₀⟩
  have hzero_fwd : 0 ∈ K₁ → 0 ∈ K₂ := fun h0 ↦ by
    have h0L : (0 : V) ∈ (L₀.1 : Set V) ∩ K₁ := ⟨L₀.1.zero_mem, h0⟩
    have hz0 := circle_smul_mem_smul_set z h0L
    rw [mem_homothetySet_iff.mp (hz L₀), smul_zero] at hz0
    exact hz0.2
  have hzero_bwd : 0 ∈ K₂ → 0 ∈ K₁ := fun h0 ↦ by
    have h0L : (0 : V) ∈ (L₀.1 : Set V) ∩ K₂ := ⟨L₀.1.zero_mem, h0⟩
    rw [← mem_homothetySet_iff.mp (hz L₀)] at h0L
    have hinv := (circle_mem_smul_set_iff z 0 ((L₀.1 : Set V) ∩ K₁)).mp h0L
    rw [smul_zero] at hinv
    exact hinv.2
  refine Set.Subset.antisymm ?_ ?_
  · rw [Circle.smul_def]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · simpa [hx0] using hzero_fwd (hx0 ▸ hx)
    · exact smul_mem_of_forall_line_homothety hz hx0 hx
  · intro y hy
    by_cases hy0 : y = 0
    · exact (circle_mem_smul_set_iff z y K₁).mpr (by simpa [hy0] using hzero_bwd (hy0 ▸ hy))
    · exact mem_smul_of_forall_line_homothety hz hy0 hy

/-- Specialization of `homothetySubgroup_eq_iInter_lines` to `EuclideanSpace ℂ (Fin n)`. -/
theorem homothetySubgroup_eq_iInter_lines_euclidean {n : ℕ}
    (K : Set (EuclideanSpace ℂ (Fin n))) :
    homothetySubgroup K =
      ⨅ L : {L : Submodule ℂ (EuclideanSpace ℂ (Fin n)) // Module.finrank ℂ L = 1},
        homothetySubgroup ((L : Set (EuclideanSpace ℂ (Fin n))) ∩ K) :=
  homothetySubgroup_eq_iInter_lines K

end Lines

end SubspaceAndProjection

/-! ### Section 3 Helly-type theorem bridges -/

section HellyBridges

/-- Three-coset Bézout intersection lemma in `ℤ` (Lemma 2): for any `a, b : ℤ`,
`aℤ ∩ bℤ ∩ (a +ᵥ (b - a)ℤ)` is nonempty. -/
theorem helly_series (a b : ℤ) :
    ((AddSubgroup.zmultiples a : Set ℤ) ∩ (AddSubgroup.zmultiples b : Set ℤ) ∩
      (a +ᵥ (AddSubgroup.zmultiples (b - a) : Set ℤ))).Nonempty :=
  AddSubgroup.zmultiples_inter_vadd_zmultiples_nonempty a b

/-- Three-coset Helly lemma on `Circle` (Lemma 3): any three pairwise intersecting
cosets `A, B, C` of `Circle` with `A` and `B` closed have nonempty triple intersection. -/
theorem helly_three_circle {A B C : Set Circle}
    (hA : Subgroup.IsMulCoset A) (hAc : IsClosed A)
    (hB : Subgroup.IsMulCoset B) (hBc : IsClosed B)
    (hC : Subgroup.IsMulCoset C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty :=
  Circle.inter_inter_nonempty_of_isClosed_isMulCoset hA hAc hB hBc hC hAB hAC hBC

/-- Helly theorem for closed cosets of `Circle` (Theorem 2): any pairwise
intersecting family of closed cosets of `Circle` has nonempty total intersection. -/
theorem helly_circle_cosets {ℱ : Set (Set Circle)}
    (hℱ : ∀ S ∈ ℱ, Subgroup.IsMulCoset S ∧ IsClosed S)
    (hpair : ℱ.Pairwise fun S T ↦ (S ∩ T).Nonempty) : (⋂₀ ℱ).Nonempty :=
  Circle.sInter_nonempty_of_isClosed_isMulCoset hℱ hpair

/-- Indexed form of `helly_circle_cosets` (Theorem 2). -/
theorem helly_circle_cosets_iInter {ι : Type*} {C : ι → Set Circle}
    (hC : ∀ i, Subgroup.IsMulCoset (C i) ∧ IsClosed (C i))
    (hpair : Pairwise fun i j ↦ (C i ∩ C j).Nonempty) : (⋂ i, C i).Nonempty :=
  Circle.iInter_nonempty_of_isClosed_isMulCoset hC hpair

/-- Helly theorem for finite families of integer cosets (Theorem 4): any finite
pairwise intersecting family of additive cosets of `ℤ` has nonempty total intersection. -/
theorem helly_int_cosets {ℱ : Set (Set ℤ)} (hfin : ℱ.Finite)
    (hℱ : ∀ S ∈ ℱ, AddSubgroup.IsAddCoset S)
    (hpair : ℱ.Pairwise fun S T ↦ (S ∩ T).Nonempty) : (⋂₀ ℱ).Nonempty :=
  AddSubgroup.sInter_nonempty_of_finite_isAddCoset hfin hℱ hpair

end HellyBridges

/-! ### Shared complex plane and orthogonal line decomposition helpers -/

section ComplexPlaneHelpers

/-- Any two complex lines in a complex vector space of dimension at least `2` are contained in a
common `2`-dimensional complex subspace. -/
theorem exists_finrank_eq_two_sup_lines {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (hdim : 2 ≤ Module.finrank ℂ E) {L₁ L₂ : Submodule ℂ E}
    (hL₁ : Module.finrank ℂ L₁ = 1) (hL₂ : Module.finrank ℂ L₂ = 1) :
    ∃ Λ : Submodule ℂ E, Module.finrank ℂ Λ = 2 ∧ L₁ ≤ Λ ∧ L₂ ≤ Λ := by
  have hle : Module.finrank ℂ ↥(L₁ ⊔ L₂) ≤ 2 := by
    calc Module.finrank ℂ ↥(L₁ ⊔ L₂)
        ≤ Module.finrank ℂ L₁ + Module.finrank ℂ L₂ :=
          Submodule.finrank_add_le_finrank_add_finrank L₁ L₂
      _ = 2 := by rw [hL₁, hL₂]
  have hge : 1 ≤ Module.finrank ℂ ↥(L₁ ⊔ L₂) := by
    simpa [hL₁] using Submodule.finrank_mono (le_sup_left : L₁ ≤ L₁ ⊔ L₂)
  rcases eq_or_lt_of_le hle with h2 | hlt2
  · exact ⟨L₁ ⊔ L₂, h2, le_sup_left, le_sup_right⟩
  · have h1 : Module.finrank ℂ ↥(L₁ ⊔ L₂) = 1 := by omega
    have hltE : Module.finrank ℂ ↥(L₁ ⊔ L₂) < Module.finrank ℂ E := by omega
    obtain ⟨v, hv⟩ := Submodule.exists_of_finrank_lt (L₁ ⊔ L₂) hltE
    have hv_notMem : v ∉ L₁ ⊔ L₂ := by simpa using hv 1 one_ne_zero
    refine ⟨(L₁ ⊔ L₂) ⊔ ℂ ∙ v, ?_, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left⟩
    rw [Submodule.finrank_sup_span_singleton hv_notMem, h1]

/-- Any nonzero vector in a finite-dimensional complex vector space of dimension at least `2` lies
in a `2`-dimensional complex subspace. -/
theorem exists_finrank_eq_two_of_ne_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (hdim : 2 ≤ Module.finrank ℂ E) {x : E} (hx : x ≠ 0) :
    ∃ Λ : Submodule ℂ E, Module.finrank ℂ Λ = 2 ∧ x ∈ Λ := by
  have hline : Module.finrank ℂ (ℂ ∙ x) = 1 := finrank_span_singleton hx
  obtain ⟨Λ, hΛ, hle, _⟩ := exists_finrank_eq_two_sup_lines hdim hline hline
  exact ⟨Λ, hΛ, hle (Submodule.mem_span_singleton_self x)⟩

/-- Every `2`-dimensional complex subspace `Λ` of a finite-dimensional complex inner product space
splits into two orthogonal complex lines `L₁ ⊥ L₂` whose orthogonal projections determine
`Λ.starProjection x = 0`. -/
theorem orthogonal_line_split_of_finrank_eq_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {Λ : Submodule ℂ E}
    (hΛ : Module.finrank ℂ Λ = 2) :
    ∃ L₁ L₂ : Submodule ℂ E, Module.finrank ℂ L₁ = 1 ∧ Module.finrank ℂ L₂ = 1 ∧
      L₁ ≤ Λ ∧ L₂ ≤ Λ ∧ L₁ ⟂ L₂ ∧
      ∀ x : E, Λ.starProjection x = 0 ↔ L₁.starProjection x = 0 ∧ L₂.starProjection x = 0 := by
  have hne_bot : Λ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hΛ
    omega
  obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let L₁ : Submodule ℂ E := ℂ ∙ v₁
  have hL₁_dim : Module.finrank ℂ L₁ = 1 := finrank_span_singleton hv₁_ne
  have hL₁_le : L₁ ≤ Λ := (Submodule.span_singleton_le_iff_mem v₁ Λ).mpr hv₁_mem
  let L₂ : Submodule ℂ E := L₁ᗮ ⊓ Λ
  have hL₂_dim : Module.finrank ℂ L₂ = 1 :=
    Submodule.finrank_add_inf_finrank_orthogonal' hL₁_le (by rw [hL₁_dim, hΛ])
  have hL₂_le : L₂ ≤ Λ := inf_le_right
  have horth : L₁ ⟂ L₂ := (Submodule.isOrtho_iff_le.mpr (inf_le_left : L₂ ≤ L₁ᗮ)).symm
  have hsup : L₁ ⊔ L₂ = Λ := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hL₁_le
  refine ⟨L₁, L₂, hL₁_dim, hL₂_dim, hL₁_le, hL₂_le, horth, fun x ↦ ?_⟩
  have hker : ∀ U : Submodule ℂ E, U.starProjection x = 0 ↔ x ∈ Uᗮ := fun U ↦ by
    rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
  rw [hker Λ, ← hsup, ← Submodule.inf_orthogonal, Submodule.mem_inf, hker L₁, hker L₂]

end ComplexPlaneHelpers

/-! ### Non-vacuity witness in `EuclideanSpace ℂ (Fin 3)` -/

section Witness

/-- The imaginary unit `i` as an element of `Circle`. -/
def witnessICircle : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

@[simp]
lemma coe_witnessICircle : (witnessICircle : ℂ) = Complex.I := by
  rfl

/-- Standard basis vector `eᵢ` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def witnessBasisVec (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i (1 : ℂ)

@[simp]
lemma witnessBasisVec_apply (i j : Fin 3) :
    witnessBasisVec i j = if j = i then (1 : ℂ) else 0 := by
  simp [witnessBasisVec]

/-- Four-point symmetric non-degenerate closed subset of `EuclideanSpace ℂ (Fin 3)` spanning all
three coordinates, with homothety subgroup `{1, -1}`. -/
noncomputable def witnessSet₁ : Set (EuclideanSpace ℂ (Fin 3)) :=
  {witnessBasisVec 0, -witnessBasisVec 0,
    witnessBasisVec 1 + witnessBasisVec 2, -(witnessBasisVec 1 + witnessBasisVec 2)}

/-- Rotated copy `i • witnessSet₁` in `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def witnessSet₂ : Set (EuclideanSpace ℂ (Fin 3)) :=
  {(Complex.I : ℂ) • witnessBasisVec 0, (-Complex.I : ℂ) • witnessBasisVec 0,
    (Complex.I : ℂ) • (witnessBasisVec 1 + witnessBasisVec 2),
    (-Complex.I : ℂ) • (witnessBasisVec 1 + witnessBasisVec 2)}

/-- `witnessSet₁` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_witnessSet₁ : IsClosed witnessSet₁ :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).isClosed

/-- `witnessSet₂` is closed in `EuclideanSpace ℂ (Fin 3)`. -/
theorem isClosed_witnessSet₂ : IsClosed witnessSet₂ :=
  ((((Set.finite_singleton _).insert _).insert _).insert _).isClosed

/-- Rotating `witnessSet₁` by `witnessICircle` yields `witnessSet₂`. -/
theorem witnessICircle_smul_witnessSet₁ : witnessICircle • witnessSet₁ = witnessSet₂ := by
  ext x
  rw [Circle.smul_def, coe_witnessICircle]
  simp only [witnessSet₁, witnessSet₂, Set.mem_smul_set, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [smul_neg, neg_smul]))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (by rw [smul_neg, neg_smul])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨witnessBasisVec 0, Or.inl rfl, rfl⟩
    · exact ⟨-witnessBasisVec 0, Or.inr (Or.inl rfl), by rw [smul_neg, neg_smul]⟩
    · exact ⟨witnessBasisVec 1 + witnessBasisVec 2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
    · exact ⟨-(witnessBasisVec 1 + witnessBasisVec 2),
        Or.inr (Or.inr (Or.inr rfl)), by rw [smul_neg, neg_smul]⟩

private lemma neg_one_mem_homothetySubgroup_witnessSet₁ :
    (-1 : Circle) ∈ homothetySubgroup witnessSet₁ := by
  rw [mem_homothetySubgroup_iff, Circle.smul_def, Circle.coe_neg, Circle.coe_one]
  ext x
  simp only [witnessSet₁, Set.mem_smul_set, neg_one_smul, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg _)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (neg_neg _)))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨-witnessBasisVec 0, Or.inr (Or.inl rfl), neg_neg _⟩
    · exact ⟨witnessBasisVec 0, Or.inl rfl, rfl⟩
    · exact ⟨-(witnessBasisVec 1 + witnessBasisVec 2), Or.inr (Or.inr (Or.inr rfl)), neg_neg _⟩
    · exact ⟨witnessBasisVec 1 + witnessBasisVec 2, Or.inr (Or.inr (Or.inl rfl)), rfl⟩

/-- The homothety subgroup of `witnessSet₁` is the two-element group `Subgroup.zpowers (-1)`. -/
theorem homothetySubgroup_witnessSet₁ :
    homothetySubgroup witnessSet₁ = Subgroup.zpowers (-1 : Circle) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr neg_one_mem_homothetySubgroup_witnessSet₁)
  intro z hz
  rw [mem_homothetySubgroup_iff] at hz
  have hz_mem : z • witnessBasisVec 0 ∈ witnessSet₁ := by
    rw [← hz]
    exact circle_smul_mem_smul_set z (by simp [witnessSet₁])
  have hsub : z = 1 ∨ z = -1 := by
    simp only [witnessSet₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_mem
    rcases hz_mem with h | h | h | h
    · left
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
      simpa [Circle.smul_def, Circle.ext_iff] using hc
    · right
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) h
      simpa [Circle.smul_def, Circle.ext_iff] using hc
    · exfalso
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h
      simp [Circle.smul_def] at hc
    · exfalso
      have hc := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) h
      simp [Circle.smul_def] at hc
  rcases hsub with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers (-1 : Circle)

/-- The homothety set `homothetySet witnessSet₁ witnessSet₂` equals the nontrivial coset
`witnessICircle • Subgroup.zpowers (-1 : Circle)`. -/
theorem homothetySet_witnessSet₁_witnessSet₂ :
    homothetySet witnessSet₁ witnessSet₂ =
      witnessICircle • (Subgroup.zpowers (-1 : Circle) : Set Circle) := by
  rw [← leftCoset_homothetySubgroup_eq (mem_homothetySet_iff.mpr witnessICircle_smul_witnessSet₁),
    homothetySubgroup_witnessSet₁]

/-- Concrete witness in `EuclideanSpace ℂ (Fin 3)`: `homothetySet witnessSet₁
witnessSet₂` is a nonempty, nontrivial, proper closed coset of `Circle` (`≠ ⊤` and not a
subgroup), and `homothetySubgroup witnessSet₁` is a proper nontrivial closed subgroup. -/
theorem witnessSet_homothetySet_nontrivial_closed_coset :
    (homothetySet witnessSet₁ witnessSet₂).Nonempty ∧
      Subgroup.IsMulCoset (homothetySet witnessSet₁ witnessSet₂) ∧
      IsClosed (homothetySet witnessSet₁ witnessSet₂) ∧
      (1 : Circle) ∉ homothetySet witnessSet₁ witnessSet₂ ∧
      homothetySet witnessSet₁ witnessSet₂ ≠ Set.univ ∧
      homothetySubgroup witnessSet₁ ≠ ⊥ ∧
      homothetySubgroup witnessSet₁ ≠ ⊤ := by
  have h1_notMem : (1 : Circle) ∉ homothetySet witnessSet₁ witnessSet₂ := by
    rw [homothetySet_witnessSet₁_witnessSet₂, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
      mul_one, SetLike.mem_coe, Subgroup.mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have hk_coe : ((-1 : ℂ) ^ k) = -Complex.I := by
      have hk_val := congrArg (fun z : Circle ↦ (z : ℂ)) hk
      simpa using hk_val
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, zpow_mul, zpow_two] at hk_coe
      norm_num at hk_coe
      have him := congrArg Complex.im hk_coe
      norm_num at him
    · rw [zpow_add₀ (by norm_num), zpow_mul, zpow_two, zpow_one] at hk_coe
      norm_num at hk_coe
      have him := congrArg Complex.im hk_coe
      norm_num at him
  have hne_sub_bot : homothetySubgroup witnessSet₁ ≠ ⊥ := by
    intro hbot
    have hmem := neg_one_mem_homothetySubgroup_witnessSet₁
    rw [hbot, Subgroup.mem_bot] at hmem
    exact Circle.neg_ne_self (1 : Circle) hmem
  have hne_sub_top : homothetySubgroup witnessSet₁ ≠ ⊤ := by
    intro htop
    have hI : witnessICircle ∈ homothetySubgroup witnessSet₁ := htop ▸ Subgroup.mem_top _
    rw [mem_homothetySubgroup_iff, witnessICircle_smul_witnessSet₁] at hI
    have h1_mem : (1 : Circle) ∈ homothetySet witnessSet₁ witnessSet₂ := by
      rw [mem_homothetySet_iff, one_smul, hI]
    exact h1_notMem h1_mem
  refine ⟨⟨witnessICircle, mem_homothetySet_iff.mpr witnessICircle_smul_witnessSet₁⟩,
    isMulCoset_homothetySet ⟨witnessICircle,
      mem_homothetySet_iff.mpr witnessICircle_smul_witnessSet₁⟩,
    isClosed_homothetySet isClosed_witnessSet₁ isClosed_witnessSet₂, h1_notMem,
    fun huniv ↦ h1_notMem (huniv.symm ▸ Set.mem_univ _), hne_sub_bot, hne_sub_top⟩

end Witness

end Papers.arxiv_2310_06206
