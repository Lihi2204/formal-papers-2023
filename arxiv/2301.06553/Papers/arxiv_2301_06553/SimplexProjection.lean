module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Weiner, "Realization of an arbitrary
   structure of perfect distinguishability of states in general probability theory",
   arXiv:2301.06553 (v1), https://arxiv.org/abs/2301.06553v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.Set
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Topology.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Order.Compact

/-!
# The Simplex and the Affine Hyperplane Embedding It

Formalization of Section 2.1 of Mihály Weiner, *"Realization of an arbitrary structure of perfect
distinguishability of states in general probability theory"* (`arXiv:2301.06553v1`).

## Main declarations

- **Unit-sum hyperplane**: `unitSumHyperplane`, `unitSumHyperplane_def`,
  `mem_unitSumHyperplane_iff`, `convex_unitSumHyperplane`, `unitSumAffineSubspace`,
  `coe_unitSumAffineSubspace`, `instNonemptyUnitSumAffineSubspace`.
- **Standard simplex in coordinate space**: `simplexSet`, `simplexSet_def`, `mem_simplexSet_iff`,
  `simplexSet_subset_unitSumHyperplane`, `convex_simplexSet`, `isClosed_simplexSet`,
  `isCompact_simplexSet`, `single_mem_simplexSet`, `convexHull_range_single_eq_simplexSet`.
- **Equivalence with `Convexity.StdSimplex`**: `instConvexSpaceSimplexSet`,
  `stdSimplexEquivSimplexSet`, `stdSimplexEquivSimplexSet_apply_coe`,
  `stdSimplexEquivSimplexSet_symm_weights_apply`, `stdSimplexEquivSimplexSet_single`,
  `isAffineMap_stdSimplexEquivSimplexSet`, `isAffineMap_stdSimplexEquivSimplexSet_symm`.
- **Subset simplex projection**: `subsetSimplexProj`, `subsetSimplexProj_apply`,
  `sum_subsetSimplexProj`, `subsetSimplexProj_mem_unitSumHyperplane`,
  `subsetSimplexProj_mem_simplexSet`, `image_subsetSimplexProj_simplexSet`,
  `subsetSimplexProj_single_of_mem`, `isAffineMap_stdSimplexSubsetProj`, `stdSimplexSubsetProj`,
  `stdSimplexSubsetProj_weights_apply`, `stdSimplexSubsetProj_single`.
- **Coordinate orthogonal projection and Euclidean characterization**: `orthoSimplexProj`,
  `orthoSimplexProj_apply`, `sum_orthoSimplexProj`, `orthoSimplexProj_mem_unitSumHyperplane`,
  `orthoSimplexProj_mem_simplexSet`, `image_orthoSimplexProj_simplexSet`,
  `orthoSimplexProj_single`, `zeroPadEmbedding`, `zeroPadEmbedding_apply`,
  `zeroPadEmbedding_castLE`, `zeroPadEmbedding_injective`, `sum_zeroPadEmbedding`,
  `zeroPadEmbedding_mem_unitSumHyperplane`, `zeroPadEmbedding_mem_simplexSet`,
  `orthoSimplexProj_zeroPadEmbedding`, `inner_sub_zeroPad_orthoSimplexProj_eq_zero`,
  `orthoSimplexProj_eq_iff_orthogonal`.
-/

public noncomputable section

namespace Papers.arxiv_2301_06553

/-! ### Unit-sum hyperplane and affine subspace -/

/-- The affine hyperplane of real tuples indexed by `ι` whose coordinates sum to `1`. -/
@[expose]
def unitSumHyperplane (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { t | ∑ i, t i = 1 }

/-- Definitional equation for `unitSumHyperplane`. -/
theorem unitSumHyperplane_def (ι : Type*) [Fintype ι] :
    unitSumHyperplane ι = { t | ∑ i, t i = 1 } :=
  rfl

/-- Membership characterization for `unitSumHyperplane`. -/
@[simp]
theorem mem_unitSumHyperplane_iff {ι : Type*} [Fintype ι] (t : ι → ℝ) :
    t ∈ unitSumHyperplane ι ↔ ∑ i, t i = 1 :=
  Iff.rfl

/-- `unitSumHyperplane ι` is a convex subset of `ι → ℝ`. -/
theorem convex_unitSumHyperplane (ι : Type*) [Fintype ι] :
    Convexity.IsConvexSet ℝ (unitSumHyperplane ι) := by
  refine Convexity.IsConvexSet.of_convexCombPair_mem fun a b _ _ hab x hx y hy ↦ ?_
  rw [Convexity.convexCombPair_eq_sum, mem_unitSumHyperplane_iff]
  rw [mem_unitSumHyperplane_iff] at hx hy
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy, hab]

/-- The unit-sum hyperplane bundled as an `AffineSubspace ℝ (ι → ℝ)`. -/
@[expose]
def unitSumAffineSubspace (ι : Type*) [Fintype ι] : AffineSubspace ℝ (ι → ℝ) where
  carrier := unitSumHyperplane ι
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [mem_unitSumHyperplane_iff] at hp₁ hp₂ hp₃ ⊢
    simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp₁, hp₂, hp₃]

/-- Coercion of `unitSumAffineSubspace ι` to `Set (ι → ℝ)` is `unitSumHyperplane ι`. -/
@[simp]
theorem coe_unitSumAffineSubspace (ι : Type*) [Fintype ι] :
    (unitSumAffineSubspace ι : Set (ι → ℝ)) = unitSumHyperplane ι :=
  rfl

/-- `unitSumAffineSubspace ι` is nonempty whenever `ι` is nonempty. -/
instance instNonemptyUnitSumAffineSubspace (ι : Type*) [Fintype ι] [Nonempty ι] :
    Nonempty (unitSumAffineSubspace ι) := by
  refine ⟨⟨fun _ ↦ (Fintype.card ι : ℝ)⁻¹, ?_⟩⟩
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← SetLike.mem_coe, coe_unitSumAffineSubspace, mem_unitSumHyperplane_iff, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

/-! ### Standard simplex set in coordinate space -/

/-- The standard simplex in `ι → ℝ`: tuples with nonnegative coordinates summing to `1`. -/
@[expose]
def simplexSet (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 }

/-- Definitional equation for `simplexSet`. -/
theorem simplexSet_def (ι : Type*) [Fintype ι] :
    simplexSet ι = { p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 } :=
  rfl

/-- Membership characterization for `simplexSet`. -/
@[simp]
theorem mem_simplexSet_iff {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    p ∈ simplexSet ι ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 :=
  Iff.rfl

/-- Every point of `simplexSet ι` lies in `unitSumHyperplane ι`. -/
theorem simplexSet_subset_unitSumHyperplane (ι : Type*) [Fintype ι] :
    simplexSet ι ⊆ unitSumHyperplane ι :=
  fun _ hp ↦ hp.2

/-- `simplexSet ι` is a convex subset of `ι → ℝ`. -/
theorem convex_simplexSet (ι : Type*) [Fintype ι] :
    Convexity.IsConvexSet ℝ (simplexSet ι) := by
  refine Convexity.IsConvexSet.of_convexCombPair_mem fun a b ha hb hab x hx y hy ↦ ?_
  rw [Convexity.convexCombPair_eq_sum, mem_simplexSet_iff]
  rw [mem_simplexSet_iff] at hx hy
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]

/-- `simplexSet ι` is closed in `ι → ℝ`. -/
theorem isClosed_simplexSet (ι : Type*) [Fintype ι] :
    IsClosed (simplexSet ι) := by
  have heq : simplexSet ι =
      (⋂ i : ι, { p : ι → ℝ | 0 ≤ p i }) ∩ { p : ι → ℝ | ∑ i, p i = 1 } := by
    ext p
    simp [mem_simplexSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_eq (by fun_prop) continuous_const)

/-- `simplexSet ι` is compact in `ι → ℝ`. -/
theorem isCompact_simplexSet (ι : Type*) [Fintype ι] :
    IsCompact (simplexSet ι) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1))
    (isClosed_simplexSet ι) fun p hp ↦ ⟨hp.1, fun i ↦ ?_⟩
  have hle : p i ≤ 1 := hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
  exact hle

/-- Every standard basis vector `Pi.single i 1` belongs to `simplexSet ι`. -/
theorem single_mem_simplexSet {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ simplexSet ι := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

/-- `simplexSet ι` is the convex hull of the standard basis vectors `Pi.single i 1`. -/
theorem convexHull_range_single_eq_simplexSet (ι : Type*) [Fintype ι] [DecidableEq ι] :
    convexHull ℝ (Set.range fun i : ι ↦ Pi.single i (1 : ℝ)) = simplexSet ι := by
  have hconv : Convex ℝ (simplexSet ι) := by
    intro x hx y hy a b ha hb hab
    simpa [Convexity.convexCombPair_eq_sum] using
      (convex_simplexSet ι).convexCombPair_mem hx hy ha hb hab
  refine Set.Subset.antisymm (convexHull_min ?_ hconv) ?_
  · rintro _ ⟨i, rfl⟩
    exact single_mem_simplexSet i
  · intro p hp
    have hsum : ∑ i : ι, p i • Pi.single i (1 : ℝ) = p := by
      ext j
      simp [Pi.single_apply]
    rw [← hsum]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp.1 i) hp.2
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

/-! ### Equivalence with `Convexity.StdSimplex` -/

/-- Canonical convex space structure on `simplexSet ι` inherited from `ι → ℝ`. -/
instance instConvexSpaceSimplexSet (ι : Type*) [Fintype ι] :
    Convexity.ConvexSpace ℝ (simplexSet ι) :=
  Convexity.ConvexSpace.subtype (simplexSet ι) (convex_simplexSet ι)

/-- Canonical equivalence between Mathlib's `Convexity.StdSimplex ℝ ι` and `simplexSet ι`. -/
@[expose]
def stdSimplexEquivSimplexSet (ι : Type*) [Fintype ι] :
    Convexity.StdSimplex ℝ ι ≃ simplexSet ι where
  toFun w := ⟨⇑w.weights, by exact ⟨w.weights_nonneg, w.total_of_fintype⟩⟩
  invFun p :=
    { weights := Finsupp.equivFunOnFinite.symm p.1
      nonneg := by intro i; simpa using p.2.1 i
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simpa using p.2.2 }
  left_inv w := by
    ext i
    simp
  right_inv p := by
    ext i
    simp

/-- Coercion of `stdSimplexEquivSimplexSet ι w` to `ι → ℝ` is `⇑w.weights`. -/
@[simp]
theorem stdSimplexEquivSimplexSet_apply_coe {ι : Type*} [Fintype ι]
    (w : Convexity.StdSimplex ℝ ι) :
    ((stdSimplexEquivSimplexSet ι w : simplexSet ι) : ι → ℝ) = ⇑w.weights :=
  rfl

/-- Coordinate evaluation of `(stdSimplexEquivSimplexSet ι).symm p`. -/
@[simp]
theorem stdSimplexEquivSimplexSet_symm_weights_apply {ι : Type*} [Fintype ι]
    (p : simplexSet ι) (i : ι) :
    ((stdSimplexEquivSimplexSet ι).symm p).weights i = (p : ι → ℝ) i := by
  simp [stdSimplexEquivSimplexSet]

/-- `stdSimplexEquivSimplexSet ι` maps the vertex `.single i` to `Pi.single i 1`. -/
@[simp]
theorem stdSimplexEquivSimplexSet_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    stdSimplexEquivSimplexSet ι (.single i) =
      ⟨Pi.single i (1 : ℝ), single_mem_simplexSet i⟩ := by
  ext j
  simp [Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- `stdSimplexEquivSimplexSet ι` is an affine map of convex spaces. -/
@[fun_prop]
theorem isAffineMap_stdSimplexEquivSimplexSet (ι : Type*) [Fintype ι] :
    Convexity.IsAffineMap ℝ (stdSimplexEquivSimplexSet ι) := by
  refine ⟨fun w ↦ ?_⟩
  ext i
  rw [stdSimplexEquivSimplexSet_apply_coe, Convexity.StdSimplex.weights_sConvexComb,
    Convexity.subtypeVal_sConvexComb, Convexity.iConvexComb_map, Convexity.iConvexComb_eq_sum]
  simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul, stdSimplexEquivSimplexSet_apply_coe]

/-- `(stdSimplexEquivSimplexSet ι).symm` is an affine map of convex spaces. -/
@[fun_prop]
theorem isAffineMap_stdSimplexEquivSimplexSet_symm (ι : Type*) [Fintype ι] :
    Convexity.IsAffineMap ℝ (stdSimplexEquivSimplexSet ι).symm := by
  refine ⟨fun w ↦ ?_⟩
  apply (stdSimplexEquivSimplexSet ι).injective
  rw [Equiv.apply_symm_apply, (isAffineMap_stdSimplexEquivSimplexSet ι).map_sConvexComb,
    Convexity.StdSimplex.map_map]
  have hid : (fun x ↦ stdSimplexEquivSimplexSet ι ((stdSimplexEquivSimplexSet ι).symm x)) = id :=
    funext (Equiv.apply_symm_apply _)
  rw [hid, Convexity.StdSimplex.map_id]

/-! ### Subset simplex projection -/

/-- Orthogonal projection from `ι → ℝ` onto `H → ℝ` distributing the mass outside `H`
uniformly across the coordinates in `H`. -/
@[expose]
def subsetSimplexProj {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Finset ι) :
    (ι → ℝ) →ₗ[ℝ] (H → ℝ) where
  toFun t i := t i.1 + (∑ b ∈ Finset.univ.filter (· ∉ H), t b) / (H.card : ℝ)
  map_add' t₁ t₂ := by
    ext i
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c t := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]
    ring

/-- Coordinate formula for `subsetSimplexProj H t`. -/
@[simp]
theorem subsetSimplexProj_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (t : ι → ℝ) (i : H) :
    subsetSimplexProj H t i =
      t i.1 + (∑ b ∈ Finset.univ.filter (· ∉ H), t b) / (H.card : ℝ) :=
  rfl

/-- For nonempty `H`, `subsetSimplexProj H` preserves the sum of coordinates. -/
theorem sum_subsetSimplexProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) (t : ι → ℝ) :
    ∑ i : H, subsetSimplexProj H t i = ∑ j : ι, t j := by
  have hcard : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_ne_zero
  simp only [subsetSimplexProj_apply, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard]
  have hHsum : ∑ i : H, t i.1 = ∑ a ∈ Finset.univ.filter (· ∈ H), t a := by
    rw [Finset.univ_eq_attach, Finset.sum_attach H t, Finset.sum_filter]
    simp [Finset.sum_ite_mem]
  rw [hHsum, Finset.sum_filter_add_sum_filter_not]

/-- For nonempty `H`, `subsetSimplexProj H` maps `unitSumHyperplane ι` into
`unitSumHyperplane H`. -/
theorem subsetSimplexProj_mem_unitSumHyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) {t : ι → ℝ} (ht : t ∈ unitSumHyperplane ι) :
    subsetSimplexProj H t ∈ unitSumHyperplane H := by
  rw [mem_unitSumHyperplane_iff, sum_subsetSimplexProj H hH]
  exact ht

/-- For nonempty `H`, `subsetSimplexProj H` maps `simplexSet ι` into `simplexSet H`. -/
theorem subsetSimplexProj_mem_simplexSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) {p : ι → ℝ} (hp : p ∈ simplexSet ι) :
    subsetSimplexProj H p ∈ simplexSet H := by
  refine ⟨fun i ↦ ?_, subsetSimplexProj_mem_unitSumHyperplane H hH hp.2⟩
  rw [subsetSimplexProj_apply]
  have hsum : 0 ≤ ∑ b ∈ Finset.univ.filter (· ∉ H), p b :=
    Finset.sum_nonneg fun b _ ↦ hp.1 b
  exact add_nonneg (hp.1 i.1) (div_nonneg hsum (Nat.cast_nonneg _))

/-- For nonempty `H`, the image of `simplexSet ι` under `subsetSimplexProj H` is `simplexSet H`. -/
theorem image_subsetSimplexProj_simplexSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) :
    subsetSimplexProj H '' simplexSet ι = simplexSet H := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun p hp ↦ subsetSimplexProj_mem_simplexSet H hH hp) ?_
  intro q hq
  let p : ι → ℝ := fun j ↦ if hj : j ∈ H then q ⟨j, hj⟩ else 0
  have hp_mem : p ∈ simplexSet ι := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · dsimp [p]
      split_ifs with hj
      · exact hq.1 ⟨j, hj⟩
      · exact le_rfl
    · have h1 : (∑ j : ι, p j) = ∑ i : H, q i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ H)]
        have hzero : ∑ j ∈ Finset.univ.filter (· ∉ H), p j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp [p, (Finset.mem_filter.mp hj).2]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
          (fun i _ ↦ ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
          fun j hj ↦ ?_
        simp [p, (Finset.mem_filter.mp hj).2]
      rw [h1]
      exact hq.2
  refine ⟨p, hp_mem, ?_⟩
  ext i
  have hzero : ∑ b ∈ Finset.univ.filter (· ∉ H), p b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp [p, (Finset.mem_filter.mp hb).2]
  simp [subsetSimplexProj_apply, p, i.2, hzero]

/-- For `i ∈ H`, `subsetSimplexProj H` sends the vertex `Pi.single i 1` to
`Pi.single ⟨i, hi⟩ 1`. -/
@[simp]
theorem subsetSimplexProj_single_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) {i : ι} (hi : i ∈ H) :
    subsetSimplexProj H (Pi.single i (1 : ℝ)) = Pi.single (⟨i, hi⟩ : H) (1 : ℝ) := by
  ext k
  simp only [subsetSimplexProj_apply]
  have hzero : ∑ b ∈ Finset.univ.filter (· ∉ H), Pi.single i (1 : ℝ) b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    refine Pi.single_eq_of_ne (fun h ↦ ?_) 1
    subst h
    exact (Finset.mem_filter.mp hb).2 hi
  rw [hzero, zero_div, add_zero]
  simp [Pi.single_apply, Subtype.ext_iff]

/-- The map induced by `subsetSimplexProj H` on `Convexity.StdSimplex ℝ ι` preserves convex
combinations. -/
theorem isAffineMap_stdSimplexSubsetProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) :
    Convexity.IsAffineMap ℝ (fun w : Convexity.StdSimplex ℝ ι ↦
      (stdSimplexEquivSimplexSet H).symm
        ⟨subsetSimplexProj H ⇑w.weights,
          subsetSimplexProj_mem_simplexSet H hH ⟨w.weights_nonneg, w.total_of_fintype⟩⟩) := by
  refine ⟨fun σ ↦ ?_⟩
  ext i
  have hvec : (⇑σ.sConvexComb.weights : ι → ℝ) =
      σ.weights.sum (fun d r ↦ r • (⇑d.weights : ι → ℝ)) := by
    ext j
    simp only [Convexity.StdSimplex.weights_sConvexComb, Finsupp.sum, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hL : (subsetSimplexProj H ⇑σ.sConvexComb.weights) i =
      σ.weights.sum (fun d r ↦ r * subsetSimplexProj H ⇑d.weights i) := by
    rw [hvec, map_finsuppSum]
    simp only [Finsupp.sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  have hR : ((σ.map fun w : Convexity.StdSimplex ℝ ι ↦ (stdSimplexEquivSimplexSet H).symm
        ⟨subsetSimplexProj H ⇑w.weights,
          subsetSimplexProj_mem_simplexSet H hH
            ⟨w.weights_nonneg, w.total_of_fintype⟩⟩).sConvexComb).weights i =
      σ.weights.sum (fun d r ↦ r * subsetSimplexProj H ⇑d.weights i) := by
    rw [Convexity.StdSimplex.weights_sConvexComb, Convexity.StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (by simp) fun _ _ _ ↦ by simp [add_smul]]
    simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, stdSimplexEquivSimplexSet_symm_weights_apply]
  simp only [stdSimplexEquivSimplexSet_symm_weights_apply]
  exact hL.trans hR.symm

/-- Bundled affine map `Convexity.StdSimplex ℝ ι → Convexity.StdSimplex ℝ H` induced by
`subsetSimplexProj H` for nonempty `H`. -/
@[expose]
def stdSimplexSubsetProj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) :
    Convexity.ConvexSpace.AffineMap ℝ (Convexity.StdSimplex ℝ ι) (Convexity.StdSimplex ℝ H) where
  toFun w :=
    (stdSimplexEquivSimplexSet H).symm
      ⟨subsetSimplexProj H ⇑w.weights,
        subsetSimplexProj_mem_simplexSet H hH ⟨w.weights_nonneg, w.total_of_fintype⟩⟩
  isAffineMap_toFun := isAffineMap_stdSimplexSubsetProj H hH

/-- Coordinate evaluation of the weights of `stdSimplexSubsetProj H hH w`. -/
@[simp]
theorem stdSimplexSubsetProj_weights_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) (w : Convexity.StdSimplex ℝ ι) (i : H) :
    (stdSimplexSubsetProj H hH w).weights i =
      w.weights i.1 + (∑ b ∈ Finset.univ.filter (· ∉ H), w.weights b) / (H.card : ℝ) :=
  rfl

/-- For `i ∈ H`, `stdSimplexSubsetProj H hH` maps `.single i` to `.single ⟨i, hi⟩`. -/
@[simp]
theorem stdSimplexSubsetProj_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (hH : H.Nonempty) {i : ι} (hi : i ∈ H) :
    stdSimplexSubsetProj H hH (.single i) = .single ⟨i, hi⟩ := by
  ext k
  simp only [stdSimplexSubsetProj_weights_apply, Convexity.StdSimplex.weights_single]
  have hzero : ∑ b ∈ Finset.univ.filter (· ∉ H), (Finsupp.single i (1 : ℝ)) b = 0 :=
    Finset.sum_eq_zero fun b hb ↦
      Finsupp.single_eq_of_ne (fun h ↦ (Finset.mem_filter.mp hb).2 (h ▸ hi))
  rw [hzero, zero_div, add_zero]
  simp [Finsupp.single_apply, Subtype.ext_iff, eq_comm]

/-! ### Coordinate orthogonal projection and Euclidean characterization -/

/-- Orthogonal projection `(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)` for `m ≤ n`, adding the average of the
tail coordinates `m, ..., n - 1` to each of the first `m` coordinates. -/
@[expose]
def orthoSimplexProj (n m : ℕ) (hm : m ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun t i :=
    t (Fin.castLE hm i) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1), t b) / (m : ℝ)
  map_add' t₁ t₂ := by
    ext i
    simp only [Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c t := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum, mul_div_assoc]
    ring

/-- Coordinate formula for `orthoSimplexProj n m hm t`. -/
@[simp]
theorem orthoSimplexProj_apply (n m : ℕ) (hm : m ≤ n) (t : Fin n → ℝ) (i : Fin m) :
    orthoSimplexProj n m hm t i =
      t (Fin.castLE hm i) +
        (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1), t b) / (m : ℝ) :=
  rfl

private theorem orthoSimplexProj_eq_subsetSimplexProj (n m : ℕ) (hm : m ≤ n)
    (t : Fin n → ℝ) (i : Fin m) :
    orthoSimplexProj n m hm t i =
      subsetSimplexProj (Finset.univ.map (Fin.castLEEmb hm)) t
        ⟨Fin.castLE hm i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩ := by
  have hfilt : Finset.univ.filter (· ∉ Finset.univ.map (Fin.castLEEmb hm)) =
      Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_map, Fin.castLEEmb_apply, true_and,
      not_exists]
    constructor
    · intro hb
      by_contra hlt
      exact hb ⟨b.1, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
    · intro hb x hxb
      subst hxb
      exact Nat.not_lt.mpr hb x.2
  rw [orthoSimplexProj_apply, subsetSimplexProj_apply, hfilt]
  simp

/-- For `0 < m`, `orthoSimplexProj n m hm` preserves the sum of coordinates. -/
theorem sum_orthoSimplexProj (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m) (t : Fin n → ℝ) :
    ∑ i : Fin m, orthoSimplexProj n m hm t i = ∑ j : Fin n, t j := by
  let H : Finset (Fin n) := Finset.univ.map (Fin.castLEEmb hm)
  have hH : H.Nonempty := ⟨Fin.castLE hm ⟨0, hm0⟩, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩
  have hsum : ∑ i : Fin m, orthoSimplexProj n m hm t i = ∑ k : H, subsetSimplexProj H t k := by
    refine Fintype.sum_bijective (fun i : Fin m ↦
      (⟨Fin.castLE hm i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩ : H)) ?_ _ _
      (orthoSimplexProj_eq_subsetSimplexProj n m hm t)
    refine ⟨fun i₁ i₂ h ↦ Fin.ext (Fin.mk.inj (Subtype.ext_iff.mp h)), fun ⟨j, hj⟩ ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact ⟨i, rfl⟩
  rw [hsum, sum_subsetSimplexProj H hH]

/-- For `0 < m`, `orthoSimplexProj n m hm` maps `unitSumHyperplane (Fin n)` into
`unitSumHyperplane (Fin m)`. -/
theorem orthoSimplexProj_mem_unitSumHyperplane (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m)
    {t : Fin n → ℝ} (ht : t ∈ unitSumHyperplane (Fin n)) :
    orthoSimplexProj n m hm t ∈ unitSumHyperplane (Fin m) := by
  rw [mem_unitSumHyperplane_iff, sum_orthoSimplexProj n m hm hm0]
  exact ht

/-- For `0 < m`, `orthoSimplexProj n m hm` maps `simplexSet (Fin n)` into
`simplexSet (Fin m)`. -/
theorem orthoSimplexProj_mem_simplexSet (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m)
    {p : Fin n → ℝ} (hp : p ∈ simplexSet (Fin n)) :
    orthoSimplexProj n m hm p ∈ simplexSet (Fin m) := by
  refine ⟨fun i ↦ ?_, orthoSimplexProj_mem_unitSumHyperplane n m hm hm0 hp.2⟩
  rw [orthoSimplexProj_apply]
  have hsum : 0 ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1), p b :=
    Finset.sum_nonneg fun b _ ↦ hp.1 b
  exact add_nonneg (hp.1 (Fin.castLE hm i)) (div_nonneg hsum (Nat.cast_nonneg _))

/-- Linear embedding `(Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)` appending `n - m` trailing zeros. -/
@[expose]
def zeroPadEmbedding (n m : ℕ) (hm : m ≤ n) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := Function.extend (Fin.castLE hm) y (fun _ ↦ 0)
  map_add' y₁ y₂ := by
    ext j
    by_cases hj : j.1 < m
    · have hj_eq : j = Fin.castLE hm ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj_eq, Pi.add_apply,
        (Fin.castLE_injective hm).extend_apply (y₁ + y₂) (fun _ ↦ 0),
        (Fin.castLE_injective hm).extend_apply y₁ (fun _ ↦ 0),
        (Fin.castLE_injective hm).extend_apply y₂ (fun _ ↦ 0), Pi.add_apply]
    · have hnot : ¬ ∃ i : Fin m, Fin.castLE hm i = j := by
        rintro ⟨i, rfl⟩
        exact hj i.2
      rw [Pi.add_apply, Function.extend_apply' _ _ _ hnot, Function.extend_apply' _ _ _ hnot,
        Function.extend_apply' _ _ _ hnot, add_zero]
  map_smul' c y := by
    ext j
    by_cases hj : j.1 < m
    · have hj_eq : j = Fin.castLE hm ⟨j.1, hj⟩ := Fin.ext rfl
      rw [hj_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        (Fin.castLE_injective hm).extend_apply (c • y) (fun _ ↦ 0),
        (Fin.castLE_injective hm).extend_apply y (fun _ ↦ 0), Pi.smul_apply, smul_eq_mul]
    · have hnot : ¬ ∃ i : Fin m, Fin.castLE hm i = j := by
        rintro ⟨i, rfl⟩
        exact hj i.2
      rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Function.extend_apply' _ _ _ hnot,
        Function.extend_apply' _ _ _ hnot, mul_zero]

/-- Coordinate formula for `zeroPadEmbedding n m hm y`. -/
@[simp]
theorem zeroPadEmbedding_apply (n m : ℕ) (hm : m ≤ n) (y : Fin m → ℝ) (j : Fin n) :
    zeroPadEmbedding n m hm y j = if hj : j.1 < m then y ⟨j.1, hj⟩ else 0 := by
  change Function.extend (Fin.castLE hm) y (fun _ ↦ 0) j = _
  split_ifs with hj
  · have hj_eq : j = Fin.castLE hm ⟨j.1, hj⟩ := Fin.ext rfl
    nth_rw 1 [hj_eq]
    exact (Fin.castLE_injective hm).extend_apply y (fun _ ↦ 0) ⟨j.1, hj⟩
  · have hnot : ¬ ∃ i : Fin m, Fin.castLE hm i = j := by
      rintro ⟨i, rfl⟩
      exact hj i.2
    exact Function.extend_apply' y (fun _ ↦ 0) j hnot

/-- On the first `m` indices `Fin.castLE hm i`, `zeroPadEmbedding n m hm y` agrees with `y i`. -/
theorem zeroPadEmbedding_castLE (n m : ℕ) (hm : m ≤ n) (y : Fin m → ℝ) (i : Fin m) :
    zeroPadEmbedding n m hm y (Fin.castLE hm i) = y i := by
  simp

/-- `zeroPadEmbedding n m hm` is injective. -/
theorem zeroPadEmbedding_injective (n m : ℕ) (hm : m ≤ n) :
    Function.Injective (zeroPadEmbedding n m hm) := by
  intro y₁ y₂ h
  ext i
  simpa using congr_fun h (Fin.castLE hm i)

/-- `zeroPadEmbedding n m hm` preserves the sum of coordinates. -/
theorem sum_zeroPadEmbedding (n m : ℕ) (hm : m ≤ n) (y : Fin m → ℝ) :
    ∑ j : Fin n, zeroPadEmbedding n m hm y j = ∑ i : Fin m, y i := by
  have h1 : ∑ j : Fin n, zeroPadEmbedding n m hm y j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), zeroPadEmbedding n m hm y j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m),
        zeroPadEmbedding n m hm y j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero]
  rw [h1]
  refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) ↦
      (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
    fun j hj ↦ ?_
  have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
  have hj_eq : j = Fin.castLE hm ⟨j.1, hjm⟩ := Fin.ext rfl
  nth_rw 1 [hj_eq]
  exact zeroPadEmbedding_castLE n m hm y ⟨j.1, hjm⟩

/-- `zeroPadEmbedding n m hm` maps `unitSumHyperplane (Fin m)` into
`unitSumHyperplane (Fin n)`. -/
theorem zeroPadEmbedding_mem_unitSumHyperplane (n m : ℕ) (hm : m ≤ n)
    {y : Fin m → ℝ} (hy : y ∈ unitSumHyperplane (Fin m)) :
    zeroPadEmbedding n m hm y ∈ unitSumHyperplane (Fin n) := by
  rw [mem_unitSumHyperplane_iff, sum_zeroPadEmbedding]
  exact hy

/-- `zeroPadEmbedding n m hm` maps `simplexSet (Fin m)` into `simplexSet (Fin n)`. -/
theorem zeroPadEmbedding_mem_simplexSet (n m : ℕ) (hm : m ≤ n)
    {y : Fin m → ℝ} (hy : y ∈ simplexSet (Fin m)) :
    zeroPadEmbedding n m hm y ∈ simplexSet (Fin n) := by
  refine ⟨fun j ↦ ?_, zeroPadEmbedding_mem_unitSumHyperplane n m hm hy.2⟩
  rw [zeroPadEmbedding_apply]
  split_ifs with hj
  · exact hy.1 ⟨j.1, hj⟩
  · exact le_rfl

/-- `orthoSimplexProj n m hm` is a left inverse to `zeroPadEmbedding n m hm`. -/
@[simp]
theorem orthoSimplexProj_zeroPadEmbedding (n m : ℕ) (hm : m ≤ n) (y : Fin m → ℝ) :
    orthoSimplexProj n m hm (zeroPadEmbedding n m hm y) = y := by
  ext i
  have hzero : ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1),
      zeroPadEmbedding n m hm y b = 0 := by
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp [Nat.not_lt.mpr (Finset.mem_filter.mp hb).2]
  simp only [orthoSimplexProj_apply, zeroPadEmbedding_castLE, hzero, zero_div, add_zero]

/-- For `0 < m`, the image of `simplexSet (Fin n)` under `orthoSimplexProj n m hm` is
`simplexSet (Fin m)`. -/
theorem image_orthoSimplexProj_simplexSet (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m) :
    orthoSimplexProj n m hm '' simplexSet (Fin n) = simplexSet (Fin m) := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun p hp ↦ orthoSimplexProj_mem_simplexSet n m hm hm0 hp)
    fun q hq ↦ ⟨zeroPadEmbedding n m hm q, zeroPadEmbedding_mem_simplexSet n m hm hq,
      orthoSimplexProj_zeroPadEmbedding n m hm q⟩

/-- `orthoSimplexProj n m hm` sends the vertex `Pi.single (Fin.castLE hm i) 1` to
`Pi.single i 1`. -/
@[simp]
theorem orthoSimplexProj_single (n m : ℕ) (hm : m ≤ n) (i : Fin m) :
    orthoSimplexProj n m hm (Pi.single (Fin.castLE hm i) (1 : ℝ)) = Pi.single i (1 : ℝ) := by
  have hsingle : Pi.single (Fin.castLE hm i) (1 : ℝ) =
      zeroPadEmbedding n m hm (Pi.single i (1 : ℝ)) := by
    ext j
    rw [zeroPadEmbedding_apply]
    split_ifs with hj
    · simp [Pi.single_apply, Fin.ext_iff]
    · have hne : j ≠ Fin.castLE hm i := fun h ↦ hj (h ▸ i.2)
      exact Pi.single_eq_of_ne hne 1
  rw [hsingle, orthoSimplexProj_zeroPadEmbedding]

private theorem inner_sub_zeroPad_orthoSimplexProj_zeroPad_eq_zero
    (n m : ℕ) (hm : m ≤ n) (t : Fin n → ℝ) {u : Fin m → ℝ} (hu : ∑ i : Fin m, u i = 0) :
    inner ℝ
      (WithLp.toLp 2 (t - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t)))
      (WithLp.toLp 2 (zeroPadEmbedding n m hm u)) = 0 := by
  set r : ℝ := (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ m ≤ b.1), t b) / (m : ℝ)
  have hinner : inner ℝ
      (WithLp.toLp 2 (t - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t)))
      (WithLp.toLp 2 (zeroPadEmbedding n m hm u)) =
      ∑ j : Fin n, (t j - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t) j) *
        zeroPadEmbedding n m hm u j := by
    simp [PiLp.inner_apply, mul_comm]
  rw [hinner]
  have hsplit : (∑ j : Fin n, (t j - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t) j) *
      zeroPadEmbedding n m hm u j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
        (t j - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t) j) *
          zeroPadEmbedding n m hm u j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < m),
        (t j - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t) j) *
          zeroPadEmbedding n m hm u j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp [(Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero]
  rw [hsplit]
  have hsum_m : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
      (t j - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t) j) *
        zeroPadEmbedding n m hm u j) = ∑ i : Fin m, (-r) * u i := by
    refine Finset.sum_bij (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) ↦
        (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨Fin.castLE hm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      fun j hj ↦ ?_
    have hjm : j.1 < m := (Finset.mem_filter.mp hj).2
    have hj_eq : Fin.castLE hm ⟨j.1, hjm⟩ = j := Fin.ext rfl
    simp only [zeroPadEmbedding_apply, hjm, ↓reduceDIte, orthoSimplexProj_apply, hj_eq]
    dsimp [r]
    ring
  rw [hsum_m, ← Finset.mul_sum, hu, mul_zero]

/-- In `EuclideanSpace ℝ (Fin n)`, the residual
`t - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t)` is orthogonal to
`zeroPadEmbedding n m hm y - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t)`
for every `y ∈ unitSumHyperplane (Fin m)`. -/
theorem inner_sub_zeroPad_orthoSimplexProj_eq_zero (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m)
    {t : Fin n → ℝ} (ht : t ∈ unitSumHyperplane (Fin n))
    {y : Fin m → ℝ} (hy : y ∈ unitSumHyperplane (Fin m)) :
    inner ℝ
      (WithLp.toLp 2 (t - zeroPadEmbedding n m hm (orthoSimplexProj n m hm t)))
      (WithLp.toLp 2 (zeroPadEmbedding n m hm y -
        zeroPadEmbedding n m hm (orthoSimplexProj n m hm t))) = 0 := by
  have hproj := orthoSimplexProj_mem_unitSumHyperplane n m hm hm0 ht
  rw [mem_unitSumHyperplane_iff] at hy hproj
  have hu : ∑ i : Fin m, (y - orthoSimplexProj n m hm t) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hy, hproj, sub_self]
  rw [← map_sub (zeroPadEmbedding n m hm)]
  exact inner_sub_zeroPad_orthoSimplexProj_zeroPad_eq_zero n m hm t hu

/-- Orthogonal projection characterization of `orthoSimplexProj n m hm` in
`EuclideanSpace ℝ (Fin n)`: for `t ∈ unitSumHyperplane (Fin n)` and `p ∈ unitSumHyperplane (Fin m)`,
`orthoSimplexProj n m hm t = p` if and only if `t - zeroPadEmbedding n m hm p` is orthogonal to
`zeroPadEmbedding n m hm y - zeroPadEmbedding n m hm p` for all `y ∈ unitSumHyperplane (Fin m)`. -/
theorem orthoSimplexProj_eq_iff_orthogonal (n m : ℕ) (hm : m ≤ n) (hm0 : 0 < m)
    {t : Fin n → ℝ} (ht : t ∈ unitSumHyperplane (Fin n))
    {p : Fin m → ℝ} (hp : p ∈ unitSumHyperplane (Fin m)) :
    orthoSimplexProj n m hm t = p ↔
      ∀ y ∈ unitSumHyperplane (Fin m),
        inner ℝ
          (WithLp.toLp 2 (t - zeroPadEmbedding n m hm p))
          (WithLp.toLp 2 (zeroPadEmbedding n m hm y - zeroPadEmbedding n m hm p)) = 0 := by
  constructor
  · rintro rfl y hy
    exact inner_sub_zeroPad_orthoSimplexProj_eq_zero n m hm hm0 ht hy
  · intro horth
    set q : Fin m → ℝ := orthoSimplexProj n m hm t
    have hq : q ∈ unitSumHyperplane (Fin m) :=
      orthoSimplexProj_mem_unitSumHyperplane n m hm hm0 ht
    have h1 : inner ℝ
        (WithLp.toLp 2 (t - zeroPadEmbedding n m hm q))
        (WithLp.toLp 2 (zeroPadEmbedding n m hm p - zeroPadEmbedding n m hm q)) = 0 :=
      inner_sub_zeroPad_orthoSimplexProj_eq_zero n m hm hm0 ht hp
    have h2 : inner ℝ
        (WithLp.toLp 2 (t - zeroPadEmbedding n m hm p))
        (WithLp.toLp 2 (zeroPadEmbedding n m hm q - zeroPadEmbedding n m hm p)) = 0 :=
      horth q hq
    let d : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (zeroPadEmbedding n m hm p - zeroPadEmbedding n m hm q)
    have hd : inner ℝ d d = 0 := by
      have hsub : d = (WithLp.toLp 2 (t - zeroPadEmbedding n m hm q)) -
          (WithLp.toLp 2 (t - zeroPadEmbedding n m hm p)) := by
        ext j
        simp [d]
      have hneg : WithLp.toLp 2 (zeroPadEmbedding n m hm q - zeroPadEmbedding n m hm p) = -d := by
        ext j
        simp [d]
      calc inner ℝ d d
        _ = inner ℝ (WithLp.toLp 2 (t - zeroPadEmbedding n m hm q) -
              WithLp.toLp 2 (t - zeroPadEmbedding n m hm p)) d := by rw [← hsub]
        _ = inner ℝ (WithLp.toLp 2 (t - zeroPadEmbedding n m hm q)) d -
              inner ℝ (WithLp.toLp 2 (t - zeroPadEmbedding n m hm p)) d := inner_sub_left _ _ _
        _ = 0 - (-inner ℝ (WithLp.toLp 2 (t - zeroPadEmbedding n m hm p)) (-d)) := by
              rw [h1, inner_neg_right, neg_neg]
        _ = 0 := by rw [← hneg, h2, neg_zero, sub_zero]
    rw [inner_self_eq_zero] at hd
    have hzero : zeroPadEmbedding n m hm p = zeroPadEmbedding n m hm q := by
      ext j
      have hj := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hd
      exact sub_eq_zero.mp hj
    exact (zeroPadEmbedding_injective n m hm hzero).symm

end Papers.arxiv_2301_06553
