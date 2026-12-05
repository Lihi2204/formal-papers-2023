module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Holger R. Dullin, "Bounded
   orbits for 3 bodies in $\mathbb{R}^4$", arXiv:2309.14579, https://arxiv.org/abs/2309.14579,
   DOI: https://doi.org/10.1142/S2972458924500035. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14579.Defs
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Tactic

/-!
# Three-Body Jacobi Decomposition, Phase Space Manifold, and Critical Sequences at Infinity

Formalization of the arbitrary-triple `(i, j, k)` three-body Jacobi decomposition, the smooth
10-dimensional manifold structure of `AngularMomentumSubmanifold m L` for rank-4 `L`, non-vacuity
and negative-energy states, and the six critical sequences at infinity (`pro:sixvalues`), from
`CritPtsInfty4D_corrAA.tex` (`CritPtsInfty4D_corrAA.tex:66-77,
124-140`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14579

open exteriorPower Dynamics Topology Filter Metric ContinuousLinearMap
open scoped RealInnerProductSpace Manifold ContDiff

/-! ### 1. Arbitrary `(i, j, k)` Three-Body Jacobi Decomposition -/

/-- Predicate expressing that `i, j, k : Fin 3` are pairwise distinct body indices. -/
def IsDistinctTriple (i j k : Fin 3) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k
theorem isDistinctTriple_def (i j k : Fin 3) :
    IsDistinctTriple i j k = (i ≠ j ∧ i ≠ k ∧ j ≠ k) := by unfold IsDistinctTriple; rfl
@[simp, grind =] theorem isDistinctTriple_iff {i j k : Fin 3} :
    IsDistinctTriple i j k ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by rw [isDistinctTriple_def]

/-- Given two distinct body indices `i ≠ j` in `Fin 3`, there exists a third distinct index. -/
theorem exists_third_of_ne {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, IsDistinctTriple i j k :=
  ⟨-(i + j), by rw [isDistinctTriple_iff]; revert i j hij; decide⟩

private lemma eq_of_isDistinctTriple {i j k : Fin 3} (ht : IsDistinctTriple i j k) (a : Fin 3) :
    a = i ∨ a = j ∨ a = k := by
  rw [isDistinctTriple_iff] at ht; rcases ht with ⟨h1, h2, h3⟩; revert a i j k h1 h2 h3; decide
private lemma sum_distinctTriple {F : Type*} [AddCommMonoid F] {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) (f : Fin 3 → F) : ∑ a : Fin 3, f a = f i + f j + f k := by
  rcases isDistinctTriple_iff.mp ht with ⟨hij, hik, hjk⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel

/-- Permutation of `Fin 3` sending `0 ↦ i`, `1 ↦ j`, `2 ↦ k` for a distinct triple `(i, j, k)`. -/
noncomputable def distinctTripleEquiv {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    Fin 3 ≃ Fin 3 :=
  Equiv.ofBijective ![i, j, k] <| (Fintype.bijective_iff_injective_and_card _).2
    ⟨fun a b hab ↦ by
      rcases isDistinctTriple_iff.mp ht with ⟨hij, hik, hjk⟩
      fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> tauto, rfl⟩
@[simp, grind =] theorem distinctTripleEquiv_zero {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    distinctTripleEquiv ht 0 = i := by unfold distinctTripleEquiv; rfl
@[simp, grind =] theorem distinctTripleEquiv_one {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    distinctTripleEquiv ht 1 = j := by unfold distinctTripleEquiv; rfl
@[simp, grind =] theorem distinctTripleEquiv_two {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    distinctTripleEquiv ht 2 = k := by unfold distinctTripleEquiv; rfl

private abbrev caterpillar3 : BinaryTreeShape (Fin 3) :=
  .branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)
private noncomputable def caterpillarLeafEquiv {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    caterpillar3.LeafNode ≃ Fin 3 :=
  (caterpillar3.leafEquivFin (by decide) (fun a ↦ by fin_cases a <;> decide)).trans
    (distinctTripleEquiv ht)
@[simp] private lemma caterpillarLeafEquiv_ll {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    caterpillarLeafEquiv ht (.left (.left .here)) = i := by simp [caterpillarLeafEquiv]
@[simp] private lemma caterpillarLeafEquiv_lr {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    caterpillarLeafEquiv ht (.left (.right .here)) = j := by simp [caterpillarLeafEquiv]
@[simp] private lemma caterpillarLeafEquiv_r {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    caterpillarLeafEquiv ht (.right .here) = k := by simp [caterpillarLeafEquiv]

/-- Relative Jacobi position `q_j - q_i` of the `(i, j)` pair. -/
def jacobiRelPos (q : Fin 3 → EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 4) := q j - q i
theorem jacobiRelPos_def (q : Fin 3 → EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    jacobiRelPos q i j = q j - q i := by unfold jacobiRelPos; rfl

/-- Conjugate Jacobi momentum `μ_{ij} (v_j - v_i)` of the `(i, j)` pair. -/
noncomputable def jacobiRelMom (m : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (i j : Fin 3) : EuclideanSpace ℝ (Fin 4) := jacobiPairReducedMass m i j • (v j - v i)
theorem jacobiRelMom_def (m : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 4)) (i j : Fin 3) :
    jacobiRelMom m v i j = jacobiPairReducedMass m i j • (v j - v i) := by
  unfold jacobiRelMom; rfl

/-- Relative Jacobi position `q_k - (m_i q_i + m_j q_j) / (m_i + m_j)` of the third body `k`. -/
noncomputable def jacobiThirdPos (m : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 3) : EuclideanSpace ℝ (Fin 4) :=
  q k - (m i + m j)⁻¹ • (m i • q i + m j • q j)
theorem jacobiThirdPos_def (m : Fin 3 → ℝ) (q : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 3) : jacobiThirdPos m q i j k =
      q k - (m i + m j)⁻¹ • (m i • q i + m j • q j) := by unfold jacobiThirdPos; rfl

/-- Conjugate Jacobi momentum `ν_k (v_k - (m_i v_i + m_j v_j) / (m_i + m_j))` of body `k`. -/
noncomputable def jacobiThirdMom (m : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 3) : EuclideanSpace ℝ (Fin 4) :=
  jacobiThirdReducedMass m i j k • (v k - (m i + m j)⁻¹ • (m i • v i + m j • v j))
theorem jacobiThirdMom_def (m : Fin 3 → ℝ) (v : Fin 3 → EuclideanSpace ℝ (Fin 4))
    (i j k : Fin 3) : jacobiThirdMom m v i j k =
      jacobiThirdReducedMass m i j k • (v k - (m i + m j)⁻¹ • (m i • v i + m j • v j)) := by
  unfold jacobiThirdMom; rfl

private lemma sum_leaf_single {F : Type*} [AddCommMonoid F] (a : Fin 3)
    (f : (BinaryTreeShape.leaf a).LeafNode → F) : ∑ ℓ, f ℓ = f .here := Fintype.sum_unique f
private lemma sum_leaf_pair {F : Type*} [AddCommMonoid F] (a b : Fin 3)
    (f : (BinaryTreeShape.branch (.leaf a) (.leaf b)).LeafNode → F) :
    ∑ ℓ, f ℓ = f (.left .here) + f (.right .here) := by
  rw [← (BinaryTreeShape.leafEquivSum _ _).symm.sum_comp, Fintype.sum_sum_type, sum_leaf_single,
    sum_leaf_single]; rfl
private lemma caterpillar3_jacobiReducedMass_left_root {m : Fin 3 → ℝ} {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) :
    jacobiReducedMass caterpillar3 (m ∘ caterpillarLeafEquiv ht) (.left .root) =
      jacobiPairReducedMass m i j := by
  simp only [jacobiReducedMass_left, jacobiReducedMass_root, clusterMass_def, sum_leaf_single,
    Function.comp_apply, caterpillarLeafEquiv_ll, caterpillarLeafEquiv_lr,
    jacobiPairReducedMass_def]
private lemma caterpillar3_jacobiReducedMass_root {m : Fin 3 → ℝ} {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) :
    jacobiReducedMass caterpillar3 (m ∘ caterpillarLeafEquiv ht) .root =
      jacobiThirdReducedMass m i j k := by
  simp only [jacobiReducedMass_root, clusterMass_def, sum_leaf_pair, sum_leaf_single,
    Function.comp_apply, caterpillarLeafEquiv_ll, caterpillarLeafEquiv_lr, caterpillarLeafEquiv_r,
    jacobiThirdReducedMass_def]; ring
private lemma sum_caterpillar3_internal {F : Type*} [AddCommMonoid F]
    (g : caterpillar3.InternalNode → F) :
    ∑ u : caterpillar3.InternalNode, g u = g (.left .root) + g .root := by
  have h1 (l r : BinaryTreeShape (Fin 3)) (f : (BinaryTreeShape.branch l r).InternalNode → F) :
      ∑ u, f u = f .root + (∑ u : l.InternalNode, f (.left u)) +
        ∑ w : r.InternalNode, f (.right w) := by
    rw [← (BinaryTreeShape.internalEquivUnitSum l r).symm.sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_unique, add_assoc]; rfl
  rw [h1, h1]; simp [add_comm]

/-- Verification that `threeBodyTree` reduced masses match `jacobiPairReducedMass` and
`jacobiThirdReducedMass` for any distinct triple `(i, j, k)`. -/
theorem threeBodyTree_reducedMass_eq {m : Fin 3 → ℝ} {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) :
    let e : threeBodyTree.LeafNode ≃ Fin 3 :=
      (threeBodyTree.leafEquivFin (by rw [threeBodyTree_def]; decide)
        (fun a ↦ by rw [threeBodyTree_def]; fin_cases a <;> decide)).trans
          (distinctTripleEquiv ht)
    let u₀ : threeBodyTree.InternalNode :=
      (Equiv.cast (congrArg BinaryTreeShape.InternalNode threeBodyTree_def.symm)) (.left .root)
    let u₁ : threeBodyTree.InternalNode :=
      (Equiv.cast (congrArg BinaryTreeShape.InternalNode threeBodyTree_def.symm)) .root
    jacobiReducedMass threeBodyTree (m ∘ e) u₀ = jacobiPairReducedMass m i j ∧
      jacobiReducedMass threeBodyTree (m ∘ e) u₁ = jacobiThirdReducedMass m i j k := by
  suffices h : ∀ t : BinaryTreeShape (Fin 3), ∀ hteq : t = caterpillar3,
      let e := (t.leafEquivFin (by rw [hteq]; decide)
        (fun a ↦ by rw [hteq]; fin_cases a <;> decide)).trans (distinctTripleEquiv ht)
      let c := Equiv.cast (congrArg BinaryTreeShape.InternalNode hteq.symm)
      jacobiReducedMass t (m ∘ e) (c (.left .root)) = jacobiPairReducedMass m i j ∧
        jacobiReducedMass t (m ∘ e) (c .root) = jacobiThirdReducedMass m i j k from
    h threeBodyTree threeBodyTree_def
  rintro t rfl
  exact ⟨caterpillar3_jacobiReducedMass_left_root ht, caterpillar3_jacobiReducedMass_root ht⟩

private noncomputable def wedgeBilin :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) →ₗ[ℝ]
      ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) where
  toFun x := (wedgeCLM x).toLinearMap
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp
@[simp] private lemma wedgeBilin_apply (x y : EuclideanSpace ℝ (Fin 4)) :
    wedgeBilin x y = wedgeCLM x y := rfl

/-- Arbitrary `(i, j, k)` Jacobi decomposition of 3-body angular momentum in the center-of-mass
frame (`CritPtsInfty4D_corrAA.tex:68-70`). -/
theorem threeBodyAngularMomentum_eq_jacobi {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) {q v : Fin 3 → EuclideanSpace ℝ (Fin 4)}
    (hq : barycenter m q = 0) (hv : barycenter m v = 0) :
    threeBodyAngularMomentum m q v =
      wedgeCLM (jacobiRelPos q i j) (jacobiRelMom m v i j) +
        wedgeCLM (jacobiThirdPos m q i j k) (jacobiThirdMom m v i j k) := by
  have hbil := sum_bilinear_eq_jacobi wedgeBilin caterpillar3 (m := m ∘ caterpillarLeafEquiv ht)
    (fun ℓ ↦ hm (caterpillarLeafEquiv ht ℓ)) (q ∘ caterpillarLeafEquiv ht)
    (fun ℓ ↦ (m ∘ caterpillarLeafEquiv ht) ℓ • (v ∘ caterpillarLeafEquiv ht) ℓ)
  have hsumv :
      (∑ ℓ, (m ∘ caterpillarLeafEquiv ht) ℓ • (v ∘ caterpillarLeafEquiv ht) ℓ) = 0 := by
    simpa only [Function.comp_apply] using
      (Equiv.sum_comp (caterpillarLeafEquiv ht) (fun a ↦ m a • v a)).trans
        ((barycenter_eq_zero_iff (totalMass_pos (by decide) hm).ne').mp hv)
  have hlhs : threeBodyAngularMomentum m q v =
      ∑ ℓ, wedgeCLM (q (caterpillarLeafEquiv ht ℓ))
        (m (caterpillarLeafEquiv ht ℓ) • v (caterpillarLeafEquiv ht ℓ)) := by
    rw [threeBodyAngularMomentum_apply,
      ← Equiv.sum_comp (caterpillarLeafEquiv ht) (fun a ↦ m a • ιMulti ℝ 2 ![q a, v a])]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [map_smul, wedgeCLM_apply]
  simp only [wedgeBilin_apply, clusterBarycenter_univ_comp_equiv, hq, hsumv, map_zero,
    zero_add] at hbil
  rw [sum_caterpillar3_internal,
    jacobiMomentum_velocity caterpillar3 (m := m ∘ caterpillarLeafEquiv ht)
      (fun ℓ ↦ hm (caterpillarLeafEquiv ht ℓ)) (v ∘ caterpillarLeafEquiv ht) (.left .root),
    jacobiMomentum_velocity caterpillar3 (m := m ∘ caterpillarLeafEquiv ht)
      (fun ℓ ↦ hm (caterpillarLeafEquiv ht ℓ)) (v ∘ caterpillarLeafEquiv ht) .root,
    caterpillar3_jacobiReducedMass_left_root ht, caterpillar3_jacobiReducedMass_root ht] at hbil
  simp only [jacobiCoord_left, jacobiCoord_root, clusterBarycenter_def, clusterMass_def,
    sum_leaf_single, sum_leaf_pair, Function.comp_apply, caterpillarLeafEquiv_ll,
    caterpillarLeafEquiv_lr, caterpillarLeafEquiv_r, inv_smul_smul₀ (hm _).ne'] at hbil
  exact (hlhs.trans hbil).trans (congrArg₂ (· + ·)
    (congrArg₂ (fun a b ↦ wedgeCLM a b) (jacobiRelPos_def q i j).symm
      (jacobiRelMom_def m v i j).symm)
    (congrArg₂ (fun a b ↦ wedgeCLM a b) (jacobiThirdPos_def m q i j k).symm
      (jacobiThirdMom_def m v i j k).symm))

/-- Arbitrary `(i, j, k)` Jacobi decomposition of kinetic energy in the center-of-mass frame
(`CritPtsInfty4D_corrAA.tex:72`). -/
theorem kineticEnergy_eq_jacobi {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k)
    {v : Fin 3 → EuclideanSpace ℝ (Fin 4)} (hv : barycenter m v = 0) :
    (1 / 2 : ℝ) * massNormSq m v =
      ‖jacobiRelMom m v i j‖ ^ 2 / (2 * jacobiPairReducedMass m i j) +
        ‖jacobiThirdMom m v i j k‖ ^ 2 / (2 * jacobiThirdReducedMass m i j k) := by
  have hms := massNormSq_comp_equiv_eq_jacobi caterpillar3 (caterpillarLeafEquiv ht) hm v
  rw [hv, norm_zero, sq, mul_zero, mul_zero, zero_add, sum_caterpillar3_internal,
    caterpillar3_jacobiReducedMass_left_root ht, caterpillar3_jacobiReducedMass_root ht] at hms
  simp only [jacobiCoord_left, jacobiCoord_root, clusterBarycenter_def, clusterMass_def,
    sum_leaf_single, sum_leaf_pair, Function.comp_apply, caterpillarLeafEquiv_ll,
    caterpillarLeafEquiv_lr, caterpillarLeafEquiv_r, inv_smul_smul₀ (hm _).ne'] at hms
  rw [hms, mul_add, jacobiRelMom_def, jacobiThirdMom_def, norm_smul, norm_smul,
    Real.norm_of_nonneg (jacobiPairReducedMass_pos hm i j).le,
    Real.norm_of_nonneg (jacobiThirdReducedMass_pos hm i j k).le, mul_pow, mul_pow]
  field_simp [(jacobiPairReducedMass_pos hm i j).ne', (jacobiThirdReducedMass_pos hm i j k).ne']

/-- Explicit three-pair expansion of `newtonianPotential` for any distinct triple `(i, j, k)`. -/
theorem newtonianPotential_three_body (m : Fin 3 → ℝ) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) (q : Fin 3 → EuclideanSpace ℝ (Fin 4)) :
    newtonianPotential m q =
      m i * m j / ‖q i - q j‖ + m i * m k / ‖q i - q k‖ + m j * m k / ‖q j - q k‖ := by
  rw [newtonianPotential_def, show Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rcases isDistinctTriple_iff.mp ht with ⟨hij, hik, hjk⟩
  have hcases : (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    clear ht; revert i j k hij hik hjk; decide
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    ((try rw [norm_sub_rev (q 1) (q 0)]); (try rw [norm_sub_rev (q 2) (q 0)]);
      (try rw [norm_sub_rev (q 2) (q 1)]); ring)

/-- Inverse Jacobi reconstruction from `(q₁₂, Q₃)` to center-of-mass body positions
`(q_0, q_1, q_2)` ordered by `(i, j, k)`. -/
noncomputable def jacobiReconstructTriple (m : Fin 3 → ℝ) (i j k : Fin 3)
    (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) : Fin 3 → EuclideanSpace ℝ (Fin 4) := fun a ↦
  if a = i then -(m k / totalMass m) • Q₃ - (m j / (m i + m j)) • q₁₂
  else if a = j then -(m k / totalMass m) • Q₃ + (m i / (m i + m j)) • q₁₂
  else ((m i + m j) / totalMass m) • Q₃
theorem jacobiReconstructTriple_def (m : Fin 3 → ℝ) (i j k : Fin 3)
    (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) : jacobiReconstructTriple m i j k q₁₂ Q₃ = fun a ↦
      if a = i then -(m k / totalMass m) • Q₃ - (m j / (m i + m j)) • q₁₂
      else if a = j then -(m k / totalMass m) • Q₃ + (m i / (m i + m j)) • q₁₂
      else ((m i + m j) / totalMass m) • Q₃ := by unfold jacobiReconstructTriple; rfl
@[simp] theorem jacobiReconstructTriple_fst {m : Fin 3 → ℝ} (i j k : Fin 3)
    (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) : jacobiReconstructTriple m i j k q₁₂ Q₃ i =
      -(m k / totalMass m) • Q₃ - (m j / (m i + m j)) • q₁₂ := by
  rw [jacobiReconstructTriple_def]; simp
theorem jacobiReconstructTriple_snd {m : Fin 3 → ℝ} {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) :
    jacobiReconstructTriple m i j k q₁₂ Q₃ j = -(m k / totalMass m) • Q₃ +
      (m i / (m i + m j)) • q₁₂ := by
  rw [jacobiReconstructTriple_def]; simp [(isDistinctTriple_iff.mp ht).1.symm]
theorem jacobiReconstructTriple_thd {m : Fin 3 → ℝ} {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) :
    jacobiReconstructTriple m i j k q₁₂ Q₃ k = ((m i + m j) / totalMass m) • Q₃ := by
  rw [jacobiReconstructTriple_def]
  simp [(isDistinctTriple_iff.mp ht).2.1.symm, (isDistinctTriple_iff.mp ht).2.2.symm]
private lemma totalMass_distinctTriple (m : Fin 3 → ℝ) {i j k : Fin 3}
    (ht : IsDistinctTriple i j k) : totalMass m = m i + m j + m k := by
  rw [totalMass_def, sum_distinctTriple ht m]

theorem barycenter_jacobiReconstructTriple {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) :
    barycenter m (jacobiReconstructTriple m i j k q₁₂ Q₃) = 0 := by
  rw [barycenter_eq_zero_iff (totalMass_pos (by decide) hm).ne', sum_distinctTriple ht,
    jacobiReconstructTriple_fst, jacobiReconstructTriple_snd ht, jacobiReconstructTriple_thd ht,
    totalMass_distinctTriple m ht]
  ext c; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
  field_simp [(add_pos (hm i) (hm j)).ne', (add_pos (add_pos (hm i) (hm j)) (hm k)).ne']; ring
theorem jacobiRelPos_jacobiReconstructTriple {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) :
    jacobiRelPos (jacobiReconstructTriple m i j k q₁₂ Q₃) i j = q₁₂ := by
  rw [jacobiRelPos_def, jacobiReconstructTriple_snd ht, jacobiReconstructTriple_fst]
  ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(add_pos (hm i) (hm j)).ne']; ring
theorem jacobiThirdPos_jacobiReconstructTriple {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k) (q₁₂ Q₃ : EuclideanSpace ℝ (Fin 4)) :
    jacobiThirdPos m (jacobiReconstructTriple m i j k q₁₂ Q₃) i j k = Q₃ := by
  rw [jacobiThirdPos_def, jacobiReconstructTriple_fst, jacobiReconstructTriple_snd ht,
    jacobiReconstructTriple_thd ht, totalMass_distinctTriple m ht]
  ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [(add_pos (hm i) (hm j)).ne', (add_pos (add_pos (hm i) (hm j)) (hm k)).ne']; ring
private lemma jacobiReconstructTriple_eq_self {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {i j k : Fin 3} (ht : IsDistinctTriple i j k)
    {q : Fin 3 → EuclideanSpace ℝ (Fin 4)} (hq : barycenter m q = 0) :
    jacobiReconstructTriple m i j k (jacobiRelPos q i j) (jacobiThirdPos m q i j k) = q := by
  have hsum : m i • q i + m j • q j + m k • q k = 0 := by
    rw [← sum_distinctTriple ht (fun a ↦ m a • q a)]
    exact (barycenter_eq_zero_iff (totalMass_pos (by decide) hm).ne').mp hq
  ext a c
  have hsumc : m i * q i c + m j * q j c + m k * q k c = 0 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x c) hsum
  rcases eq_of_isDistinctTriple ht a with ha | ha | ha <;> rw [ha] <;>
    simp only [jacobiReconstructTriple_fst, jacobiReconstructTriple_snd ht,
      jacobiReconstructTriple_thd ht, jacobiRelPos_def, jacobiThirdPos_def,
      totalMass_distinctTriple m ht, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  all_goals
    field_simp [(add_pos (hm i) (hm j)).ne', (add_pos (add_pos (hm i) (hm j)) (hm k)).ne']
    first | linear_combination -(m i + m j) * hsumc | linear_combination -hsumc
private lemma ht012 : IsDistinctTriple 0 1 2 := by rw [isDistinctTriple_iff]; decide

/-- Linear isomorphism between `CenterOfMassSpace m` and Jacobi coordinates
`(q₁₂, p₁₂, Q₃, P₃) ∈ (ℝ⁴)⁴` (`CritPtsInfty4D_corrAA.tex:68-70`). -/
noncomputable def jacobiCoordsEquiv {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    CenterOfMassSpace m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) where
  toFun s := (jacobiRelPos s.1.1 0 1, jacobiRelMom m s.1.2 0 1,
    jacobiThirdPos m s.1.1 0 1 2, jacobiThirdMom m s.1.2 0 1 2)
  map_add' _ _ := by ext <;> simp [jacobiRelPos_def, jacobiRelMom_def, jacobiThirdPos_def,
    jacobiThirdMom_def, smul_add, smul_sub] <;> abel
  map_smul' _ _ := by ext <;> simp [jacobiRelPos_def, jacobiRelMom_def, jacobiThirdPos_def,
    jacobiThirdMom_def, smul_sub, smul_add, smul_smul] <;> ring
  invFun z := ⟨(jacobiReconstructTriple m 0 1 2 z.1 z.2.2.1,
    jacobiReconstructTriple m 0 1 2 ((jacobiPairReducedMass m 0 1)⁻¹ • z.2.1)
      ((jacobiThirdReducedMass m 0 1 2)⁻¹ • z.2.2.2)), mem_centerOfMassSpace_iff.mpr
    ⟨barycenter_jacobiReconstructTriple hm ht012 _ _,
      barycenter_jacobiReconstructTriple hm ht012 _ _⟩⟩
  left_inv s := by
    rcases mem_centerOfMassSpace_iff.mp s.2 with ⟨hq, hv⟩
    refine Subtype.ext (Prod.ext (jacobiReconstructTriple_eq_self hm ht012 hq) ?_)
    dsimp only; rw [jacobiRelMom_def, jacobiThirdMom_def,
      inv_smul_smul₀ (jacobiPairReducedMass_pos hm 0 1).ne',
      inv_smul_smul₀ (jacobiThirdReducedMass_pos hm 0 1 2).ne', ← jacobiRelPos_def,
      ← jacobiThirdPos_def]; exact jacobiReconstructTriple_eq_self hm ht012 hv
  right_inv z := by
    refine Prod.ext (jacobiRelPos_jacobiReconstructTriple hm ht012 _ _) (Prod.ext ?_ (Prod.ext
      (jacobiThirdPos_jacobiReconstructTriple hm ht012 _ _) ?_)) <;> dsimp only
    · rw [jacobiRelMom_def, ← jacobiRelPos_def, jacobiRelPos_jacobiReconstructTriple hm ht012,
        smul_inv_smul₀ (jacobiPairReducedMass_pos hm 0 1).ne']
    · rw [jacobiThirdMom_def, ← jacobiThirdPos_def, jacobiThirdPos_jacobiReconstructTriple hm
        ht012, smul_inv_smul₀ (jacobiThirdReducedMass_pos hm 0 1 2).ne']

@[simp, grind =] theorem jacobiCoordsEquiv_apply {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (s : CenterOfMassSpace m) : jacobiCoordsEquiv hm s = (jacobiRelPos s.1.1 0 1,
      jacobiRelMom m s.1.2 0 1, jacobiThirdPos m s.1.1 0 1 2, jacobiThirdMom m s.1.2 0 1 2) := by
  unfold jacobiCoordsEquiv; rfl

theorem threeBodyAngularMomentum_jacobiCoordsEquiv_symm {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (q₁₂ p₁₂ Q₃ P₃ : EuclideanSpace ℝ (Fin 4)) :
    let s := (jacobiCoordsEquiv hm).symm (q₁₂, p₁₂, Q₃, P₃)
    threeBodyAngularMomentum m s.1.1 s.1.2 = wedgeCLM q₁₂ p₁₂ + wedgeCLM Q₃ P₃ := by
  intro s; rcases mem_centerOfMassSpace_iff.mp s.2 with ⟨hq, hv⟩
  have heq := (jacobiCoordsEquiv hm).apply_symm_apply (q₁₂, p₁₂, Q₃, P₃)
  simp only [jacobiCoordsEquiv_apply, Prod.mk.injEq] at heq
  rw [threeBodyAngularMomentum_eq_jacobi hm ht012 hq hv, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]

/-- The center-of-mass phase space `CenterOfMassSpace m` has real dimension 16. -/
theorem finrank_centerOfMassSpace {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    Module.finrank ℝ (CenterOfMassSpace m) = 16 := by
  rw [(jacobiCoordsEquiv hm).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, finrank_euclideanSpace_fin]

/-- Any center-of-mass state with rank-4 angular momentum is automatically collision-free. -/
theorem rankFour_implies_collisionFree {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {q v : Fin 3 → EuclideanSpace ℝ (Fin 4)} (hq : barycenter m q = 0)
    (hv : barycenter m v = 0) (hL : IsRankFourBivector (threeBodyAngularMomentum m q v)) :
    IsCollisionFree q := by
  rw [isCollisionFree_iff]; intro i j hij hqij; obtain ⟨k, ht⟩ := exists_third_of_ne hij
  exact hL.not_exists_ιMulti ⟨jacobiThirdPos m q i j k, jacobiThirdMom m v i j k, by
    rw [threeBodyAngularMomentum_eq_jacobi hm ht hq hv, jacobiRelPos_def, hqij, sub_self,
      map_zero, zero_apply, zero_add, wedgeCLM_apply]⟩

/-! ### 2. Regularity and Smooth 10-Manifold Structure of `AngularMomentumSubmanifold m L` -/

/-- Canonical subspace topology on `AngularMomentumSubmanifold m L`. -/
instance instTopologicalSpaceAngularMomentumSubmanifold (m : Fin 3 → ℝ)
    (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    TopologicalSpace (AngularMomentumSubmanifold m L) :=
  inferInstanceAs (TopologicalSpace {s : PhaseSpace m //
    threeBodyAngularMomentum m s.1.1.1 s.1.1.2 = L})

/-- Total angular momentum restricted to the collision-free open phase space `PhaseSpace m`. -/
noncomputable def phaseAngularMomentum (m : Fin 3 → ℝ) (s : PhaseSpace m) :
    ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) := threeBodyAngularMomentum m s.1.1.1 s.1.1.2

theorem phaseAngularMomentum_def (m : Fin 3 → ℝ) (s : PhaseSpace m) :
    phaseAngularMomentum m s = threeBodyAngularMomentum m s.1.1.1 s.1.1.2 := by
  unfold phaseAngularMomentum; rfl
private noncomputable def posCoordCLM (m : Fin 3 → ℝ) (a : Fin 3) :
    CenterOfMassSpace m →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (proj (R := ℝ) a).comp ((fst ℝ _ _).comp (CenterOfMassSpace m).subtypeL)
private noncomputable def velCoordCLM (m : Fin 3 → ℝ) (a : Fin 3) :
    CenterOfMassSpace m →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (proj (R := ℝ) a).comp ((snd ℝ _ _).comp (CenterOfMassSpace m).subtypeL)
@[simp] private lemma posCoordCLM_apply (m : Fin 3 → ℝ) (a : Fin 3) (s : CenterOfMassSpace m) :
    posCoordCLM m a s = s.1.1 a := rfl
@[simp] private lemma velCoordCLM_apply (m : Fin 3 → ℝ) (a : Fin 3) (s : CenterOfMassSpace m) :
    velCoordCLM m a s = s.1.2 a := rfl
private lemma threeBodyAngularMomentum_eq_sum_clm (m : Fin 3 → ℝ) :
    (fun x : CenterOfMassSpace m ↦ threeBodyAngularMomentum m x.1.1 x.1.2) =
      fun x ↦ ∑ a : Fin 3, m a • wedgeCLM (posCoordCLM m a x) (velCoordCLM m a x) := by
  ext x; rw [threeBodyAngularMomentum_apply]; simp [wedgeCLM_apply]

/-- Fréchet derivative of `s ↦ threeBodyAngularMomentum m s.1.1 s.1.2` on
`CenterOfMassSpace m`. -/
noncomputable def threeBodyAngularMomentumFDeriv (m : Fin 3 → ℝ) (s : CenterOfMassSpace m) :
    CenterOfMassSpace m →L[ℝ] ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun δs ↦
        threeBodyAngularMomentum m s.1.1 δs.1.2 + threeBodyAngularMomentum m δs.1.1 s.1.2
      map_add' := fun _ _ ↦ by
        simp only [threeBodyAngularMomentum_apply, ← wedgeCLM_apply, Submodule.coe_add,
          Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_apply, smul_add,
          Finset.sum_add_distrib]; abel
      map_smul' := fun c _ ↦ by
        simp only [threeBodyAngularMomentum_apply, ← wedgeCLM_apply, Submodule.coe_smul,
          Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, smul_apply, RingHom.id_apply]
        simp_rw [smul_comm (m _) c, ← Finset.smul_sum, ← smul_add] }
@[simp, grind =] theorem threeBodyAngularMomentumFDeriv_apply (m : Fin 3 → ℝ)
    (s δs : CenterOfMassSpace m) : threeBodyAngularMomentumFDeriv m s δs =
      threeBodyAngularMomentum m s.1.1 δs.1.2 + threeBodyAngularMomentum m δs.1.1 s.1.2 := by
  unfold threeBodyAngularMomentumFDeriv; rfl

/-- Fréchet differentiability of angular momentum on `CenterOfMassSpace m`. -/
theorem hasFDerivAt_threeBodyAngularMomentum (m : Fin 3 → ℝ) (s : CenterOfMassSpace m) :
    HasFDerivAt (fun x : CenterOfMassSpace m ↦ threeBodyAngularMomentum m x.1.1 x.1.2)
      (threeBodyAngularMomentumFDeriv m s) s := by
  have h : HasFDerivAt
      (fun x : CenterOfMassSpace m ↦
        ∑ a : Fin 3, m a • wedgeCLM (posCoordCLM m a x) (velCoordCLM m a x))
      (∑ a : Fin 3, m a • (((wedgeCLM.comp (posCoordCLM m a)) s).comp (velCoordCLM m a) +
        (wedgeCLM.comp (posCoordCLM m a)).flip (velCoordCLM m a s))) s :=
    HasFDerivAt.fun_sum fun a _ ↦ (((wedgeCLM.comp (posCoordCLM m a)).hasFDerivAt).clm_apply
      (velCoordCLM m a).hasFDerivAt).const_smul (m a)
  rw [threeBodyAngularMomentum_eq_sum_clm]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun δs ↦ ?_)
  rw [FunLike.coe_sum, Finset.sum_apply, threeBodyAngularMomentumFDeriv_apply,
    threeBodyAngularMomentum_apply, threeBodyAngularMomentum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smul_apply, add_apply, comp_apply, flip_apply, posCoordCLM_apply,
    velCoordCLM_apply, wedgeCLM_apply]; rw [smul_add]

/-- Smoothness (`C^ω`, hence `C^∞`) of `phaseAngularMomentum m` on `PhaseSpace m`. -/
theorem contMDiff_phaseAngularMomentum (m : Fin 3 → ℝ) :
    ContMDiff 𝓘(ℝ, CenterOfMassSpace m) 𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) ⊤
      (phaseAngularMomentum m) := by
  have hcd : ContDiff ℝ ⊤
      (fun x : CenterOfMassSpace m ↦ threeBodyAngularMomentum m x.1.1 x.1.2) := by
    rw [threeBodyAngularMomentum_eq_sum_clm]
    exact ContDiff.sum fun a _ ↦ ContDiff.const_smul (m a)
      (((wedgeCLM.comp (posCoordCLM m a)).contDiff).clm_apply (velCoordCLM m a).contDiff)
  rw [show phaseAngularMomentum m = (fun x : CenterOfMassSpace m ↦
      threeBodyAngularMomentum m x.1.1 x.1.2) ∘ Subtype.val from
    funext fun s ↦ phaseAngularMomentum_def m s]
  exact hcd.contMDiff.comp contMDiff_subtype_val

/-- If `a ∧ b + c ∧ d ∈ ⋀^2 ℝ⁴` has rank 4, then `{a, b, c, d}` spans `ℝ⁴`
(`CritPtsInfty4D_corrAA.tex:70`). -/
theorem span_four_eq_top_of_isRankFour {a b c d : EuclideanSpace ℝ (Fin 4)}
    (hL : IsRankFourBivector (wedgeCLM a b + wedgeCLM c d)) :
    Submodule.span ℝ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 4))) = ⊤ := by
  by_contra hne
  obtain ⟨n, hnS, hn0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt Submodule.orthogonal_eq_bot_iff.mp hne)
  have hperp : ∀ x ∈ ({a, b, c, d} : Set (EuclideanSpace ℝ (Fin 4))), ⟪x, n⟫ = 0 :=
    fun x hx ↦ hnS x (Submodule.subset_span hx)
  have hcontr : TauCeti.twoVectorContraction (wedgeCLM a b + wedgeCLM c d) n = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), TauCeti.inner_twoVectorContraction_apply]
    simp only [inner_add_left, wedgeCLM_apply, inner_ιMulti_two, hperp a (by simp),
      hperp b (by simp), hperp c (by simp), hperp d (by simp), zero_mul, mul_zero, sub_self,
      add_zero]
  rw [← toEuclideanLin_bivectorToMatrix] at hcontr
  exact isRankFourBivector_iff_det_ne_zero.mp hL ((Matrix.exists_mulVec_eq_zero_iff).mp
    ⟨n.ofLp, fun h ↦ hn0 (WithLp.ofLp_injective _ h), congrArg WithLp.ofLp hcontr⟩)

private lemma threeBodyAngularMomentumFDeriv_apply_jacobi {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (s δs : CenterOfMassSpace m) :
    threeBodyAngularMomentumFDeriv m s δs =
      wedgeCLM (jacobiRelPos s.1.1 0 1) (jacobiRelMom m δs.1.2 0 1) +
        wedgeCLM (jacobiThirdPos m s.1.1 0 1 2) (jacobiThirdMom m δs.1.2 0 1 2) +
        (wedgeCLM (jacobiRelPos δs.1.1 0 1) (jacobiRelMom m s.1.2 0 1) +
          wedgeCLM (jacobiThirdPos m δs.1.1 0 1 2) (jacobiThirdMom m s.1.2 0 1 2)) := by
  rcases mem_centerOfMassSpace_iff.mp s.2 with ⟨hq, hv⟩
  rcases mem_centerOfMassSpace_iff.mp δs.2 with ⟨hδq, hδv⟩
  rw [threeBodyAngularMomentumFDeriv_apply, threeBodyAngularMomentum_eq_jacobi hm ht012 hq hδv,
    threeBodyAngularMomentum_eq_jacobi hm ht012 hδq hv]
private lemma four_wedge_zero_last {a b b' c d d' e e' f g h : EuclideanSpace ℝ (Fin 4)}
    (hb : b = b') (hd : d = d') (he : e = e') (hg : g = 0) :
    wedgeCLM a b + wedgeCLM c d + (wedgeCLM e f + wedgeCLM g h) =
      wedgeCLM a b' + wedgeCLM e' f + wedgeCLM c d' := by
  subst hb hd he hg; rw [map_zero, zero_apply, add_zero]; exact add_right_comm _ _ _
private lemma threeBodyAngularMomentumFDeriv_jacobi {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (s : CenterOfMassSpace m) (δq₁₂ δp₁₂ δP₃ : EuclideanSpace ℝ (Fin 4)) :
    threeBodyAngularMomentumFDeriv m s ((jacobiCoordsEquiv hm).symm (δq₁₂, δp₁₂, 0, δP₃)) =
      wedgeCLM (jacobiRelPos s.1.1 0 1) δp₁₂ + wedgeCLM δq₁₂ (jacobiRelMom m s.1.2 0 1) +
        wedgeCLM (jacobiThirdPos m s.1.1 0 1 2) δP₃ := by
  have heq := (jacobiCoordsEquiv hm).apply_symm_apply (δq₁₂, δp₁₂, 0, δP₃)
  simp only [jacobiCoordsEquiv_apply, Prod.mk.injEq] at heq
  rw [threeBodyAngularMomentumFDeriv_apply_jacobi hm s]
  exact four_wedge_zero_last heq.2.1 heq.2.2.2 heq.1 heq.2.2.1
private lemma linearMap_mem_of_span_eq_top {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {S : Set E} (hS : Submodule.span ℝ S = ⊤)
    (R : Submodule ℝ F) (f : E →ₗ[ℝ] F) (hf : ∀ x ∈ S, f x ∈ R) (x : E) : f x ∈ R := by
  induction (hS ▸ trivial : x ∈ Submodule.span ℝ S) using Submodule.span_induction with
  | mem x' hx' => exact hf x' hx'
  | zero => rw [map_zero]; exact R.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact R.add_mem h₁ h₂
  | smul c _ _ h₁ => rw [map_smul]; exact R.smul_mem c h₁
private lemma surjective_fderiv_of_jacobi {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (s : CenterOfMassSpace m) {q₁₂ p₁₂ Q₃ P₃ : EuclideanSpace ℝ (Fin 4)}
    (hq₁₂ : jacobiRelPos s.1.1 0 1 = q₁₂) (hp₁₂ : jacobiRelMom m s.1.2 0 1 = p₁₂)
    (hQ₃ : jacobiThirdPos m s.1.1 0 1 2 = Q₃)
    (hspan : Submodule.span ℝ ({q₁₂, p₁₂, Q₃, P₃} : Set (EuclideanSpace ℝ (Fin 4))) = ⊤) :
    Function.Surjective (threeBodyAngularMomentumFDeriv m s) := by
  let R := LinearMap.range (threeBodyAngularMomentumFDeriv m s).toLinearMap
  have hmem : ∀ δq₁₂ δp₁₂ δP₃ : EuclideanSpace ℝ (Fin 4),
      wedgeCLM q₁₂ δp₁₂ + wedgeCLM δq₁₂ p₁₂ + wedgeCLM Q₃ δP₃ ∈ R := fun δq₁₂ δp₁₂ δP₃ ↦
    ⟨(jacobiCoordsEquiv hm).symm (δq₁₂, δp₁₂, 0, δP₃), by
      change threeBodyAngularMomentumFDeriv m s _ = _
      rw [threeBodyAngularMomentumFDeriv_jacobi hm s, hq₁₂, hp₁₂, hQ₃]⟩
  have hqw : ∀ w, wedgeCLM q₁₂ w ∈ R := fun w ↦ by
    simpa only [map_zero, zero_apply, add_zero] using hmem 0 w 0
  have hpw : ∀ w, wedgeCLM p₁₂ w ∈ R := fun w ↦ by
    simpa only [map_zero, add_zero, zero_add, map_neg, neg_apply, wedgeCLM_swap w p₁₂,
      neg_neg] using hmem (-w) 0 0
  have hQw : ∀ w, wedgeCLM Q₃ w ∈ R := fun w ↦ by
    simpa only [map_zero, zero_apply, add_zero, zero_add] using hmem 0 0 w
  have hPw : ∀ w, wedgeCLM P₃ w ∈ R :=
    linearMap_mem_of_span_eq_top hspan R (wedgeCLM P₃).toLinearMap fun w' hw' ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, coe_coe] at hw' ⊢
      rcases hw' with rfl | rfl | rfl | rfl
      · rw [wedgeCLM_swap]; exact R.neg_mem (hqw P₃)
      · rw [wedgeCLM_swap]; exact R.neg_mem (hpw P₃)
      · rw [wedgeCLM_swap]; exact R.neg_mem (hQw P₃)
      · rw [wedgeCLM_self]; exact R.zero_mem
  have hwedge : ∀ u w : EuclideanSpace ℝ (Fin 4), wedgeCLM u w ∈ R := fun u w ↦
    linearMap_mem_of_span_eq_top hspan R (wedgeCLM.flip w).toLinearMap (fun u' hu' ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, coe_coe, flip_apply] at hu' ⊢
      rcases hu' with rfl | rfl | rfl | rfl <;>
        first | exact hqw w | exact hpw w | exact hQw w | exact hPw w) u
  exact fun y ↦ linearMap_mem_of_span_eq_top (S := Set.range (ιMulti ℝ 2))
    (by rw [exteriorPower.ιMulti_span]) R LinearMap.id (fun z ⟨v, hv⟩ ↦ by
      have hv2 : v = ![v 0, v 1] := by ext k; fin_cases k <;> rfl
      rw [LinearMap.id_apply, ← hv, congrArg (ιMulti ℝ 2) hv2, ← wedgeCLM_apply]
      exact hwedge (v 0) (v 1)) y

/-- Every rank-4 bivector `L ∈ ⋀^2 ℝ⁴` is a regular value of `phaseAngularMomentum m` on
`PhaseSpace m`. -/
theorem isRegularValue_phaseAngularMomentum {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    TauCeti.IsRegularValue 𝓘(ℝ, CenterOfMassSpace m)
      𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) (phaseAngularMomentum m) L := by
  have hcom : TauCeti.IsRegularValue 𝓘(ℝ, CenterOfMassSpace m)
      𝓘(ℝ, ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4)))
      (fun s : CenterOfMassSpace m ↦ threeBodyAngularMomentum m s.1.1 s.1.2) L := by
    rw [TauCeti.isRegularValue_iff]; intro s hsL
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv,
      (hasFDerivAt_threeBodyAngularMomentum m s).fderiv]
    have hL' : L = wedgeCLM (jacobiRelPos s.1.1 0 1) (jacobiRelMom m s.1.2 0 1) +
        wedgeCLM (jacobiThirdPos m s.1.1 0 1 2) (jacobiThirdMom m s.1.2 0 1 2) := by
      rw [← hsL]; rcases mem_centerOfMassSpace_iff.mp s.2 with ⟨hq, hv⟩
      exact threeBodyAngularMomentum_eq_jacobi hm ht012 hq hv
    exact surjective_fderiv_of_jacobi hm s rfl rfl rfl (span_four_eq_top_of_isRankFour (hL' ▸ hL))
  exact hcom.restrict (PhaseSpace m)

/-- Real dimension of `⋀^2 ℝ⁴` is `6`. -/
theorem finrank_exteriorPower_two_fin_four :
    Module.finrank ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) = 6 := by
  rw [Module.finrank_eq_card_basis ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.exteriorPower 2),
    ← Nat.card_eq_fintype_card, show Set.powersetCard (Fin 4) 2 =
      ↑(Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))) by ext s; simp [Set.powersetCard],
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_powersetCard]; decide
private lemma finrank_phase_sub_bivector {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a) :
    Module.finrank ℝ (CenterOfMassSpace m) -
        Module.finrank ℝ (⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) = 10 := by
  rw [finrank_centerOfMassSpace hm, finrank_exteriorPower_two_fin_four]

/-- Preferred 10-dimensional manifold atlas on the rank-4 angular-momentum level
`AngularMomentumSubmanifold m L` (`CritPtsInfty4D_corrAA.tex:75-77`). -/
@[instance_reducible]
noncomputable def angularMomentumSubmanifoldChartedSpace {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ChartedSpace (Fin 10 → ℝ) (AngularMomentumSubmanifold m L) :=
  TauCeti.regularLevelChartedSpace (I := 𝓘(ℝ, CenterOfMassSpace m))
    (f := phaseAngularMomentum m) (c := L)
    (fun s _ ↦ ((contMDiff_phaseAngularMomentum m s).of_le le_top))
    (isRegularValue_phaseAngularMomentum hm hL) (finrank_phase_sub_bivector hm)

/-- Smooth 10-manifold structure on `AngularMomentumSubmanifold m L` for every rank-4 `L`
(`CritPtsInfty4D_corrAA.tex:75-77`). -/
theorem isManifold_angularMomentumSubmanifold {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    let := angularMomentumSubmanifoldChartedSpace hm hL
    IsManifold 𝓘(ℝ, Fin 10 → ℝ) ⊤ (AngularMomentumSubmanifold m L) := by
  have := Module.finite_of_finrank_pos (by rw [finrank_centerOfMassSpace hm]; decide)
  unfold angularMomentumSubmanifoldChartedSpace
  exact TauCeti.isManifold_regularLevel (I := 𝓘(ℝ, CenterOfMassSpace m))
    (f := phaseAngularMomentum m) (c := L) (m := ⊤) le_top
    (fun s _ ↦ contMDiff_phaseAngularMomentum m s)
    (isRegularValue_phaseAngularMomentum hm hL) (finrank_phase_sub_bivector hm)

/-- The canonical inclusion `AngularMomentumSubmanifold m L → PhaseSpace m` is a smooth
embedding. -/
theorem isSmoothEmbedding_angularMomentumSubmanifold {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    let := angularMomentumSubmanifoldChartedSpace hm hL
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 10 → ℝ) 𝓘(ℝ, CenterOfMassSpace m) ⊤
      (fun s : AngularMomentumSubmanifold m L ↦ s.1) := by
  have := Module.finite_of_finrank_pos (by rw [finrank_centerOfMassSpace hm]; decide)
  unfold angularMomentumSubmanifoldChartedSpace
  exact TauCeti.isSmoothEmbedding_coe_regularLevel (I := 𝓘(ℝ, CenterOfMassSpace m))
    (f := phaseAngularMomentum m) (c := L) (m := ⊤) le_top
    (fun s _ ↦ contMDiff_phaseAngularMomentum m s)
    (isRegularValue_phaseAngularMomentum hm hL) (finrank_phase_sub_bivector hm)

/-! ### 3. Critical Sequences at Infinity (`pro:sixvalues`) and Non-Vacuity -/

private lemma norm_orth_add_sq (e₁ e₂ : EuclideanSpace ℝ (Fin 4))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (ho : ⟪e₁, e₂⟫ = 0) (a b : ℝ) :
    ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he₁, he₂, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, ho]; ring
private lemma norm_sub_orth_bounds {e₀ e₂ : EuclideanSpace ℝ (Fin 4)} (he₀ : ‖e₀‖ = 1)
    (he₂ : ‖e₂‖ = 1) (ho : ⟪e₂, e₀⟫ = 0) {R s : ℝ} (hR : 0 < R) (hs : |s| ≤ R)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : v = R • e₂ + s • e₀) : R ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * R := by
  have hd : ‖v‖ ^ 2 = R ^ 2 + |s| ^ 2 := by rw [hv, norm_orth_add_sq e₂ e₀ he₂ he₀ ho, sq_abs]
  refine ⟨(pow_le_pow_iff_left₀ hR.le (norm_nonneg _) two_ne_zero).mp (by
      rw [hd]; nlinarith [sq_nonneg s]),
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).mp (by
      rw [hd]; nlinarith [abs_nonneg s])⟩
private theorem proposition_sixvalues_first {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) {i j k : Fin 3} (ht : IsDistinctTriple i j k) :
    let L := l₁ • wedgeCLM (e 0) (e 1) + l₂ • wedgeCLM (e 2) (e 3)
    ∃ s : ℕ → AngularMomentumSubmanifold m L,
      ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1)) ∧
        Tendsto (fun n ↦ ‖(s n).1.1‖) atTop atTop ∧
        (∀ n : ℕ, stateEnergy m (s n) < asymptoticEnergy m i j l₁) ∧
        Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (asymptoticEnergy m i j l₁)) := by
  intro L
  have hμ := jacobiPairReducedMass_pos hm i j; have hν := jacobiThirdReducedMass_pos hm i j k
  have hij_m := add_pos (hm i) (hm j); have hM := totalMass_pos (by decide) hm
  let C := m i * m k + m j * m k
  have hC : 0 < C := add_pos (mul_pos (hm i) (hm k)) (mul_pos (hm j) (hm k))
  let r := l₁ ^ 2 / (jacobiPairReducedMass m i j * m i * m j)
  have hr : 0 < r := div_pos (sq_pos_of_ne_zero hl₁) (mul_pos (mul_pos hμ (hm i)) (hm j))
  let c₁ := m j * r / (m i + m j); let c₂ := m i * r / (m i + m j)
  let R₀ := max c₁ c₂ + l₂ ^ 2 / (jacobiThirdReducedMass m i j k * C) + 1
  have h1 : 0 ≤ max c₁ c₂ := le_max_of_le_left (div_nonneg (mul_pos (hm j) hr).le hij_m.le)
  have h2 : 0 ≤ l₂ ^ 2 / (jacobiThirdReducedMass m i j k * C) := by positivity
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith
  let R : ℕ → ℝ := fun n ↦ R₀ + (n : ℝ)
  have hstep : ∀ n, ∃ s : AngularMomentumSubmanifold m L,
      ((m i + m j) / totalMass m) * R n ≤ ‖s.1.1‖ ∧ stateEnergy m s < asymptoticEnergy m i j l₁ ∧
        -C / R n ≤ stateEnergy m s - asymptoticEnergy m i j l₁ := fun n ↦ by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hR : 0 < R n := by dsimp only [R]; linarith
    have hc₁ : c₁ ≤ R n := (le_max_left c₁ c₂).trans (by dsimp only [R, R₀]; linarith)
    have hc₂ : c₂ ≤ R n := (le_max_right c₁ c₂).trans (by dsimp only [R, R₀]; linarith)
    have hRs : l₂ ^ 2 / (jacobiThirdReducedMass m i j k * C) < R n := by
      dsimp only [R, R₀]; linarith
    let q := jacobiReconstructTriple m i j k (r • e 0) (R n • e 2)
    let v := jacobiReconstructTriple m i j k ((jacobiPairReducedMass m i j)⁻¹ • ((l₁ / r) • e 1))
      ((jacobiThirdReducedMass m i j k)⁻¹ • ((l₂ / R n) • e 3))
    have hqb : barycenter m q = 0 := barycenter_jacobiReconstructTriple hm ht _ _
    have hvb : barycenter m v = 0 := barycenter_jacobiReconstructTriple hm ht _ _
    have hqp : jacobiRelPos q i j = r • e 0 := jacobiRelPos_jacobiReconstructTriple hm ht _ _
    have hQp : jacobiThirdPos m q i j k = R n • e 2 :=
      jacobiThirdPos_jacobiReconstructTriple hm ht _ _
    have hvp : jacobiRelMom m v i j = (l₁ / r) • e 1 := by
      rw [jacobiRelMom_def, ← jacobiRelPos_def, jacobiRelPos_jacobiReconstructTriple hm ht,
        smul_inv_smul₀ hμ.ne']
    have hPp : jacobiThirdMom m v i j k = (l₂ / R n) • e 3 := by
      rw [jacobiThirdMom_def, ← jacobiThirdPos_def, jacobiThirdPos_jacobiReconstructTriple hm ht,
        smul_inv_smul₀ hν.ne']
    have hJ : threeBodyAngularMomentum m q v = L := by
      simp only [L, threeBodyAngularMomentum_eq_jacobi hm ht hqb hvb, hqp, hvp, hQp, hPp,
        map_smul, smul_apply, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hR.ne']
    have hd_ij : ‖q i - q j‖ = r := by rw [norm_sub_rev, ← jacobiRelPos_def, hqp, norm_smul,
      Real.norm_of_nonneg hr.le, e.orthonormal.1 0, mul_one]
    have hdist_one (a : Fin 3) (s' : ℝ) (hs' : |s'| ≤ R n)
        (heq : q k - q a = R n • e 2 + s' • e 0) : R n ≤ ‖q a - q k‖ ∧ ‖q a - q k‖ ≤ 2 * R n :=
      norm_sub_rev (q a) (q k) ▸ norm_sub_orth_bounds (e.orthonormal.1 0) (e.orthonormal.1 2)
        (e.orthonormal.2 (by decide)) hR hs' heq
    have hik := hdist_one i c₁
      (by rwa [abs_of_nonneg (div_nonneg (mul_pos (hm j) hr).le hij_m.le)]) (by
        dsimp only [q, c₁]; rw [jacobiReconstructTriple_thd ht, jacobiReconstructTriple_fst,
          totalMass_distinctTriple m ht]
        ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [(add_pos hij_m (hm k)).ne', hij_m.ne']; ring)
    have hjk := hdist_one j (-c₂)
      (by rwa [abs_neg, abs_of_nonneg (div_nonneg (mul_pos (hm i) hr).le hij_m.le)]) (by
        dsimp only [q, c₂]; rw [jacobiReconstructTriple_thd ht, jacobiReconstructTriple_snd ht,
          totalMass_distinctTriple m ht]
        ext c; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [(add_pos hij_m (hm k)).ne', hij_m.ne']; ring)
    have hcf : IsCollisionFree q := isCollisionFree_iff.mpr fun a b hab ↦ sub_ne_zero.mp <|
      norm_pos_iff.mp (by
        rcases eq_of_isDistinctTriple ht a with rfl | rfl | rfl <;>
          rcases eq_of_isDistinctTriple ht b with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hd_ij ▸ hr
        · exact hR.trans_le hik.1
        · rw [norm_sub_rev, hd_ij]; exact hr
        · exact absurd rfl hab
        · exact hR.trans_le hjk.1
        · rw [norm_sub_rev]; exact hR.trans_le hik.1
        · rw [norm_sub_rev]; exact hR.trans_le hjk.1
        · exact absurd rfl hab)
    let s : AngularMomentumSubmanifold m L :=
      ⟨⟨⟨(q, v), mem_centerOfMassSpace_iff.mpr ⟨hqb, hvb⟩⟩, (mem_phaseSpace_iff).mpr hcf⟩, hJ⟩
    have hnorm : ((m i + m j) / totalMass m) * R n ≤ ‖s.1.1‖ := by
      have hqk : ‖q k‖ = ((m i + m j) / totalMass m) * R n := by
        dsimp only [q]; rw [jacobiReconstructTriple_thd ht, smul_smul, norm_smul,
          Real.norm_of_nonneg (mul_pos (div_pos hij_m hM) hR).le, e.orthonormal.1 2, mul_one]
      exact hqk.symm.le.trans ((norm_le_pi_norm q k).trans (le_max_left _ _))
    have hH_eq : stateEnergy m s - asymptoticEnergy m i j l₁ =
        l₂ ^ 2 / (2 * jacobiThirdReducedMass m i j k * R n ^ 2) - m i * m k / ‖q i - q k‖ -
          m j * m k / ‖q j - q k‖ := by
      rw [stateEnergy_def, newtonianEnergy_def]
      change (1 / 2 : ℝ) * massNormSq m v - newtonianPotential m q - asymptoticEnergy m i j l₁ = _
      rw [kineticEnergy_eq_jacobi hm ht hvb, newtonianPotential_three_body m ht q,
        asymptoticEnergy_def, hvp, hPp, hd_ij, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, e.orthonormal.1 1, e.orthonormal.1 3, mul_one, mul_one, sq_abs, sq_abs]
      dsimp only [r]; rw [jacobiPairReducedMass_def]
      field_simp [hl₁, (hm i).ne', (hm j).ne', hij_m.ne', hR.ne', hν.ne']; ring
    have hlt : stateEnergy m s < asymptoticEnergy m i j l₁ := by
      have ha := div_le_div_of_nonneg_left (mul_pos (hm i) (hm k)).le (hR.trans_le hik.1) hik.2
      have hb := div_le_div_of_nonneg_left (mul_pos (hm j) (hm k)).le (hR.trans_le hjk.1) hjk.2
      rw [div_lt_iff₀ (mul_pos hν hC)] at hRs
      have hlt' : l₂ ^ 2 / (2 * jacobiThirdReducedMass m i j k * R n ^ 2) <
          m i * m k / (2 * R n) + m j * m k / (2 * R n) := by
        rw [div_lt_iff₀ (by positivity)]
        exact hRs.trans_eq (by dsimp only [C]; field_simp [hR.ne', hν.ne'])
      linarith [hH_eq]
    have hlo : -C / R n ≤ stateEnergy m s - asymptoticEnergy m i j l₁ := by
      have ha := div_le_div_of_nonneg_left (mul_pos (hm i) (hm k)).le hR hik.1
      have hb := div_le_div_of_nonneg_left (mul_pos (hm j) (hm k)).le hR hjk.1
      have hpos : 0 ≤ l₂ ^ 2 / (2 * jacobiThirdReducedMass m i j k * R n ^ 2) := by positivity
      linarith [hH_eq, show -C / R n = -(m i * m k / R n) - m j * m k / R n by
        dsimp only [C]; ring]
    exact ⟨s, hnorm, hlt, hlo⟩
  choose s hnorm hlt hlo using hstep
  have hR_t : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_left hR₀_pos.le) tendsto_natCast_atTop_atTop
  have hnorm_t : Tendsto (fun n ↦ ‖(s n).1.1‖) atTop atTop :=
    tendsto_atTop_mono hnorm (hR_t.const_mul_atTop (div_pos hij_m hM))
  have hnot_bdd : ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1)) := fun hb ↦ by
    obtain ⟨B, hB⟩ := hb.exists_norm_le
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hnorm_t) (B + 1)
    linarith [hN N le_rfl, hB ((s N).1.1) ⟨N, rfl⟩]
  have hlo_t : Tendsto (fun n ↦ -C / R n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := -C)).mul
      (tendsto_inv_atTop_zero.comp hR_t)
  exact ⟨s, hnot_bdd, hnorm_t, hlt, by simpa using ((tendsto_of_tendsto_of_tendsto_of_le_of_le
    hlo_t tendsto_const_nhds hlo (fun n ↦ (sub_neg.mpr (hlt n)).le)).add_const
    (asymptoticEnergy m i j l₁))⟩

/-- **Proposition `pro:sixvalues`** (`CritPtsInfty4D_corrAA.tex:124-127`, skew normal form):
for any distinct pair `i ≠ j` and either `l = l₁` or `l = l₂`, there is an unbounded sequence on
`AngularMomentumSubmanifold m L` whose energy strictly increases to `asymptoticEnergy m i j l`. -/
theorem proposition_sixvalues_of_skewNormalForm {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))}
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    (hL : L = l₁ • wedgeCLM (e 0) (e 1) + l₂ • wedgeCLM (e 2) (e 3))
    {i j : Fin 3} (hij : i ≠ j) {l : ℝ} (hl : l = l₁ ∨ l = l₂) :
    ∃ s : ℕ → AngularMomentumSubmanifold m L,
      ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1)) ∧
        Tendsto (fun n ↦ ‖(s n).1.1‖) atTop atTop ∧
        (∀ n : ℕ, stateEnergy m (s n) < asymptoticEnergy m i j l) ∧
        Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (asymptoticEnergy m i j l)) := by
  obtain ⟨k, ht⟩ := exists_third_of_ne hij; subst hL
  rcases hl with rfl | rfl
  · exact proposition_sixvalues_first hm e hl₁ ht
  · let e' := e.reindex (Equiv.addRight (2 : Fin 4))
    have hd (a b : Fin 4) (h : a + -2 = b) : e' a = e b := by
      simp only [e', OrthonormalBasis.reindex_apply]; congr 1
    rw [show l₁ • wedgeCLM (e 0) (e 1) + l • wedgeCLM (e 2) (e 3) =
        l • wedgeCLM (e' 0) (e' 1) + l₁ • wedgeCLM (e' 2) (e' 3) by
      rw [hd 0 2 (by decide), hd 1 3 (by decide), hd 2 0 (by decide), hd 3 1 (by decide),
        add_comm]]
    exact proposition_sixvalues_first hm e' hl₂ ht

/-- **Proposition `pro:sixvalues`** (`CritPtsInfty4D_corrAA.tex:124-127`):
for any `i < j` and `l = l₁` or `l = l₂`, there is an unbounded sequence in
`AngularMomentumSubmanifold m L` approaching `asymptoticEnergy m i j l` strictly from below. -/
theorem proposition_sixvalues {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
    {l₁ l₂ : ℝ} (hl₁ : l₁ ≠ 0) (hl₂ : l₂ ≠ 0)
    {i j : Fin 3} (hij : i < j) {l : ℝ} (hl : l = l₁ ∨ l = l₂) :
    let L := l₁ • wedgeCLM (e 0) (e 1) + l₂ • wedgeCLM (e 2) (e 3)
    ∃ s : ℕ → AngularMomentumSubmanifold m L,
      ¬ Bornology.IsBounded (Set.range (fun n ↦ (s n).1.1)) ∧
        Tendsto (fun n ↦ ‖(s n).1.1‖) atTop atTop ∧
        (∀ n : ℕ, stateEnergy m (s n) < asymptoticEnergy m i j l) ∧
        Tendsto (fun n ↦ stateEnergy m (s n)) atTop (𝓝 (asymptoticEnergy m i j l)) :=
  proposition_sixvalues_of_skewNormalForm hm e hl₁ hl₂ rfl hij.ne hl

private lemma exists_wedge_sub (e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 4)) {c₁₂ c₁₃ c₂₃ : ℝ}
    (h12 : c₁₂ ≠ 0) : wedgeCLM (c₁₂⁻¹ • (c₁₂ • e₁ - c₂₃ • e₃)) (c₁₂ • e₂ + c₁₃ • e₃) =
      c₁₂ • wedgeCLM e₁ e₂ + c₁₃ • wedgeCLM e₁ e₃ + c₂₃ • wedgeCLM e₂ e₃ := by
  have h2 : wedgeCLM ((c₂₃ / c₁₂) • e₃) (c₁₂ • e₂ + c₁₃ • e₃) = -(c₂₃ • wedgeCLM e₂ e₃) := by
    simp only [map_add, map_smul, smul_apply, wedgeCLM_swap e₃ e₂, wedgeCLM_self e₃, smul_zero,
      add_zero, smul_neg, smul_smul, mul_div_cancel₀ _ h12]
  rw [show c₁₂⁻¹ • (c₁₂ • e₁ - c₂₃ • e₃) = e₁ - (c₂₃ / c₁₂) • e₃ by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h12, one_smul, smul_smul, div_eq_inv_mul],
    map_sub, sub_apply, h2, sub_neg_eq_add]; simp only [map_add, map_smul]
private lemma wedge_decomp_coords (e : Fin 4 → EuclideanSpace ℝ (Fin 4)) (c₁₂ c₁₃ c₂₃ : ℝ) :
    ∃ c d : EuclideanSpace ℝ (Fin 4), wedgeCLM c d = c₁₂ • wedgeCLM (e 1) (e 2) +
      c₁₃ • wedgeCLM (e 1) (e 3) + c₂₃ • wedgeCLM (e 2) (e 3) := by
  by_cases h12 : c₁₂ ≠ 0
  · exact ⟨_, _, exists_wedge_sub (e 1) (e 2) (e 3) h12⟩
  · obtain rfl := not_ne_iff.mp h12
    by_cases h13 : c₁₃ ≠ 0
    · refine ⟨c₁₃⁻¹ • (c₁₃ • e 1 + c₂₃ • e 2), c₁₃ • e 3, ?_⟩
      have hsub := exists_wedge_sub (e 1) (e 3) (e 2) h13 (c₁₃ := 0) (c₂₃ := -c₂₃)
      simp only [neg_smul, sub_neg_eq_add, zero_smul, add_zero, zero_add] at hsub ⊢
      rw [hsub, wedgeCLM_swap (e 3) (e 2)]; simp
    · obtain rfl := not_ne_iff.mp h13
      exact ⟨e 2, c₂₃ • e 3, by simp only [zero_smul, zero_add, map_smul]⟩
private lemma exists_wedge_add_wedge_eq (L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))) :
    ∃ a b c d : EuclideanSpace ℝ (Fin 4), wedgeCLM a b + wedgeCLM c d = L := by
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have h0 := B.eq_sum_bivectorCoord_smul_bivector L
  simp only [Module.Basis.bivector_def, ← wedgeCLM_apply] at h0
  obtain ⟨c, d, hcd⟩ := wedge_decomp_coords B (B.bivectorCoord 1 2 (by decide) L)
    (B.bivectorCoord 1 3 (by decide) L) (B.bivectorCoord 2 3 (by decide) L)
  refine ⟨B 0, B.bivectorCoord 0 1 (by decide) L • B 1 + B.bivectorCoord 0 2 (by decide) L • B 2 +
    B.bivectorCoord 0 3 (by decide) L • B 3, c, d, ?_⟩
  rw [hcd]; (conv_rhs => rw [h0]); simp only [map_add, map_smul, add_assoc]

/-- For every rank-4 bivector `L ∈ ⋀^2 ℝ⁴`, the angular-momentum level
`AngularMomentumSubmanifold m L` is nonempty. -/
theorem nonempty_angularMomentumSubmanifold {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    Nonempty (AngularMomentumSubmanifold m L) := by
  obtain ⟨a, b, c, d, hLab⟩ := exists_wedge_add_wedge_eq L
  let s0 := (jacobiCoordsEquiv hm).symm (a, b, c, d)
  have hJ : threeBodyAngularMomentum m s0.1.1 s0.1.2 = L := by
    rw [threeBodyAngularMomentum_jacobiCoordsEquiv_symm hm a b c d, hLab]
  exact ⟨⟨⟨s0, (mem_phaseSpace_iff).mpr (rankFour_implies_collisionFree hm
    (mem_centerOfMassSpace_iff.mp s0.2).1 (mem_centerOfMassSpace_iff.mp s0.2).2
    (hJ ▸ hL))⟩, hJ⟩⟩

/-- For every rank-4 bivector `L ∈ ⋀^2 ℝ⁴`, there exists a state on
`AngularMomentumSubmanifold m L` with strictly negative mechanical energy. -/
theorem exists_state_lt_zero {m : Fin 3 → ℝ} (hm : ∀ a, 0 < m a)
    {L : ⋀[ℝ]^2 (EuclideanSpace ℝ (Fin 4))} (hL : IsRankFourBivector L) :
    ∃ s : AngularMomentumSubmanifold m L, stateEnergy m s < 0 := by
  obtain ⟨s0⟩ := nonempty_angularMomentumSubmanifold hm hL
  let q0 := s0.1.1.1.1; let v0 := s0.1.1.1.2
  have hcom := mem_centerOfMassSpace_iff.mp s0.1.1.2
  have hcf0 : IsCollisionFree q0 := (mem_phaseSpace_iff).mp s0.1.2
  have hpot : 0 < newtonianPotential m q0 := newtonianPotential_pos hm (by decide) hcf0
  have hkin : 0 ≤ massNormSq m v0 := massNormSq_nonneg (fun a ↦ (hm a).le) v0
  let r : ℝ := (massNormSq m v0 + 1) / newtonianPotential m q0
  have hr : 0 < r := div_pos (by linarith) hpot
  let s : AngularMomentumSubmanifold m L :=
    ⟨⟨⟨(r • q0, r⁻¹ • v0), mem_centerOfMassSpace_iff.mpr
      ⟨by simp [q0, hcom.1], by simp [v0, hcom.2]⟩⟩,
      (mem_phaseSpace_iff).mpr (hcf0.smul hr.ne')⟩,
     by rw [threeBodyAngularMomentum_smul_inv hr.ne', s0.2]⟩
  refine ⟨s, ?_⟩; rw [stateEnergy_def, newtonianEnergy_def]
  change (1 / 2 : ℝ) * massNormSq m (r⁻¹ • v0) - newtonianPotential m (r • q0) < 0
  rw [massNormSq_smul, newtonianPotential_smul hr,
    show (1 / 2 : ℝ) * ((r⁻¹) ^ 2 * massNormSq m v0) - r⁻¹ * newtonianPotential m q0 =
      r⁻¹ * ((1 / 2 : ℝ) * massNormSq m v0 / (massNormSq m v0 + 1) - 1) *
        newtonianPotential m q0 by
      dsimp only [r]; field_simp [hpot.ne', (show massNormSq m v0 + 1 ≠ 0 by linarith)]]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (inv_pos.mpr hr)
    (by rw [sub_neg, div_lt_one (by linarith)]; linarith)) hpot

end Papers.arxiv_2309_14579

end
