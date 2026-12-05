module

public import Papers.arxiv_2302_12703.FacetCharacterization

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Reflexivity Characterization of Independence Polytopes

Proves that the independence polytope of a discrete polymatroid containing all canonical unit
vectors is reflexive up to parallel shift if and only if `ρ(X) = |X| + 1` for every `ρ`-closed and
`ρ`-inseparable subset `X`, together with the explicit `(-1, ..., -1)` centering shift and the
resulting irredundant facet presentation.

## Main declarations

- `Papers.arxiv_2302_12703.isReflexivePolytope_neg_ones_vadd`: sufficiency of
  `groundRank P A = A.card + 1` on `closedInseparable P`, showing that shifting by `(-1, ..., -1)`
  produces a centered reflexive polytope.
- `Papers.arxiv_2302_12703.isReflexiveUpToShift_independencePolytope_iff`: necessary and
  sufficient rank condition for `IsReflexiveUpToShift (independencePolytope P)`.
- `Papers.arxiv_2302_12703.IsDiscretePolymatroid.mem_independencePolytope_iff_of_reflexive`:
  facet inequality description `0 ≤ x_i` and `∑_{i ∈ A} x_i ≤ |A| + 1` (`A ∈ closedInseparable P`)
  of a reflexive independence polytope.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 1, Lemma
  at lines 295–298 and Equation  at lines 310–318), proving J. Herzog and T. Hibi,
  *Discrete polymatroids*, J. Algebraic Combin. 16 (2002), 239–268 (Theorem 7.3).

## Formalization Notes

None.
-/

public section

open Set Finset Function
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2302_12703

section ReflexiveCharacterization

/-- Explicit lattice-point sufficiency: if `groundRank P A = A.card + 1` for every
`A ∈ closedInseparable P`, then shifting `independencePolytope P` by `(-1, ..., -1)` yields a
centered reflexive polytope (`AlgebraicGeometry.IsReflexivePolytope`). -/
theorem isReflexivePolytope_neg_ones_vadd {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (hunit : ∀ i : Fin d, unitVec d i ∈ P)
    (hcond : ∀ A ∈ closedInseparable P, groundRank P A = A.card + 1) :
    AlgebraicGeometry.IsReflexivePolytope
      (AlgebraicGeometry.intToEuclidean d (fun _ ↦ (-1 : ℤ)) +ᵥ independencePolytope P) := by
  let v₀ : Fin d → ℤ := fun _ ↦ -1
  let v : EuclideanSpace ℝ (Fin d) := AlgebraicGeometry.intToEuclidean d v₀
  change AlgebraicGeometry.IsReflexivePolytope (v +ᵥ independencePolytope P)
  have hv_apply : ∀ i : Fin d, v i = -1 := fun i ↦ by simp [v, v₀]
  have hlat : AlgebraicGeometry.IsLatticePolytope (v +ᵥ independencePolytope P) := by
    refine ⟨(P.image natToInt).image (v₀ + ·), ?_⟩
    rw [AlgebraicGeometry.latticePolytope_def, Finset.coe_image, independencePolytope_def,
      AlgebraicGeometry.latticePolytope_def, ← convexHull_vadd]
    congr 1
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hz_eq⟩
      refine ⟨v₀ + z, ⟨z, hz, rfl⟩, ?_⟩
      rw [map_add, hz_eq]
      dsimp only [v]
      abel
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [map_add]
      dsimp only [v]
      abel
  have h1_int : (-v) ∈ interior (independencePolytope P) := by
    rw [hP.mem_interior_independencePolytope_iff]
    refine ⟨fun i ↦ by simp [hv_apply], fun A hAne ↦ ?_⟩
    have hle : A.card + 1 ≤ groundRank P A :=
      hP.card_add_one_le_groundRank_of_forall hunit
        (fun B hB ↦ (hcond B hB).ge) hAne
    have hsum : ∑ i ∈ A, (-v) i = (A.card : ℝ) := by simp [hv_apply]
    rw [hsum]
    exact_mod_cast (by omega : A.card < groundRank P A)
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (v +ᵥ independencePolytope P) := by
    have himg : (Homeomorph.addLeft v) '' interior (independencePolytope P) =
        interior ((Homeomorph.addLeft v) '' independencePolytope P) :=
      (Homeomorph.addLeft v).image_interior _
    have hset : (Homeomorph.addLeft v) '' independencePolytope P =
        v +ᵥ independencePolytope P := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩
    rw [hset] at himg
    rw [← himg]
    exact ⟨-v, h1_int, by simp⟩
  let T : Finset (Fin d → ℤ) :=
    insert 0 (Finset.univ.image (fun i : Fin d ↦ -Pi.single i (1 : ℤ)) ∪
      (closedInseparable P).image fun A i ↦ if i ∈ A then (1 : ℤ) else 0)
  have hpol_eq : InnerProductSpace.oneSidedPolar (AlgebraicGeometry.latticePolytope T) =
      v +ᵥ independencePolytope P := by
    ext x
    rw [AlgebraicGeometry.latticePolytope_def, InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      hP.mem_independencePolytope_iff_closedInseparable hunit]
    have hinner_single : ∀ i : Fin d,
        inner ℝ (AlgebraicGeometry.intToEuclidean d (-Pi.single i (1 : ℤ))) x = -x i := fun i ↦ by
      have heq : inner ℝ (AlgebraicGeometry.intToEuclidean d (Pi.single i (1 : ℤ))) x = x i := by
        rw [PiLp.inner_apply]
        have ht : ∀ j : Fin d, inner ℝ ((AlgebraicGeometry.intToEuclidean d
            (Pi.single i (1 : ℤ))) j) (x j) = if j = i then x i else 0 := fun j ↦ by
          rw [AlgebraicGeometry.intToEuclidean_apply]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [map_neg, inner_neg_left, heq]
    have hinner_ind : ∀ A : Finset (Fin d),
        inner ℝ (AlgebraicGeometry.intToEuclidean d fun i ↦ if i ∈ A then (1 : ℤ) else 0) x =
          ∑ i ∈ A, x i := fun A ↦ by
      rw [← inner_indVec_left, real_inner_comm]
      congr 1
      ext i
      simp [indVec_apply]
    constructor
    · intro hx
      refine ⟨fun i ↦ ?_, fun A hA ↦ ?_⟩
      · have hiT : (-Pi.single i (1 : ℤ)) ∈ T := Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        have hle := hx _ ⟨_, hiT, rfl⟩
        rw [hinner_single i] at hle
        simp only [PiLp.add_apply, PiLp.neg_apply, hv_apply, neg_neg]
        linarith
      · have hAT : (fun i ↦ if i ∈ A then (1 : ℤ) else 0) ∈ T := Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA))
        have hle := hx _ ⟨_, hAT, rfl⟩
        rw [hinner_ind A] at hle
        have hsum : ∑ i ∈ A, ((-v) + x) i = (A.card : ℝ) + ∑ i ∈ A, x i := by
          simp only [PiLp.add_apply, PiLp.neg_apply, hv_apply, neg_neg, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hrk : (groundRank P A : ℝ) = (A.card : ℝ) + 1 := by exact_mod_cast hcond A hA
        linarith
    · rintro ⟨hx_nn, hx_rk⟩ _ ⟨z, hz, rfl⟩
      simp only [Finset.mem_coe, T, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and] at hz
      rcases hz with rfl | ⟨i, rfl⟩ | ⟨A, hA, rfl⟩
      · simp
      · rw [hinner_single i]
        have h0 := hx_nn i
        simp only [PiLp.add_apply, PiLp.neg_apply, hv_apply, neg_neg] at h0
        linarith
      · rw [hinner_ind A]
        have hle := hx_rk A hA
        have hsum : ∑ i ∈ A, ((-v) + x) i = (A.card : ℝ) + ∑ i ∈ A, x i := by
          simp only [PiLp.add_apply, PiLp.neg_apply, hv_apply, neg_neg, Finset.sum_add_distrib,
            Finset.sum_const, nsmul_eq_mul, mul_one]
        have hrk : (groundRank P A : ℝ) = (A.card : ℝ) + 1 := by exact_mod_cast hcond A hA
        linarith
  have hpol_lat : AlgebraicGeometry.IsLatticePolytope
      (InnerProductSpace.oneSidedPolar (v +ᵥ independencePolytope P)) := by
    refine ⟨T, ?_⟩
    rw [← hpol_eq]
    have h0T : (0 : EuclideanSpace ℝ (Fin d)) ∈ AlgebraicGeometry.latticePolytope T := by
      have h0 := AlgebraicGeometry.intToEuclidean_mem_latticePolytope (S := T)
        (Finset.mem_insert_self (0 : Fin d → ℤ) _)
      rwa [map_zero] at h0
    exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      (AlgebraicGeometry.isClosed_latticePolytope T) (AlgebraicGeometry.convex_latticePolytope T)
      h0T
  have hfull_v : Convex.IsFullDimensional (v +ᵥ independencePolytope P) := by
    rw [Convex.isFullDimensional_iff]
    let e := AffineEquiv.vaddConst ℝ v
    have heimg : (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
        independencePolytope P = v +ᵥ independencePolytope P := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by simpa [e, vadd_eq_add, add_comm] using hyx⟩,
        fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by simpa [e, vadd_eq_add, add_comm] using hyx⟩⟩
    rw [← heimg, show (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ''
        independencePolytope P = e.toAffineMap '' independencePolytope P from rfl,
      ← AffineSubspace.map_span, Convex.isFullDimensional_iff.mp
        (isFullDimensional_independencePolytope hP hunit)]
    exact AffineSubspace.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
      ⟨e.symm x, trivial, e.apply_symm_apply x⟩⟩
  exact (isReflexivePolytope_iff_oneSidedPolar _).mpr
    ⟨hlat, hfull_v, h0_int, hpol_lat,
      (isReflexivePolytope_iff_oneSidedPolar _ |>.mp
        ⟨hlat, h0_int, by
          rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar]
          obtain ⟨S', hS'⟩ := hpol_lat
          refine ⟨S'.image Neg.neg, ?_⟩
          rw [hS', AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def,
            Finset.coe_image]
          have himg : AlgebraicGeometry.intToEuclidean d '' (Neg.neg '' (S' : Set (Fin d → ℤ))) =
              -(AlgebraicGeometry.intToEuclidean d '' (S' : Set (Fin d → ℤ))) := by
            ext y; simp only [Set.mem_image, Set.mem_neg]
            exact ⟨fun ⟨w, ⟨z, hz, hw⟩, hy⟩ ↦ ⟨z, hz, by rw [← hy, ← hw, map_neg, neg_neg]⟩,
              fun ⟨z, hz, hy⟩ ↦ ⟨-z, ⟨z, hz, rfl⟩, by rw [map_neg, hy, neg_neg]⟩⟩
          rw [himg]
          simpa [Set.image_neg_eq_neg] using AffineMap.image_convexHull
            (f := (-LinearMap.id : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).toAffineMap)
            (AlgebraicGeometry.intToEuclidean d '' (S' : Set (Fin d → ℤ)))⟩).2.2.2.2⟩

/-- Under `∀ i, unitVec d i ∈ P`, the independence polytope `independencePolytope P` is reflexive
up to parallel shift if and only if `groundRank P A = A.card + 1` for every `ρ`-closed and
`ρ`-inseparable subset `A ∈ closedInseparable P`. -/
theorem isReflexiveUpToShift_independencePolytope_iff {d : ℕ} {P : Finset (Fin d → ℕ)}
    (hP : IsDiscretePolymatroid P) (hunit : ∀ i : Fin d, unitVec d i ∈ P) :
    IsReflexiveUpToShift (independencePolytope P) ↔
      ∀ A ∈ closedInseparable P, groundRank P A = A.card + 1 := by
  refine ⟨fun hrefl A hA ↦ ?_, fun hcond ↦ isReflexiveUpToShift_iff.mpr
    ⟨isLatticePolytope_independencePolytope P, isFullDimensional_independencePolytope hP hunit,
      AlgebraicGeometry.intToEuclidean d (fun _ ↦ -1),
      isReflexivePolytope_neg_ones_vadd hP hunit hcond⟩⟩
  have hne : (independencePolytope P).Nonempty :=
    ⟨natToEuclidean 0, natToEuclidean_mem_independencePolytope hP.zero_mem⟩
  obtain ⟨v₀, hv₀⟩ := hrefl.exists_int_vadd hne
  let v : EuclideanSpace ℝ (Fin d) := AlgebraicGeometry.intToEuclidean d v₀
  let Q : Set (EuclideanSpace ℝ (Fin d)) := v +ᵥ independencePolytope P
  change AlgebraicGeometry.IsReflexivePolytope Q at hv₀
  obtain ⟨hQ_lat, _, h0Q, hpol_lat, _⟩ := (isReflexivePolytope_iff_oneSidedPolar Q).mp hv₀
  let Q' : Set (EuclideanSpace ℝ (Fin d)) := InnerProductSpace.oneSidedPolar Q
  obtain ⟨T', hT'⟩ := hpol_lat
  have hQ_poly : Convex.IsPolytope Q := by
    obtain ⟨S', hS'⟩ := hQ_lat
    exact ⟨S'.image (AlgebraicGeometry.intToEuclidean d), by
      rw [hS', Finset.coe_image, AlgebraicGeometry.latticePolytope_def]⟩
  have hv₀_eq : ∀ i : Fin d, v₀ i = -1 := fun i ↦ by
    have hfac : Convex.IsFacet Q (v +ᵥ coordFacet P i) :=
      (Convex.isFacet_vadd v (independencePolytope P) (coordFacet P i)).mpr
        (isFacet_coordFacet hP hunit i)
    obtain ⟨u, hu_ext, hu_df⟩ :=
      Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hQ_poly h0Q hfac
    have hu_in : u ∈ Convex.dualFace Q' (v +ᵥ coordFacet P i) := by
      rw [hu_df]; exact Set.mem_singleton u
    have hu_range : ∃ z : Fin d → ℤ, AlgebraicGeometry.intToEuclidean d z = u := by
      rw [hT', AlgebraicGeometry.latticePolytope_def] at hu_ext
      obtain ⟨z, -, hz⟩ := by simpa using extremePoints_convexHull_subset hu_ext
      exact ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := hu_range
    have hv_df : inner ℝ (v + 0) (AlgebraicGeometry.intToEuclidean d z) = 1 :=
      hu_in.2 (v + 0) ⟨0, (mem_coordFacet_iff hP i).mpr
        ⟨by simpa using natToEuclidean_mem_independencePolytope hP.zero_mem, by simp⟩, rfl⟩
    have hz_other : ∀ j : Fin d, j ≠ i → z j = 0 := fun j hji ↦ by
      have hjF : v + EuclideanSpace.single j (1 : ℝ) ∈ v +ᵥ coordFacet P i := by
        refine ⟨EuclideanSpace.single j (1 : ℝ), (mem_coordFacet_iff hP i).mpr
          ⟨by simpa using natToEuclidean_mem_independencePolytope (hunit j), ?_⟩, rfl⟩
        rw [← natToEuclidean_unitVec, natToEuclidean_apply, unitVec_apply]
        simp [hji.symm]
      have heq := hu_in.2 _ hjF
      rw [inner_add_left] at heq
      have hv0_eq1 : inner ℝ v (AlgebraicGeometry.intToEuclidean d z) = 1 := by
        simpa using hv_df
      have hej1 : inner ℝ (EuclideanSpace.single j (1 : ℝ))
          (AlgebraicGeometry.intToEuclidean d z) = (z j : ℝ) := by
        have h1 := inner_indVec_left (AlgebraicGeometry.intToEuclidean d z) {j}
        rw [real_inner_comm]
        simpa [AlgebraicGeometry.intToEuclidean_apply] using h1
      have hzj0 : (z j : ℝ) = 0 := by linarith
      exact_mod_cast hzj0
    have hprod : v₀ i * z i = 1 := by
      have h1 : inner ℝ v (AlgebraicGeometry.intToEuclidean d z) = 1 := by simpa using hv_df
      rw [AlgebraicGeometry.inner_intToEuclidean] at h1
      have hsum : ∑ k : Fin d, v₀ k * z k = v₀ i * z i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have h0 : ∑ k ∈ Finset.univ.erase i, v₀ k * z k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by simp [hz_other k (Finset.mem_erase.mp hk).1]
        omega
      rw [hsum] at h1
      exact_mod_cast h1
    have hzi_le0 : z i ≤ 0 := by
      have heiQ : v + EuclideanSpace.single i (1 : ℝ) ∈ Q :=
        ⟨EuclideanSpace.single i (1 : ℝ),
          by simpa using natToEuclidean_mem_independencePolytope (hunit i), rfl⟩
      have hle := InnerProductSpace.mem_oneSidedPolar.mp hu_in.1 _ heiQ
      rw [inner_add_left] at hle
      have hv0_eq1 : inner ℝ v (AlgebraicGeometry.intToEuclidean d z) = 1 := by
        simpa using hv_df
      have hei1 : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (AlgebraicGeometry.intToEuclidean d z) = (z i : ℝ) := by
        have h1 := inner_indVec_left (AlgebraicGeometry.intToEuclidean d z) {i}
        rw [real_inner_comm]
        simpa [AlgebraicGeometry.intToEuclidean_apply] using h1
      have hzi_r : (z i : ℝ) ≤ 0 := by linarith
      exact_mod_cast hzi_r
    have hcases := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod
    rcases hcases with ⟨_, hzi1⟩ | ⟨hv01, _⟩
    · omega
    · exact hv01
  have hv_apply : ∀ i : Fin d, v i = -1 := fun i ↦ by simp [v, hv₀_eq i]
  have hfacA : Convex.IsFacet Q (v +ᵥ rankFacet P A) :=
    (Convex.isFacet_vadd v (independencePolytope P) (rankFacet P A)).mpr
      (isFacet_rankFacet hP hunit hA)
  obtain ⟨w, hw_ext, hw_df⟩ :=
    Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hQ_poly h0Q hfacA
  have hw_in : w ∈ Convex.dualFace Q' (v +ᵥ rankFacet P A) := by
    rw [hw_df]; exact Set.mem_singleton w
  have hw_range : ∃ y : Fin d → ℤ, AlgebraicGeometry.intToEuclidean d y = w := by
    rw [hT', AlgebraicGeometry.latticePolytope_def] at hw_ext
    obtain ⟨y, -, hy⟩ := by simpa using extremePoints_convexHull_subset hw_ext
    exact ⟨y, hy⟩
  obtain ⟨y, rfl⟩ := hw_range
  have hw_orth : ∀ δ ∈ vectorSpan ℝ (rankFacet P A),
      inner ℝ δ (AlgebraicGeometry.intToEuclidean d y) = 0 := fun δ hδ ↦ by
    rw [vectorSpan_def] at hδ
    refine Submodule.span_induction (p := fun z _ ↦
      inner ℝ z (AlgebraicGeometry.intToEuclidean d y) = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hδ
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    dsimp only
    have h1 := hw_in.2 (v + x₁) ⟨x₁, hx₁, rfl⟩
    have h2 := hw_in.2 (v + x₂) ⟨x₂, hx₂, rfl⟩
    rw [vsub_eq_sub, inner_sub_left]
    rw [inner_add_left] at h1 h2
    linarith
  have hy_zero : ∀ j ∉ A, y j = 0 := fun j hjA ↦ by
    have hj_mem : EuclideanSpace.single j (1 : ℝ) ∈ vectorSpan ℝ (rankFacet P A) := by
      rw [vectorSpan_rankFacet hP hA, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_indVec_left]
      simp [← natToEuclidean_unitVec, hjA]
    have h0 := hw_orth _ hj_mem
    have h1 := inner_indVec_left (AlgebraicGeometry.intToEuclidean d y) {j}
    rw [real_inner_comm] at h1
    simp only [indVec_singleton, Finset.sum_singleton, AlgebraicGeometry.intToEuclidean_apply]
      at h1
    rw [h1] at h0
    exact_mod_cast h0
  obtain ⟨i₀, hi₀⟩ := closedInseparable_nonempty hA
  let c : ℤ := y i₀
  have hy_const : ∀ i ∈ A, y i = c := fun i hiA ↦ by
    have hdiff_mem : EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single i₀ (1 : ℝ) ∈
        vectorSpan ℝ (rankFacet P A) := by
      rw [vectorSpan_rankFacet hP hA, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_indVec_left]
      simp [← natToEuclidean_unitVec, hiA, hi₀]
    have h0 := hw_orth _ hdiff_mem
    have h1 : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (AlgebraicGeometry.intToEuclidean d y) =
        (y i : ℝ) := by
      have h' := inner_indVec_left (AlgebraicGeometry.intToEuclidean d y) {i}
      rw [real_inner_comm] at h'
      simpa [AlgebraicGeometry.intToEuclidean_apply] using h'
    have h2 : inner ℝ (EuclideanSpace.single i₀ (1 : ℝ)) (AlgebraicGeometry.intToEuclidean d y) =
        (c : ℝ) := by
      have h' := inner_indVec_left (AlgebraicGeometry.intToEuclidean d y) {i₀}
      rw [real_inner_comm] at h'
      simpa [AlgebraicGeometry.intToEuclidean_apply] using h'
    rw [inner_sub_left, h1, h2] at h0
    exact_mod_cast sub_eq_zero.mp h0
  obtain ⟨x₀, hx₀⟩ := rankFacet_nonempty hP A
  have hx₀_sum : ∑ i ∈ A, x₀ i = (groundRank P A : ℝ) := (mem_rankFacet_iff hP A).mp hx₀ |>.2
  have heq_dot : inner ℝ (v + x₀) (AlgebraicGeometry.intToEuclidean d y) = 1 :=
    hw_in.2 (v + x₀) ⟨x₀, hx₀, rfl⟩
  rw [PiLp.inner_apply] at heq_dot
  have heq_calc : (∑ i : Fin d, inner ℝ ((v + x₀) i) ((AlgebraicGeometry.intToEuclidean d y) i)) =
      (c : ℝ) * ((groundRank P A : ℝ) - (A.card : ℝ)) := by
    have hterm : ∀ i : Fin d, inner ℝ ((v + x₀) i) ((AlgebraicGeometry.intToEuclidean d y) i) =
        if i ∈ A then (c : ℝ) * (x₀ i - 1) else 0 := fun i ↦ by
      by_cases hiA : i ∈ A
      · rw [RCLike.inner_apply, conj_trivial, PiLp.add_apply, hv_apply,
          AlgebraicGeometry.intToEuclidean_apply, hy_const i hiA]
        simp only [hiA, ↓reduceIte]
        ring
      · rw [RCLike.inner_apply, conj_trivial, AlgebraicGeometry.intToEuclidean_apply,
          hy_zero i hiA]
        simp only [hiA, ↓reduceIte, Int.cast_zero, zero_mul]
    simp_rw [hterm, ← Finset.sum_filter]
    rw [show Finset.univ.filter (· ∈ A) = A by ext i; simp, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hx₀_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [heq_calc] at heq_dot
  have hprod_int : c * ((groundRank P A : ℤ) - (A.card : ℤ)) = 1 := by
    exact_mod_cast heq_dot
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hprod_int with ⟨_, h1⟩ | ⟨hcneg, hneg⟩
  · omega
  · exfalso
    by_cases hcard1 : A.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
      have h1 := one_le_groundRank_singleton hunit a
      simp only [Finset.card_singleton, Nat.cast_one] at hneg
      omega
    · have h0Q_mem : v ∈ Q :=
        ⟨0, by simpa using natToEuclidean_mem_independencePolytope hP.zero_mem, by simp⟩
      have hv_le := InnerProductSpace.mem_oneSidedPolar.mp hw_in.1 v h0Q_mem
      rw [PiLp.inner_apply] at hv_le
      have hterm0 : ∀ i : Fin d, inner ℝ (v i) ((AlgebraicGeometry.intToEuclidean d y) i) =
          if i ∈ A then (-c : ℝ) else 0 := fun i ↦ by
        by_cases hiA : i ∈ A
        · simp [hv_apply, hy_const i hiA, hiA]
        · simp [hy_zero i hiA, hiA]
      simp_rw [hterm0, ← Finset.sum_filter] at hv_le
      rw [show Finset.univ.filter (· ∈ A) = A by ext i; simp, Finset.sum_const,
        nsmul_eq_mul] at hv_le
      have hle_card : (A.card : ℝ) ≤ 1 := by simpa [hcneg] using hv_le
      have hcard_le1 : A.card ≤ 1 := by exact_mod_cast hle_card
      have hpos := (closedInseparable_nonempty hA).card_pos
      omega

/-- Irredundant facet inequality description of a reflexive independence polytope: when
`IsReflexiveUpToShift (independencePolytope P)`, a vector `x` belongs to `independencePolytope P`
if and only if `0 ≤ x i` for all `i` and `∑ i ∈ A, x i ≤ A.card + 1` for every
`A ∈ closedInseparable P`. -/
theorem IsDiscretePolymatroid.mem_independencePolytope_iff_of_reflexive
    {d : ℕ} {P : Finset (Fin d → ℕ)} (hP : IsDiscretePolymatroid P)
    (hrefl : IsReflexiveUpToShift (independencePolytope P)) {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ independencePolytope P ↔
      (∀ i : Fin d, 0 ≤ x i) ∧ ∀ A ∈ closedInseparable P, ∑ i ∈ A, x i ≤ (A.card : ℝ) + 1 := by
  have hunit := hP.unitVec_mem_of_isFullDimensional (isReflexiveUpToShift_iff.mp hrefl).2.1
  have hcond := (isReflexiveUpToShift_independencePolytope_iff hP hunit).mp hrefl
  rw [hP.mem_independencePolytope_iff_closedInseparable hunit]
  refine and_congr_right fun _ ↦ ⟨fun hx A hA ↦ ?_, fun hx A hA ↦ ?_⟩
  · have hle := hx A hA
    rw [hcond A hA, Nat.cast_add, Nat.cast_one] at hle
    exact hle
  · rw [hcond A hA, Nat.cast_add, Nat.cast_one]
    exact hx A hA

end ReflexiveCharacterization

end Papers.arxiv_2302_12703
