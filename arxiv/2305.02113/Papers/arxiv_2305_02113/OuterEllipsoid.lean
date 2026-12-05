module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LoewnerEllipsoidExt
public import Papers.arxiv_2305_02113.MetricPolytope

/-!
# Löwner–John Dilation Bounds, Outer Contact Theorem, and Outer Ellipsoid of the Metric Polytope

This module formalizes the outer Löwner–John geometry from Raziel Gartsman and Nati Linial,
*On the Löwner-John Ellipsoids of the Metric Polytope* (`arXiv:2305.02113`), building on the
general convex-body minimal-ellipsoid theory in `PaperLib.Geometry.MinimalEllipsoid.Basic` and
`PaperLib.Geometry.Convex.LoewnerEllipsoid`, together with the metric-polytope infrastructure in
`Papers.arxiv_2305_02113.MetricPolytope`.

## Main declarations

- **General Löwner–John dilation bounds (Fact 1.1)**:
  `lowner_john_dilation_one_le`, `lowner_john_dilation`,
  `not_lowner_john_strict_dilation_one`.
- **John's outer contact characterization (Theorem 2.1)**:
  `isMinimalEllipsoid_iff_unique_minimal_volume`,
  `sum_smul_rankOne_eq_id_iff_one_eq_sum_vecMulVec`,
  `john_outer_contact_rankOne`, `john_outer_contact`.
- **Outer Löwner–John ellipsoid of the metric polytope (Theorem 1.2)**:
  `outerCenter`, `outerCenter_def`, `outerCenter_apply`,
  `outerRadius`, `outerRadius_def`, `outerRadius_nonneg`,
  `outerRadius_pos`, `sq_outerRadius`, `outerEllipsoid`,
  `outerEllipsoid_def`, `mem_outerEllipsoid_iff`,
  `isEllipsoid_outerEllipsoid`, `center_outerEllipsoid`,
  `metricPolytope_subset_outerEllipsoid`, `dilateEllipsoid_outerEllipsoid`,
  `isMinimalEllipsoid_metricPolytope_outerEllipsoid`,
  `outerEllipsoid_unique_minimal_volume`,
  `dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid`,
  `dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid_subset`,
  `outer_main_shrink_factor_tight`, `outer_main`.

## Source correspondence

Source paper: Raziel Gartsman and Nati Linial, *On the Löwner-John Ellipsoids of the Metric
Polytope* (`arXiv:2305.02113`, `templateArxiv.tex`).

- Fact 1.1 (`\label{th:lowner_john_dilation}`, lines 100–106):
  `lowner_john_dilation_one_le` (`m ≥ 1`, non-strict),
  `lowner_john_dilation` (`m ≥ 2`, strict `⊂`),
  `not_lowner_john_strict_dilation_one` (1D sharpness witness).
- Theorem 2.1 (`\label{th:john_outer_contact}`, lines 171–179):
  `john_outer_contact_rankOne`, `john_outer_contact`.
- Theorem 1.2 (`\label{th:outer_main}`, lines 110–114 and 205–234):
  `outerCenter`, `outerRadius`, `outerEllipsoid`,
  `isMinimalEllipsoid_metricPolytope_outerEllipsoid`,
  `outerEllipsoid_unique_minimal_volume`,
  `dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid`,
  `dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid_subset`,
  `outer_main_shrink_factor_tight`, `outer_main`.

## Formalization Notes

- **Fact 1.1 (`\label{th:lowner_john_dilation}`, lines 100–106)**: The strict inclusions
  `K ⊂ m \mathcal{E}_{inner}` and `(1/m) \mathcal{E}_{outer} ⊂ K` fail at `m = 1` (for the unit
  ball `closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`, all four sets coincide). We separate the
  non-strict theorem for `1 ≤ m` (`lowner_john_dilation_one_le`) from the strict theorem for
  `2 ≤ m` (`lowner_john_dilation`) and give a compiling counterexample at `m = 1`
  (`not_lowner_john_strict_dilation_one`).
-/

namespace Convex.IsEllipsoid
export PaperLib.Convex.IsEllipsoid (center center_eq_of_eq)
end Convex.IsEllipsoid

public section

open Convex PaperLib.Convex InnerProductSpace MeasureTheory Metric Module Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_02113

/-! ### General Löwner–John Existence, Uniqueness, and Dilation Bounds -/

section LownerJohnDilation

private theorem nontrivial_euclideanSpace_fin {m : ℕ} [NeZero m] :
    Nontrivial (EuclideanSpace ℝ (Fin m)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩ 1, fun h ↦ ?_⟩⟩
  have hc := congrArg (fun x : EuclideanSpace ℝ (Fin m) ↦
    x.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) h
  norm_num at hc

/-- **Löwner–John existence, uniqueness, and non-strict dilation inclusions (`m ≥ 1`).**
Every full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin m)` (`[NeZero m]`) admits a unique
maximal-volume inscribed ellipsoid `E_in` (which is `IsJohnEllipsoid K E_in` and satisfies
`K ⊆ dilateEllipsoid (m : ℝ) E_in`) and a unique minimal-volume circumscribed ellipsoid `E_out`
(which is `IsMinimalEllipsoid K E_out` and satisfies `dilateEllipsoid (m : ℝ)⁻¹ E_out ⊆ K`). -/
theorem lowner_john_dilation_one_le {m : ℕ} [NeZero m] {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsConvexBody K) :
    (∃ E_in : Set (EuclideanSpace ℝ (Fin m)),
      IsJohnEllipsoid K E_in ∧ IsEllipsoid E_in ∧ E_in ⊆ K ∧
      (∀ S, IsEllipsoid S → S ⊆ K → volume.real S ≤ volume.real E_in) ∧
      (∀ S, IsEllipsoid S → S ⊆ K → volume.real E_in ≤ volume.real S → S = E_in) ∧
      K ⊆ dilateEllipsoid (m : ℝ) E_in) ∧
    (∃ E_out : Set (EuclideanSpace ℝ (Fin m)),
      IsMinimalEllipsoid K E_out ∧ IsEllipsoid E_out ∧ K ⊆ E_out ∧
      (∀ S, IsEllipsoid S → K ⊆ S → volume.real E_out ≤ volume.real S) ∧
      (∀ S, IsEllipsoid S → K ⊆ S → volume.real S ≤ volume.real E_out → S = E_out) ∧
      dilateEllipsoid (m : ℝ)⁻¹ E_out ⊆ K) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin m)) := nontrivial_euclideanSpace_fin
  obtain ⟨E_in, hEin, -⟩ := existsUnique_isJohnEllipsoid hK.convex hK.isCompact hK.nonempty_interior
  obtain ⟨hEin_ell, hEin_sub, hEin_max⟩ :=
    (isJohnEllipsoid_iff_maximal_volume volume K E_in).1 hEin
  have hEin_uniq :
      ∀ S, IsEllipsoid S → S ⊆ K → volume.real E_in ≤ volume.real S → S = E_in := by
    intro S hS hSK hvol
    have hSJ : IsJohnEllipsoid K S :=
      (isJohnEllipsoid_iff_maximal_volume volume K S).2
        ⟨hS, hSK, fun S' hS' hS'K ↦ (hEin_max S' hS' hS'K).trans hvol⟩
    exact hSJ.eq_of_isJohnEllipsoid hK.convex hEin
  have hEin_dil : K ⊆ dilateEllipsoid (m : ℝ) E_in := by
    simpa [finrank_euclideanSpace_fin] using hEin.subset_dilateEllipsoid_finrank hK
  obtain ⟨E_out, hEout, -⟩ :=
    existsUnique_isMinimalEllipsoid_of_isCompact hK.isCompact hK.nonempty_interior
  obtain ⟨hEout_ell, hsub_Eout, hEout_min⟩ :=
    (isMinimalEllipsoid_iff_minimal_volume volume K E_out).1 hEout
  have hEout_uniq :
      ∀ S, IsEllipsoid S → K ⊆ S → volume.real S ≤ volume.real E_out → S = E_out := by
    intro S hS hKS hvol
    have hSL : IsMinimalEllipsoid K S :=
      (isMinimalEllipsoid_iff_minimal_volume volume K S).2
        ⟨hS, hKS, fun S' hS' hKS' ↦ hvol.trans (hEout_min S' hS' hKS')⟩
    exact hSL.eq_of_isMinimalEllipsoid hEout
  have hEout_dil : dilateEllipsoid (m : ℝ)⁻¹ E_out ⊆ K := by
    simpa [finrank_euclideanSpace_fin] using
      Convex.IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_subset hK hEout
  exact ⟨⟨E_in, hEin, hEin_ell, hEin_sub, hEin_max, hEin_uniq, hEin_dil⟩,
    ⟨E_out, hEout, hEout_ell, hsub_Eout, hEout_min, hEout_uniq, hEout_dil⟩⟩

/-- **Löwner–John existence, uniqueness, and strict dilation inclusions (`2 ≤ m`).**
Every full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin m)` with `2 ≤ m` admits a unique
maximal-volume inscribed ellipsoid `E_in` with `E_in ⊆ K ⊂ dilateEllipsoid (m : ℝ) E_in` and a
unique minimal-volume circumscribed ellipsoid `E_out` with
`dilateEllipsoid (m : ℝ)⁻¹ E_out ⊂ K ⊆ E_out`. -/
theorem lowner_john_dilation {m : ℕ} (hm : 2 ≤ m) {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK : IsConvexBody K) :
    (∃ E_in : Set (EuclideanSpace ℝ (Fin m)),
      IsJohnEllipsoid K E_in ∧ IsEllipsoid E_in ∧ E_in ⊆ K ∧
      (∀ S, IsEllipsoid S → S ⊆ K → volume.real S ≤ volume.real E_in) ∧
      (∀ S, IsEllipsoid S → S ⊆ K → volume.real E_in ≤ volume.real S → S = E_in) ∧
      K ⊂ dilateEllipsoid (m : ℝ) E_in) ∧
    (∃ E_out : Set (EuclideanSpace ℝ (Fin m)),
      IsMinimalEllipsoid K E_out ∧ IsEllipsoid E_out ∧ K ⊆ E_out ∧
      (∀ S, IsEllipsoid S → K ⊆ S → volume.real E_out ≤ volume.real S) ∧
      (∀ S, IsEllipsoid S → K ⊆ S → volume.real S ≤ volume.real E_out → S = E_out) ∧
      dilateEllipsoid (m : ℝ)⁻¹ E_out ⊂ K) := by
  have hm0 : NeZero m := ⟨by omega⟩
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    simpa [finrank_euclideanSpace_fin] using hm
  obtain ⟨⟨E_in, hEin, hEin_ell, hEin_sub, hEin_max, hEin_uniq, -⟩,
    ⟨E_out, hEout, hEout_ell, hsub_Eout, hEout_min, hEout_uniq, -⟩⟩ :=
    lowner_john_dilation_one_le hK
  have hEin_sdil : K ⊂ dilateEllipsoid (m : ℝ) E_in := by
    have h := hEin.ssubset_dilateEllipsoid_finrank hdim hK
    rwa [finrank_euclideanSpace_fin] at h
  have hEout_sdil : dilateEllipsoid (m : ℝ)⁻¹ E_out ⊂ K := by
    have h := Convex.IsMinimalEllipsoid.dilateEllipsoid_inv_finrank_ssubset hdim hK hEout
    rwa [finrank_euclideanSpace_fin] at h
  exact ⟨⟨E_in, hEin, hEin_ell, hEin_sub, hEin_max, hEin_uniq, hEin_sdil⟩,
    ⟨E_out, hEout, hEout_ell, hsub_Eout, hEout_min, hEout_uniq, hEout_sdil⟩⟩

/-- **Sharpness of `2 ≤ m` for strict Löwner–John inclusions.** At `m = 1`, the closed unit ball
`Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1` is a full-dimensional convex body equal to
both its unique John ellipsoid and its unique Löwner ellipsoid and fixed under `1`-dilation, so the
strict inclusions `⊂` fail. -/
theorem not_lowner_john_strict_dilation_one :
    IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    IsJohnEllipsoid (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    IsMinimalEllipsoid (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
    (∀ E_in : Set (EuclideanSpace ℝ (Fin 1)),
      IsJohnEllipsoid (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) E_in →
      ¬ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊂ dilateEllipsoid (1 : ℝ) E_in)) ∧
    (∀ E_out : Set (EuclideanSpace ℝ (Fin 1)),
      IsMinimalEllipsoid (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) E_out →
      ¬ (dilateEllipsoid (1 : ℝ)⁻¹ E_out ⊂
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)) := by
  obtain ⟨hbody, hloew, -, hnot_loew⟩ := dilateEllipsoid_inv_finrank_closedBall_euclideanSpace_one
  obtain ⟨-, hjohn, -, hnot_john⟩ := dilateEllipsoid_finrank_closedBall_euclideanSpace_one
  refine ⟨hbody, hjohn, hloew, fun E_in hEin ↦ ?_, fun E_out hEout ↦ ?_⟩
  · obtain rfl := hEin.eq_of_isJohnEllipsoid hbody.convex hjohn
    rw [finrank_euclideanSpace_fin, Nat.cast_one] at hnot_john
    exact hnot_john
  · obtain rfl := hEout.eq_of_isMinimalEllipsoid hloew
    rw [finrank_euclideanSpace_fin, Nat.cast_one] at hnot_loew
    exact hnot_loew

end LownerJohnDilation

/-! ### John's Outer Contact Characterization -/

section JohnOuterContact

/-- For any set `K` in a finite-dimensional real inner product space and any additive Haar measure
`μ`, `S` is a minimal circumscribed ellipsoid of `K` if and only if `S` is the unique
minimal-volume ellipsoid containing `K`. -/
theorem isMinimalEllipsoid_iff_unique_minimal_volume {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {K S : Set E} :
    IsMinimalEllipsoid K S ↔
      IsEllipsoid S ∧ K ⊆ S ∧
      (∀ S', IsEllipsoid S' → K ⊆ S' → μ.real S ≤ μ.real S') ∧
      (∀ S', IsEllipsoid S' → K ⊆ S' → μ.real S' ≤ μ.real S → S' = S) := by
  refine ⟨fun hS ↦ ?_, fun ⟨hS_ell, hKS, hmin, _⟩ ↦
    (isMinimalEllipsoid_iff_minimal_volume μ K S).2 ⟨hS_ell, hKS, hmin⟩⟩
  obtain ⟨hS_ell, hKS, hmin⟩ := (isMinimalEllipsoid_iff_minimal_volume μ K S).1 hS
  refine ⟨hS_ell, hKS, hmin, fun S' hS' hKS' hvol ↦ ?_⟩
  have hS'L : IsMinimalEllipsoid K S' :=
    (isMinimalEllipsoid_iff_minimal_volume μ K S').2
      ⟨hS', hKS', fun S'' hS'' hKS'' ↦ hvol.trans (hmin S'' hS'' hKS'')⟩
  exact hS'L.eq_of_isMinimalEllipsoid hS

/-- Equivalence between a weighted sum of rank-one operators equaling the identity on
`EuclideanSpace ℝ ι` and the corresponding weighted sum of outer-product matrices equaling
`1 : Matrix ι ι ℝ`. -/
theorem sum_smul_rankOne_eq_id_iff_one_eq_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (u : Fin m → EuclideanSpace ℝ ι) (lam : Fin m → ℝ) :
    ∑ i, lam i • rankOne ℝ (u i) (u i) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) ↔
      (1 : Matrix ι ι ℝ) =
        ∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp := by
  constructor
  · intro hid
    ext j k
    have hj := congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp j)
      (DFunLike.congr_fun hid (EuclideanSpace.single k (1 : ℝ)))
    simp only [_root_.sum_apply, _root_.smul_apply, rankOne_apply, ContinuousLinearMap.id_apply,
      PiLp.single_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply] at hj ⊢
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk : ⟪u i, EuclideanSpace.single k (1 : ℝ)⟫_ℝ = (u i).ofLp k := by
      rw [real_inner_comm, EuclideanSpace.inner_single_left]
      simp
    rw [hk]
    ring
  · intro hmat
    apply ContinuousLinearMap.coe_injective
    ext x j
    have hcoord (k : ι) :
        (1 : Matrix ι ι ℝ) j k =
          ∑ i, lam i * ((u i).ofLp j * (u i).ofLp k) := by
      have hk := congrFun (congrFun hmat j) k
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] using hk
    simp only [ContinuousLinearMap.coe_coe, _root_.sum_apply, _root_.smul_apply, rankOne_apply,
      ContinuousLinearMap.id_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hinner (i : Fin m) : ⟪u i, x⟫_ℝ = ∑ k, (u i).ofLp k * x.ofLp k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    simp_rw [hinner]
    calc ∑ i, lam i * ((∑ k, (u i).ofLp k * x.ofLp k) * (u i).ofLp j)
        = ∑ i, ∑ k, lam i * ((u i).ofLp j * (u i).ofLp k) * x.ofLp k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ∑ k, (∑ i, lam i * ((u i).ofLp j * (u i).ofLp k)) * x.ofLp k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
      _ = ∑ k, (1 : Matrix ι ι ℝ) j k * x.ofLp k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hcoord k]
      _ = x.ofLp j := by simp [Matrix.one_apply]

/-- **John's outer contact characterization (`rankOne` operator form).** For a convex body
`K ⊆ closedBall 0 1` in `EuclideanSpace ℝ (Fin N)`, `closedBall 0 1` is the minimal ellipsoid of
`K` iff there exist `m ≥ N` contact points `u i ∈ frontier K ∩ frontier (closedBall 0 1)` and
weights `lam i > 0` satisfying `∑ i, lam i • u i = 0` and
`∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))`. -/
theorem john_outer_contact_rankOne {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsConvexBody K) (hsub : K ⊆ Metric.closedBall 0 1) :
    IsMinimalEllipsoid K (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ↔
      ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin N)) (lam : Fin m → ℝ),
        N ≤ m ∧
        (∀ i, u i ∈ frontier K ∩ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) ∧
        (∀ i, 0 < lam i) ∧
        (∑ i, lam i • u i = 0) ∧
        ∑ i, lam i • rankOne ℝ (u i) (u i) =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  simpa [finrank_euclideanSpace_fin] using
    isMinimalEllipsoid_closedBall_one_iff_exists_contact hK hsub

/-- **John's outer contact characterization.** For a convex body `K ⊆ closedBall 0 1` in
`EuclideanSpace ℝ (Fin N)`, `closedBall 0 1` is the unique minimal-volume ellipsoid containing `K`
if and only if there exist `m ≥ N` contact points `u i ∈ frontier K ∩ frontier (closedBall 0 1)`
and positive weights `lam i > 0` such that `∑ i, lam i • u i = 0` and
`(1 : Matrix (Fin N) (Fin N) ℝ) = ∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp`. -/
theorem john_outer_contact {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsConvexBody K) (hsub : K ⊆ Metric.closedBall 0 1) :
    (IsEllipsoid (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ∧
      K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 ∧
      (∀ S', IsEllipsoid S' → K ⊆ S' →
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) ≤ volume.real S') ∧
      (∀ S', IsEllipsoid S' → K ⊆ S' →
        volume.real S' ≤ volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) →
        S' = Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) ↔
    ∃ (m : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin N)) (lam : Fin m → ℝ),
      N ≤ m ∧
      (∀ i, u i ∈ frontier K ∩ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) ∧
      (∀ i, 0 < lam i) ∧
      (∑ i, lam i • u i = 0) ∧
      (1 : Matrix (Fin N) (Fin N) ℝ) =
        ∑ i, lam i • Matrix.vecMulVec (u i).ofLp (u i).ofLp := by
  rw [← isMinimalEllipsoid_iff_unique_minimal_volume volume,
    john_outer_contact_rankOne hK hsub]
  refine exists_congr fun m ↦ exists_congr fun u ↦ exists_congr fun lam ↦ ?_
  simp only [sum_smul_rankOne_eq_id_iff_one_eq_sum_vecMulVec]

end JohnOuterContact

/-! ### Outer Löwner–John Ellipsoid of the Metric Polytope -/

section OuterEllipsoidDef

/-- Center `(1/2, ..., 1/2)` of the outer Löwner–John ellipsoid of `metricPolytope n`. -/
noncomputable def outerCenter (n : ℕ) : PairSpace n := constVec n (1 / 2)

/-- Definitional unfolding of `outerCenter`. -/
theorem outerCenter_def (n : ℕ) : outerCenter n = constVec n (1 / 2) := by rfl

/-- Coordinate evaluation of `outerCenter`. -/
@[simp, grind =]
theorem outerCenter_apply (n : ℕ) (e : UnorderedPair n) :
    (outerCenter n).ofLp e = 1 / 2 := by
  rw [outerCenter_def, constVec_apply]

/-- Radius `√(n.choose 2) / 2` of the outer Löwner–John ellipsoid of `metricPolytope n`. -/
noncomputable def outerRadius (n : ℕ) : ℝ := √(n.choose 2 : ℝ) / 2

/-- Definitional unfolding of `outerRadius`. -/
theorem outerRadius_def (n : ℕ) : outerRadius n = √(n.choose 2 : ℝ) / 2 := by rfl

/-- Nonnegativity of `outerRadius`. -/
theorem outerRadius_nonneg (n : ℕ) : 0 ≤ outerRadius n := by
  rw [outerRadius_def]; positivity

/-- Strict positivity of `outerRadius` for `2 ≤ n`. -/
theorem outerRadius_pos {n : ℕ} (hn : 2 ≤ n) : 0 < outerRadius n := by
  rw [outerRadius_def]
  have hch : (0 : ℝ) < n.choose 2 := Nat.cast_pos.2 (Nat.choose_pos hn)
  positivity

/-- Square of `outerRadius`: `(outerRadius n) ^ 2 = n.choose 2 / 4`. -/
theorem sq_outerRadius (n : ℕ) : outerRadius n ^ 2 = (n.choose 2 : ℝ) / 4 := by
  rw [outerRadius_def, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring

/-- The outer Löwner–John ellipsoid `closedBall (outerCenter n) (outerRadius n)` of
`metricPolytope n`. -/
noncomputable def outerEllipsoid (n : ℕ) : Set (PairSpace n) :=
  Metric.closedBall (outerCenter n) (outerRadius n)

/-- Definitional unfolding of `outerEllipsoid`. -/
theorem outerEllipsoid_def (n : ℕ) :
    outerEllipsoid n = Metric.closedBall (outerCenter n) (outerRadius n) := by rfl

/-- Membership characterization for `outerEllipsoid`. -/
@[simp, grind =]
theorem mem_outerEllipsoid_iff {n : ℕ} {x : PairSpace n} :
    x ∈ outerEllipsoid n ↔ ‖x - outerCenter n‖ ≤ outerRadius n := by
  rw [outerEllipsoid_def, Metric.mem_closedBall, dist_eq_norm]

/-- For `2 ≤ n`, `outerEllipsoid n` is an affine ellipsoid. -/
theorem isEllipsoid_outerEllipsoid {n : ℕ} (hn : 2 ≤ n) :
    IsEllipsoid (outerEllipsoid n) := by
  rw [outerEllipsoid_def]
  exact isEllipsoid_closedBall (outerCenter n) (outerRadius_pos hn)

/-- For `2 ≤ n`, the canonical center of `outerEllipsoid n` is `outerCenter n`. -/
@[simp]
theorem center_outerEllipsoid {n : ℕ} (hn : 2 ≤ n) :
    (isEllipsoid_outerEllipsoid hn).center = outerCenter n :=
  ((isEllipsoid_outerEllipsoid hn).center_eq_of_eq
    (isEllipsoid_closedBall (outerCenter n) (outerRadius_pos hn)) (outerEllipsoid_def n)).trans
    (IsEllipsoid.center_closedBall (outerCenter n) (outerRadius_pos hn))

/-- The metric polytope `metricPolytope n` is contained in `outerEllipsoid n`. -/
theorem metricPolytope_subset_outerEllipsoid (n : ℕ) :
    metricPolytope n ⊆ outerEllipsoid n := by
  rw [outerEllipsoid_def, outerCenter_def, outerRadius_def]
  exact metricPolytope_subset_closedBall_half n

/-- Homothetic dilation of `outerEllipsoid n` by `r > 0` is the concentric ball of radius
`r * outerRadius n`. -/
theorem dilateEllipsoid_outerEllipsoid {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r) :
    dilateEllipsoid r (outerEllipsoid n) =
      Metric.closedBall (outerCenter n) (r * outerRadius n) := by
  rw [outerEllipsoid_def]
  exact dilateEllipsoid_closedBall (outerCenter n) (outerRadius_pos hn) hr

end OuterEllipsoidDef

section OuterMainProof

private noncomputable def signCut (n : ℕ) (S : Finset (Fin n)) : PairSpace n :=
  WithLp.toLp 2 (fun e ↦ if (e.1 ∩ S).card = 1 then (1 : ℝ) else -1)

private theorem signCut_apply (n : ℕ) (S : Finset (Fin n)) (e : UnorderedPair n) :
    (signCut n S).ofLp e = if (e.1 ∩ S).card = 1 then 1 else -1 := rfl

private theorem signCut_eq_two_mul_cutMetric_sub_constVec (n : ℕ) (S : Finset (Fin n)) :
    signCut n S = (2 : ℝ) • cutMetric n S - constVec n 1 := by
  ext e
  rw [signCut_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, cutMetric_apply, constVec_apply]
  split_ifs <;> norm_num

private theorem norm_sq_signCut (n : ℕ) (S : Finset (Fin n)) :
    ‖signCut n S‖ ^ 2 = (n.choose 2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (e : UnorderedPair n) : ‖(signCut n S).ofLp e‖ ^ 2 = 1 := by
    rw [signCut_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> norm_num
  simp only [hterm, Finset.sum_const, Finset.card_univ, card_unorderedPair, nsmul_eq_mul, mul_one]

private abbrev CutSet (n : ℕ) (hn : 0 < n) : Type :=
  {S : Finset (Fin n) // (⟨0, hn⟩ : Fin n) ∈ S}

private instance instNonemptyCutSet (n : ℕ) (hn : 0 < n) : Nonempty (CutSet n hn) :=
  ⟨⟨Finset.univ, Finset.mem_univ _⟩⟩

private def toggleCut {n : ℕ} {hn : 0 < n} (v : Fin n) (hv : v ≠ ⟨0, hn⟩) :
    CutSet n hn ≃ CutSet n hn where
  toFun S := ⟨symmDiff S.1 {v}, by
    rw [Finset.mem_symmDiff]
    exact Or.inl ⟨S.2, by simp [hv.symm]⟩⟩
  invFun S := ⟨symmDiff S.1 {v}, by
    rw [Finset.mem_symmDiff]
    exact Or.inl ⟨S.2, by simp [hv.symm]⟩⟩
  left_inv S := Subtype.ext (by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto)
  right_inv S := Subtype.ext (by
    ext x; simp only [Finset.mem_symmDiff, Finset.mem_singleton]; tauto)

private theorem toggleCut_val {n : ℕ} {hn : 0 < n} (v : Fin n) (hv : v ≠ ⟨0, hn⟩)
    (S : CutSet n hn) : (toggleCut v hv S).1 = symmDiff S.1 {v} := rfl

private theorem card_inter_mkPair_eq_one_iff {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (A : Finset (Fin n)) :
    ((mkPair hab).1 ∩ A).card = 1 ↔ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) := by
  rw [mkPair_val]
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
  · simp [Finset.insert_inter_of_mem, Finset.card_pair hab, ha, hb]
  · simp [Finset.insert_inter_of_mem, Finset.singleton_inter_of_notMem, ha, hb]
  · simp [Finset.insert_inter_of_notMem, ha, hb]
  · simp [Finset.insert_inter_of_notMem, Finset.singleton_inter_of_notMem, ha, hb]

private theorem neg_ite_flip {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) :
    (if p then (1 : ℝ) else -1) = -(if q then 1 else -1) := by
  by_cases hp : p <;> by_cases hq : q
  · exact absurd hq (h.1 hp)
  · simp [hp, hq]
  · simp [hp, hq]
  · exact absurd (h.2 hq) hp

private theorem signCut_toggle_mem {n : ℕ} {hn : 0 < n} {v : Fin n} (hv : v ≠ ⟨0, hn⟩)
    (S : CutSet n hn) {e : UnorderedPair n} (hve : v ∈ e.1) :
    (signCut n (toggleCut v hv S).1).ofLp e = -(signCut n S.1).ofLp e := by
  obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  have hvij : v = i ∨ v = j := (mem_mkPair_iff hij).1 hve
  have hflip {a b : Fin n} (hab : a ≠ b) (hva : v = a) :
      ((mkPair hab).1 ∩ symmDiff S.1 {v}).card = 1 ↔ ((mkPair hab).1 ∩ S.1).card ≠ 1 := by
    subst hva
    rw [card_inter_mkPair_eq_one_iff hab, ne_eq, card_inter_mkPair_eq_one_iff hab]
    simp only [Finset.mem_symmDiff, Finset.mem_singleton, hab.symm, not_or, not_and,
      Decidable.not_not]
    by_cases hvS : v ∈ S.1 <;> by_cases hbS : b ∈ S.1 <;> simp [hvS, hbS]
  rw [signCut_apply, toggleCut_val, signCut_apply]
  rcases hvij with hvi | hvj
  · exact neg_ite_flip (hflip hij hvi)
  · rw [mkPair_comm hij]
    exact neg_ite_flip (hflip hij.symm hvj)

private theorem signCut_toggle_notMem {n : ℕ} {hn : 0 < n} {v : Fin n} (hv : v ≠ ⟨0, hn⟩)
    (S : CutSet n hn) {e : UnorderedPair n} (hve : v ∉ e.1) :
    (signCut n (toggleCut v hv S).1).ofLp e = (signCut n S.1).ofLp e := by
  rw [signCut_apply, toggleCut_val, signCut_apply]
  have hinter : e.1 ∩ symmDiff S.1 {v} = e.1 ∩ S.1 := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_singleton]
    refine ⟨fun ⟨hxe, hxs⟩ ↦ ⟨hxe, ?_⟩, fun ⟨hxe, hxS⟩ ↦ ⟨hxe, Or.inl ⟨hxS, ?_⟩⟩⟩
    · rcases hxs with ⟨hxS, -⟩ | ⟨rfl, -⟩
      · exact hxS
      · exact absurd hxe hve
    · rintro rfl; exact hve hxe
  rw [hinter]

private theorem sum_signCut_eq_zero {n : ℕ} (hn : 0 < n) (e : UnorderedPair n) :
    ∑ S : CutSet n hn, (signCut n S.1).ofLp e = 0 := by
  have hne : (e.1.erase ⟨0, hn⟩).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.pred_card_le_card_erase (s := e.1) (a := ⟨0, hn⟩)
    rw [e.2] at hle
    omega
  obtain ⟨v, hv⟩ := hne
  have hve : v ∈ e.1 := Finset.mem_of_mem_erase hv
  have hv0 : v ≠ ⟨0, hn⟩ := Finset.ne_of_mem_erase hv
  set T : ℝ := ∑ S : CutSet n hn, (signCut n S.1).ofLp e
  have hT : T = -T := by
    calc T = ∑ S : CutSet n hn, (signCut n (toggleCut v hv0 S).1).ofLp e :=
          (Equiv.sum_comp (toggleCut v hv0) (fun S : CutSet n hn ↦ (signCut n S.1).ofLp e)).symm
      _ = ∑ S : CutSet n hn, -(signCut n S.1).ofLp e :=
          Finset.sum_congr rfl fun S _ ↦ signCut_toggle_mem hv0 S hve
      _ = -T := by rw [Finset.sum_neg_distrib]
  linarith

private theorem sum_signCut_mul_eq_zero {n : ℕ} (hn : 0 < n) {e f : UnorderedPair n}
    (hef : e ≠ f) :
    ∑ S : CutSet n hn, (signCut n S.1).ofLp e * (signCut n S.1).ofLp f = 0 := by
  have exists_toggle_vertex : ∃ v : Fin n, v ≠ ⟨0, hn⟩ ∧
      ((v ∈ e.1 ∧ v ∉ f.1) ∨ (v ∈ f.1 ∧ v ∉ e.1)) := by
    have h1 : (e.1 \ f.1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hef (Subtype.ext (Finset.eq_of_subset_of_card_le hempty (by rw [e.2, f.2])))
    have h2 : (f.1 \ e.1).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hef.symm (Subtype.ext (Finset.eq_of_subset_of_card_le hempty (by rw [e.2, f.2])))
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [Finset.mem_sdiff] at ha hb
    by_cases ha0 : a = ⟨0, hn⟩
    · refine ⟨b, fun hb0 ↦ ?_, Or.inr hb⟩
      exact ha.2 (ha0.symm ▸ hb0 ▸ hb.1)
    · exact ⟨a, ha0, Or.inl ha⟩
  obtain ⟨v, hv0, hmem⟩ := exists_toggle_vertex
  set T : ℝ := ∑ S : CutSet n hn, (signCut n S.1).ofLp e * (signCut n S.1).ofLp f
  have hflip (S : CutSet n hn) :
      (signCut n (toggleCut v hv0 S).1).ofLp e * (signCut n (toggleCut v hv0 S).1).ofLp f =
        -((signCut n S.1).ofLp e * (signCut n S.1).ofLp f) := by
    rcases hmem with ⟨hve, hvf⟩ | ⟨hvf, hve⟩
    · rw [signCut_toggle_mem hv0 S hve, signCut_toggle_notMem hv0 S hvf]; ring
    · rw [signCut_toggle_notMem hv0 S hve, signCut_toggle_mem hv0 S hvf]; ring
  have hT : T = -T := by
    calc T = ∑ S : CutSet n hn,
          (signCut n (toggleCut v hv0 S).1).ofLp e *
            (signCut n (toggleCut v hv0 S).1).ofLp f :=
          (Equiv.sum_comp (toggleCut v hv0)
            (fun S : CutSet n hn ↦ (signCut n S.1).ofLp e * (signCut n S.1).ofLp f)).symm
      _ = ∑ S : CutSet n hn, -((signCut n S.1).ofLp e * (signCut n S.1).ofLp f) :=
          Finset.sum_congr rfl fun S _ ↦ hflip S
      _ = -T := by rw [Finset.sum_neg_distrib]
  linarith

private theorem sum_signCut_mul_self {n : ℕ} (hn : 0 < n) (e : UnorderedPair n) :
    ∑ S : CutSet n hn, (signCut n S.1).ofLp e * (signCut n S.1).ofLp e =
      (Fintype.card (CutSet n hn) : ℝ) := by
  have hterm (S : CutSet n hn) : (signCut n S.1).ofLp e * (signCut n S.1).ofLp e = 1 := by
    rw [signCut_apply]; split_ifs <;> norm_num
  simp [hterm]

/-- **Main outer Löwner ellipsoid theorem (identification of `outerEllipsoid n`).**
For `3 ≤ n`, `outerEllipsoid n = Metric.closedBall (constVec n (1 / 2)) (√(n.choose 2) / 2)` is
the minimal circumscribed (outer Löwner) ellipsoid of `metricPolytope n`. -/
theorem isMinimalEllipsoid_metricPolytope_outerEllipsoid {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalEllipsoid (metricPolytope n) (outerEllipsoid n) := by
  have hn0 : 0 < n := by omega
  have h2 : 2 ≤ n := by omega
  have hR_pos : 0 < outerRadius n := outerRadius_pos h2
  have hch_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.2 (Nat.choose_pos h2)
  have hsqrt_pos : 0 < √(n.choose 2 : ℝ) := Real.sqrt_pos.2 hch_pos
  let s : ℝˣ := Units.mk0 (outerRadius n)⁻¹ (inv_ne_zero hR_pos.ne')
  let f : PairSpace n ≃ᵃ[ℝ] PairSpace n :=
    (AffineEquiv.constVAdd ℝ (PairSpace n) (-(outerCenter n))).trans
      (AffineEquiv.homothetyUnitsMulHom 0 s)
  have hf_apply (x : PairSpace n) : f x = (outerRadius n)⁻¹ • (x - outerCenter n) := by
    simp only [f, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
      AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
      add_zero, Units.val_mk0, s]
    rw [add_comm, sub_eq_add_neg]
  have hf_ball : f '' outerEllipsoid n = Metric.closedBall (0 : PairSpace n) 1 := by
    ext y
    simp only [mem_image, mem_outerEllipsoid_iff, mem_closedBall_zero_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨outerRadius n • y + outerCenter n, ?_, ?_⟩⟩
    · rw [← hxy, hf_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR_pos.le)]
      exact (inv_mul_le_one₀ hR_pos).2 hx
    · rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
      exact mul_le_of_le_one_right hR_pos.le hy
    · rw [hf_apply, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
  rw [← isMinimalEllipsoid_image_affineEquiv_iff f, hf_ball, isMinimalEllipsoid_closedBall_one_iff]
  have hsub : f '' metricPolytope n ⊆ Metric.closedBall (0 : PairSpace n) 1 := by
    rw [← hf_ball]
    exact image_mono (metricPolytope_subset_outerEllipsoid n)
  let m : ℕ := Fintype.card (CutSet n hn0)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 Fintype.card_pos
  let equivFin := Fintype.equivFin (CutSet n hn0)
  let u : Fin m → PairSpace n := fun i ↦ (√(n.choose 2 : ℝ))⁻¹ • signCut n (equivFin.symm i).1
  let lam : Fin m → ℝ := fun _ ↦ (n.choose 2 : ℝ) / m
  have hu_eq (S : CutSet n hn0) :
      f (cutMetric n S.1) = (√(n.choose 2 : ℝ))⁻¹ • signCut n S.1 := by
    rw [hf_apply, signCut_eq_two_mul_cutMetric_sub_constVec, outerCenter_def, outerRadius_def]
    ext e
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, constVec_apply]
    field_simp
  have huK (i : Fin m) : u i ∈ f '' metricPolytope n :=
    ⟨cutMetric n (equivFin.symm i).1, cutMetric_mem_metricPolytope n _, hu_eq (equivFin.symm i)⟩
  have hu_norm (i : Fin m) : ‖u i‖ = 1 := by
    have hsq : ‖u i‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le), mul_pow, inv_pow,
        norm_sq_signCut, Real.sq_sqrt hch_pos.le, inv_mul_cancel₀ hch_pos.ne']
    nlinarith [norm_nonneg (u i)]
  have hlam_pos (i : Fin m) : 0 < lam i := div_pos hch_pos hm_pos
  have hsum_zero : ∑ i, lam i • u i = 0 := by
    ext e
    simp only [u, lam, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, PiLp.zero_apply]
    rw [equivFin.symm.sum_comp (fun S : CutSet n hn0 ↦
      ((n.choose 2 : ℝ) / m) * ((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp e))]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_signCut_eq_zero hn0 e, mul_zero, mul_zero]
  have hid : ∑ i, lam i • rankOne ℝ (u i) (u i) = ContinuousLinearMap.id ℝ (PairSpace n) := by
    rw [sum_smul_rankOne_eq_id_iff_one_eq_sum_vecMulVec]
    ext e g
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.vecMulVec_apply, u, lam, PiLp.smul_apply]
    rw [equivFin.symm.sum_comp (fun S : CutSet n hn0 ↦
      ((n.choose 2 : ℝ) / m) *
        (((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp e) *
          ((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp g)))]
    have hfactor :
        ∑ S : CutSet n hn0,
            ((n.choose 2 : ℝ) / m) *
              (((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp e) *
                ((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp g)) =
          (m : ℝ)⁻¹ * ∑ S : CutSet n hn0,
            (signCut n S.1).ofLp e * (signCut n S.1).ofLp g := by
      have hconst (S : CutSet n hn0) :
          ((n.choose 2 : ℝ) / m) *
              (((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp e) *
                ((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp g)) =
            (m : ℝ)⁻¹ * ((signCut n S.1).ofLp e * (signCut n S.1).ofLp g) := by
        have hsq_inv : (√(n.choose 2 : ℝ))⁻¹ * (√(n.choose 2 : ℝ))⁻¹ = (n.choose 2 : ℝ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hch_pos.le]
        calc ((n.choose 2 : ℝ) / m) *
              (((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp e) *
                ((√(n.choose 2 : ℝ))⁻¹ * (signCut n S.1).ofLp g))
            = ((n.choose 2 : ℝ) * ((√(n.choose 2 : ℝ))⁻¹ * (√(n.choose 2 : ℝ))⁻¹)) *
                ((m : ℝ)⁻¹ * ((signCut n S.1).ofLp e * (signCut n S.1).ofLp g)) := by ring
          _ = 1 * ((m : ℝ)⁻¹ * ((signCut n S.1).ofLp e * (signCut n S.1).ofLp g)) := by
              rw [hsq_inv, mul_inv_cancel₀ hch_pos.ne']
          _ = (m : ℝ)⁻¹ * ((signCut n S.1).ofLp e * (signCut n S.1).ofLp g) := one_mul _
      simp_rw [hconst, ← Finset.mul_sum]
    rw [hfactor]
    by_cases heg : e = g
    · subst heg
      simp only [↓reduceIte, sum_signCut_mul_self hn0 e]
      exact (inv_mul_cancel₀ hm_pos.ne').symm
    · simp [heg, sum_signCut_mul_eq_zero hn0 heg]
  exact isAffineLownerPosition_of_exists_contact hsub huK hu_norm hlam_pos hsum_zero hid

/-- **Minimal-volume and uniqueness formulation for `outerEllipsoid n`.** For `3 ≤ n`,
`outerEllipsoid n` is the unique minimal-volume ellipsoid containing `metricPolytope n`. -/
theorem outerEllipsoid_unique_minimal_volume {n : ℕ} (hn : 3 ≤ n) :
    IsEllipsoid (outerEllipsoid n) ∧
    metricPolytope n ⊆ outerEllipsoid n ∧
    (∀ S', IsEllipsoid S' → metricPolytope n ⊆ S' →
      volume.real (outerEllipsoid n) ≤ volume.real S') ∧
    (∀ S', IsEllipsoid S' → metricPolytope n ⊆ S' →
      volume.real S' ≤ volume.real (outerEllipsoid n) → S' = outerEllipsoid n) :=
  (isMinimalEllipsoid_iff_unique_minimal_volume volume).1
    (isMinimalEllipsoid_metricPolytope_outerEllipsoid hn)

/-- Shrinking `outerEllipsoid n` by `√(3 * n.choose 2)` produces the inscribed ball
`Metric.closedBall (outerCenter n) (1 / (2 * √3))` for `2 ≤ n`. -/
theorem dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid {n : ℕ} (hn : 2 ≤ n) :
    dilateEllipsoid (√(3 * (n.choose 2 : ℝ)))⁻¹ (outerEllipsoid n) =
      Metric.closedBall (outerCenter n) (1 / (2 * √3)) := by
  have hch_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.2 (Nat.choose_pos hn)
  have hr_pos : 0 < (√(3 * (n.choose 2 : ℝ)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  rw [dilateEllipsoid_outerEllipsoid hn hr_pos]
  congr 1
  rw [outerRadius_def, Real.sqrt_mul (by norm_num)]
  have hch_sqrt : √(n.choose 2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 hch_pos).ne'
  field_simp

/-- For `3 ≤ n`, shrinking `outerEllipsoid n` by `√(3 * n.choose 2)` yields a ball contained in
`metricPolytope n`. -/
theorem dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid_subset {n : ℕ} (hn : 3 ≤ n) :
    dilateEllipsoid (√(3 * (n.choose 2 : ℝ)))⁻¹ (outerEllipsoid n) ⊆ metricPolytope n := by
  rw [dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid (by omega), outerCenter_def]
  exact closedBall_half_subset_metricPolytope hn

/-- **Tightness of the outer Löwner–John shrink factor.** For `3 ≤ n`, `√(3 * n.choose 2)` is the
exact smallest positive factor `t` such that `dilateEllipsoid t⁻¹ (outerEllipsoid n) ⊆
metricPolytope n`. -/
theorem outer_main_shrink_factor_tight {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {t : ℝ | 0 < t ∧ dilateEllipsoid t⁻¹ (outerEllipsoid n) ⊆ metricPolytope n}
      (√(3 * (n.choose 2 : ℝ))) := by
  have h2 : 2 ≤ n := by omega
  have hch_pos : (0 : ℝ) < n.choose 2 := Nat.cast_pos.2 (Nat.choose_pos h2)
  have hstar_pos : 0 < √(3 * (n.choose 2 : ℝ)) := Real.sqrt_pos.2 (by positivity)
  refine ⟨⟨hstar_pos, dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid_subset hn⟩, ?_⟩
  rintro t ⟨ht_pos, hsub⟩
  have hR_pos : 0 < outerRadius n := outerRadius_pos h2
  have hdil : dilateEllipsoid t⁻¹ (outerEllipsoid n) =
      Metric.closedBall (outerCenter n) (t⁻¹ * outerRadius n) :=
    dilateEllipsoid_outerEllipsoid h2 (inv_pos.2 ht_pos)
  rw [hdil] at hsub
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  let v : PairSpace n := triVec h01 h12 h02
  have hv_norm : ‖v‖ = √3 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_triVec]
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  let r : ℝ := t⁻¹ * outerRadius n
  let x : PairSpace n := outerCenter n + (r / √3) • v
  have hx_ball : x ∈ Metric.closedBall (outerCenter n) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), hv_norm, div_mul_cancel₀ _ hsqrt3_pos.ne']
  have hx_poly : x ∈ metricPolytope n := hsub hx_ball
  have htri : ⟪v, x⟫_ℝ ≤ 0 :=
    ((mem_metricPolytope_iff_tri_le_one hn).1 hx_poly).1 i0 i1 i2 h01 h12 h02
  have hinner : ⟪v, x⟫_ℝ = -(1 / 2 : ℝ) + √3 * r := by
    dsimp only [x]
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_triVec,
      show outerCenter n = constVec n (1 / 2) from outerCenter_def n, triVec_inner_constVec]
    have h3 : r / √3 * 3 = √3 * r := by
      rw [div_mul_eq_mul_div, div_eq_iff hsqrt3_pos.ne']
      calc r * 3 = r * (√3 * √3) := by rw [Real.mul_self_sqrt (by norm_num)]
        _ = √3 * r * √3 := by ring
    linarith
  have hle_half : √3 * (t⁻¹ * outerRadius n) ≤ 1 / 2 := by
    change √3 * r ≤ 1 / 2; linarith
  have hmul : √3 * √(n.choose 2 : ℝ) ≤ t := by
    rw [outerRadius_def] at hle_half
    have h2t : 0 < 2 * t := by positivity
    have h1 := mul_le_mul_of_nonneg_left hle_half h2t.le
    have hlhs : (2 * t) * (√3 * (t⁻¹ * (√(n.choose 2 : ℝ) / 2))) = √3 * √(n.choose 2 : ℝ) := by
      field_simp
    have hrhs : (2 * t) * (1 / 2 : ℝ) = t := by ring
    linarith
  simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] using hmul

/-- **Outer Löwner–John Ellipsoid of the metric polytope `M_n`.** For `3 ≤ n`:
1. `outerEllipsoid n = Metric.closedBall (constVec n (1 / 2)) (√(n.choose 2) / 2)` is the unique
   least-volume ellipsoid containing `metricPolytope n` (equivalently `IsMinimalEllipsoid`).
2. Shrinking `outerEllipsoid n` by `√(3 * n.choose 2)` yields
   `Metric.closedBall (outerCenter n) (1 / (2 * √3)) ⊆ metricPolytope n`, and `√(3 * n.choose 2)`
   is the exact smallest positive shrink factor achieving containment in `metricPolytope n`. -/
theorem outer_main {n : ℕ} (hn : 3 ≤ n) :
    IsMinimalEllipsoid (metricPolytope n) (outerEllipsoid n) ∧
    IsEllipsoid (outerEllipsoid n) ∧
    metricPolytope n ⊆ outerEllipsoid n ∧
    (∀ S', IsEllipsoid S' → metricPolytope n ⊆ S' →
      volume.real (outerEllipsoid n) ≤ volume.real S') ∧
    (∀ S', IsEllipsoid S' → metricPolytope n ⊆ S' →
      volume.real S' ≤ volume.real (outerEllipsoid n) → S' = outerEllipsoid n) ∧
    dilateEllipsoid (√(3 * (n.choose 2 : ℝ)))⁻¹ (outerEllipsoid n) =
      Metric.closedBall (outerCenter n) (1 / (2 * √3)) ∧
    dilateEllipsoid (√(3 * (n.choose 2 : ℝ)))⁻¹ (outerEllipsoid n) ⊆ metricPolytope n ∧
    IsLeast {t : ℝ | 0 < t ∧ dilateEllipsoid t⁻¹ (outerEllipsoid n) ⊆ metricPolytope n}
      (√(3 * (n.choose 2 : ℝ))) := by
  obtain ⟨h1, h2, h3, h4⟩ := outerEllipsoid_unique_minimal_volume hn
  exact ⟨isMinimalEllipsoid_metricPolytope_outerEllipsoid hn, h1, h2, h3, h4,
    dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid (by omega),
    dilateEllipsoid_inv_sqrt_three_mul_outerEllipsoid_subset hn,
    outer_main_shrink_factor_tight hn⟩

end OuterMainProof

end Papers.arxiv_2305_02113
