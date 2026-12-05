module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Earnest Akofor, "On Quasiconvexity of
   Precompact-Subset Spaces", arXiv:2308.07725, https://arxiv.org/abs/2308.07725, DOI:
   https://doi.org/10.1007/s41478-024-00827-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07725.CompactPathRep

import Mathlib.Topology.Instances.RatLemmas

/-!
# Representation of Lipschitz Paths in Precompact Hyperspaces

Section 3 results on Lipschitz paths and quasiconvexity in `ClosedBoundeds X`,
`NonemptyFinset X`, `PrecompactClosed X`, `NonemptyCompacts X`, and `RegulatedSubsets X C`.

## Main declarations
- `exists_lipschitzPath_of_completion_paths`,
  `exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected`,
  `exists_isQuasigeodesicPath_of_isLipschitzDenseWeaklyXConnected`,
  `exists_lipschitzPath_of_isLipschitzXConnected`,
  `exists_lipschitzPath_regulatedSubsets_of_xConnected`: sufficient connectivity criteria.
- `isQuasiconvexSpaceWith_closedBoundeds_of_lt`,
  `isQuasiconvexSpaceWith_nonemptyFinset`,
  `isQuasiconvexSpaceWith_closedBoundeds_of_properSpace`,
  `isQuasiconvexSpaceWith_nonemptyCompacts_of_properSpace`: quasiconvexity transfer.
- `tfae_lipschitzPath_precompactClosed`,
  `exists_maximal_completionPaths_of_precompactClosed`,
  `exists_maximal_lipschitzPaths_of_precompactClosed_subset_compacts`,
  `repThmPCl`: four-way equivalence and Path Representation Theorem in `PrecompactClosed X`.
- `DiscreteNat`, `isClosed_range_precompactClosed_toClosedBoundeds`,
  `exists_strictMono_tendsto_union_not_tendsto_hausdorffDist`,
  `exists_geodesic_precompactClosed_rat_not_isLipschitzXConnected`,
  `exists_weaklyXConnected_rat_not_exists_path`: closedness of `PrecompactClosed X` in
  `ClosedBoundeds X` and counterexamples.

## Source correspondence
- `main.tex`: Section 3.

## Formalization Notes
- **`QGeodSuff` / `QGeodExist` / `RepThmPCl` trace-density repair**: `\label{QGeodSuff}`, and
  `\label{RepThmPCl}` rely on `\label{DenseCompl}`, which requires
  `closure (closure {c t | c ∈ S} ∩ range (↑)) = closure {c t | c ∈ S}`
  (`IsLipschitzDenseWeaklyXConnected`) so `X`-trace Hausdorff distances match `Completion X`;
  `\label{QGeodExist}`(ii) likewise requires `closure ((↑) '' C) = γtilde t`.
  `exists_weaklyXConnected_rat_not_exists_path` witnesses failure on `ℚ` without this guard. -/

@[expose] public section

open Filter Function Metric Set TopologicalSpace UniformSpace
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2308_07725

/-! ### Sufficient Connectivity Criteria (`QGeodSuff` and `RegulatedSubsets`) -/

section SufficientCondition

private lemma closure_slice_eq_of_isDenselyCompleteRel {Z : Type*} [TopologicalSpace Z]
    {A B : Set Z} {S : Set C(I, Z)} (hA : IsClosed A) (hB : IsClosed B)
    (hEnd : ∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B)
    (hRel : IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} A B) :
    closure {c 0 | c ∈ S} = A ∧ closure {c 1 | c ∈ S} = B := by
  rw [isDenselyCompleteRel_iff] at hRel
  refine ⟨Subset.antisymm (closure_minimal (by rintro _ ⟨c, hc, rfl⟩; exact (hEnd c hc).1) hA)
    (hRel.2.1.trans (closure_mono ?_)),
    Subset.antisymm (closure_minimal (by rintro _ ⟨c, hc, rfl⟩; exact (hEnd c hc).2) hB)
    (hRel.2.2.trans (closure_mono ?_))⟩
  · rintro a ⟨-, b, -, c, hc, hceq⟩; exact ⟨c, hc, congrArg Prod.fst hceq⟩
  · rintro b ⟨-, a, -, c, hc, hceq⟩; exact ⟨c, hc, congrArg Prod.snd hceq⟩

private lemma hausdorffEDist_slice_le {Z : Type*} [PseudoMetricSpace Z] {L : ℝ}
    (S : Set C(I, Z)) (hLip : ∀ c ∈ S, LipschitzWith L.toNNReal c) (s t : I) :
    Metric.hausdorffEDist {c s | c ∈ S} {c t | c ∈ S} ≤ L.toNNReal * edist s t :=
  Metric.hausdorffEDist_le_of_mem_edist
    (fun _ ⟨c, hc, h⟩ ↦ ⟨c t, ⟨c, hc, rfl⟩, h ▸ hLip c hc s t⟩)
    (fun _ ⟨c, hc, h⟩ ↦ ⟨c s, ⟨c, hc, rfl⟩, by rw [← h, edist_comm s t]; exact hLip c hc t s⟩)

/-- Explicit-witness sufficient condition for Lipschitz paths in `J ⊆ ClosedBoundeds X`: a family
`S` of `L`-Lipschitz paths in `Completion X` with densely complete endpoint relation in
`closure ((↑) '' A) ×ˢ closure ((↑) '' B)` whose trace `closure {c t | c ∈ S} ∩ range (↑)` realizes
elements of `J` and stays dense in `closure {c t | c ∈ S}` produces an `L`-Lipschitz path
`γ : C(I, J)` from `A` to `B` recovering those traces. -/
theorem exists_lipschitzPath_of_completion_paths {X : Type*} [MetricSpace X] {L : ℝ}
    {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X} (hA : A ∈ J) (hB : B ∈ J)
    (S : Set C(I, Completion X)) (hLip : ∀ c ∈ S, LipschitzWith L.toNNReal c)
    (hEnd : ∀ c ∈ S, c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X)))
    (hRel : IsDenselyCompleteRel {(c 0, c 1) | c ∈ S}
      (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))))
    (hJ : ∀ t : I, ∃ C ∈ J, ((↑) '' (C : Set X)) =
      closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X))
    (hDense : ∀ t : I, closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) =
      closure {c t | c ∈ S}) :
    ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ ∧
      LipschitzWith L.toNNReal (fun t ↦ (γ t : ClosedBoundeds X)) ∧
      ∀ t : I, ((↑) '' ((γ t : ClosedBoundeds X) : Set X)) =
        closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X) := by
  classical
  choose C hCJ hCeq using hJ
  let ι : X → Completion X := (↑)
  have hEnds := closure_slice_eq_of_isDenselyCompleteRel isClosed_closure isClosed_closure hEnd hRel
  have hpre : ∀ D : ClosedBoundeds X, closure (ι '' (D : Set X)) ∩ range ι = ι '' (D : Set X) :=
    fun D ↦ by rw [← image_preimage_eq_inter_range, ← (Completion.isDenseInducing_coe
      (α := X)).isInducing.closure_eq_preimage_closure_image, D.isClosed.closure_eq]
  have hC0 : C 0 = A := SetLike.coe_injective <|
    (Completion.coe_injective (α := X)).image_injective (by rw [hCeq 0, hEnds.1, hpre A])
  have hC1 : C 1 = B := SetLike.coe_injective <|
    (Completion.coe_injective (α := X)).image_injective (by rw [hCeq 1, hEnds.2, hpre B])
  have hLipC : LipschitzWith L.toNNReal C := fun s t ↦ by
    rw [ClosedBoundeds.edist_eq_hausdorffEDist, ← Metric.hausdorffEDist_image
      (Completion.coe_isometry (α := X)), ← Metric.hausdorffEDist_closure]
    change Metric.hausdorffEDist (closure (ι '' (C s : Set X))) (closure (ι '' (C t : Set X))) ≤ _
    rw [hCeq s, hCeq t, hDense s, hDense t, Metric.hausdorffEDist_closure]
    exact hausdorffEDist_slice_le S hLip s t
  exact ⟨⟨fun t ↦ ⟨C t, hCJ t⟩, Continuous.subtype_mk hLipC.continuous _⟩,
    Subtype.ext hC0, Subtype.ext hC1, hLipC, hCeq⟩

/-- Sufficient condition for Lipschitz paths in `J ⊆ ClosedBoundeds X`: dense weak
`X`-connectivity (`IsLipschitzDenseWeaklyXConnected`) from `A` to `B` in `J` yields an
`L`-Lipschitz path `γ : C(I, J)` from `⟨A, hA⟩` to `⟨B, hB⟩`. -/
theorem exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected {X : Type*} [MetricSpace X]
    {L : ℝ} {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X} (hA : A ∈ J) (hB : B ∈ J)
    (h : IsLipschitzDenseWeaklyXConnected L J A B) :
    ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ ∧
      LipschitzWith L.toNNReal (fun t ↦ (γ t : ClosedBoundeds X)) :=
  let ⟨_, S, hLip, hEnd, hRel, hJ, hDense⟩ := h
  let ⟨γ, h0, h1, hLipγ, _⟩ :=
    exists_lipschitzPath_of_completion_paths hA hB S hLip hEnd hRel hJ hDense
  ⟨γ, h0, h1, hLipγ⟩

/-- Quasigeodesic specialization of
`exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected` for `L = lam * dist A B`. -/
theorem exists_isQuasigeodesicPath_of_isLipschitzDenseWeaklyXConnected {X : Type*} [MetricSpace X]
    {lam : ℝ} (hlam : 1 ≤ lam) {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X}
    (hA : A ∈ J) (hB : B ∈ J) (h : IsLipschitzDenseWeaklyXConnected (lam * dist A B) J A B) :
    ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ ∧ IsQuasigeodesicPath lam γ := by
  obtain ⟨γ, h0, h1, hLip⟩ := exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected hA hB h
  refine ⟨γ, h0, h1, hlam, fun s t ↦ ?_⟩
  have hdist := hLip.dist_le_mul s t
  rw [Real.coe_toNNReal _ h.1, Subtype.dist_eq, Real.dist_eq] at hdist
  simpa only [Subtype.dist_eq, h0, h1] using hdist

/-- Sufficient condition for Lipschitz paths in `J ⊆ ClosedBoundeds X` from `X`-connectivity. -/
theorem exists_lipschitzPath_of_isLipschitzXConnected {X : Type*} [MetricSpace X] {L : ℝ}
    {J : Set (ClosedBoundeds X)} {A B : ClosedBoundeds X} (hA : A ∈ J) (hB : B ∈ J)
    (h : IsLipschitzXConnected L J A B) :
    ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ ∧
      LipschitzWith L.toNNReal (fun t ↦ (γ t : ClosedBoundeds X)) :=
  exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected hA hB
    h.toIsLipschitzDenseWeaklyXConnected

/-- Sufficient condition for Lipschitz paths in `J ⊆ RegulatedSubsets X C` from `X`-paths. -/
theorem exists_lipschitzPath_regulatedSubsets_of_xConnected {X : Type*} [MetricSpace X]
    {C : Closeds X} {L : ℝ} (hL : 0 ≤ L) {J : Set (RegulatedSubsets X C)}
    {A B : RegulatedSubsets X C} (hA : A ∈ J) (hB : B ∈ J) (S : Set C(I, X))
    (hLip : ∀ c ∈ S, LipschitzWith L.toNNReal c) (hEnd : ∀ c ∈ S, c 0 ∈ A ∧ c 1 ∈ B)
    (hRel : IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X))
    (hJ : ∀ t : I, ∃ D ∈ J, (D : Set X) = closure {c t | c ∈ S}) :
    ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ ∧
      LipschitzWith L.toNNReal (fun t ↦ (γ t : RegulatedSubsets X C)) ∧
      (∀ s t : I, dist (γ s : RegulatedSubsets X C) (γ t : RegulatedSubsets X C) ≤
        L * |(s : ℝ) - t|) ∧
      ∀ t : I, ((γ t : RegulatedSubsets X C) : Set X) = closure {c t | c ∈ S} := by
  classical
  choose D hDJ hDeq using hJ
  have hEnds := closure_slice_eq_of_isDenselyCompleteRel A.isClosed B.isClosed hEnd hRel
  have hLipD : LipschitzWith L.toNNReal D := fun s t ↦ by
    rw [RegulatedSubsets.edist_eq_hausdorffEDist, hDeq s, hDeq t, Metric.hausdorffEDist_closure]
    exact hausdorffEDist_slice_le S hLip s t
  let γ : C(I, J) := ⟨fun t ↦ ⟨D t, hDJ t⟩, Continuous.subtype_mk hLipD.continuous _⟩
  refine ⟨γ, Subtype.ext (SetLike.coe_injective ((hDeq 0).trans hEnds.1)),
    Subtype.ext (SetLike.coe_injective ((hDeq 1).trans hEnds.2)), hLipD, fun s t ↦ ?_, hDeq⟩
  simpa only [γ, ContinuousMap.coe_mk, Real.coe_toNNReal L hL, Subtype.dist_eq, Real.dist_eq] using
    hLipD.dist_le_mul s t

end SufficientCondition

/-! ### Quasiconvexity of `BCl(X)`, `FS(X)`, and `K(X)` (`FS_BCl_QConv`) -/

section QuasiconvexityTransfer

private lemma isQuasiconvexSpaceWith_closedBoundeds_of_rel {X : Type*} [MetricSpace X]
    {sig lam : ℝ} (hX : IsQuasiconvexSpaceWith sig X) (hlam : 1 ≤ lam)
    (hrel : ∀ A B : ClosedBoundeds X, ∃ R : Set (X × X),
      IsCompleteRel R (A : Set X) (B : Set X) ∧ IsProximalRelWith lam R (A : Set X) (B : Set X)) :
    IsQuasiconvexSpaceWith (sig * lam) (ClosedBoundeds X) := by
  classical
  have h1_mul : 1 ≤ sig * lam := by nlinarith [hX.one_le]
  refine ⟨h1_mul, fun A B ↦ ?_⟩
  obtain ⟨R, hR_comp, hR_prox⟩ := hrel A B
  let L : ℝ := sig * lam * dist A B
  have hL : 0 ≤ L := mul_nonneg (zero_le_one.trans h1_mul) dist_nonneg
  choose c hc0 hc1 hcq using fun p : R ↦ hX.exists_isQuasigeodesicPath p.1.1 p.1.2
  have hc_lip : ∀ p : R, LipschitzWith L.toNNReal (c p) := fun p ↦
    LipschitzWith.of_dist_le' fun s t ↦ by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hdp : dist p.1.1 p.1.2 ≤ lam * dist A B := (isProximalRelWith_iff.mp hR_prox).2.2 p.1 p.2
      have hle := (hcq p).dist_le s t
      rw [hc0 p, hc1 p] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdp
        (zero_le_one.trans hX.one_le)) (abs_nonneg _)).trans_eq (by ring))
  obtain ⟨a₀, ha₀⟩ := A.nonempty
  obtain ⟨rA, hrA⟩ := A.isBounded.subset_closedBall a₀
  obtain ⟨b₀, -, hab₀⟩ := (isCompleteRel_iff.mp hR_comp).2.1 a₀ ha₀
  let S : Set C(I, X) := range c
  let C : I → ClosedBoundeds X := fun t ↦
    ⟨closure {γ t | γ ∈ S}, ⟨c ⟨(a₀, b₀), hab₀⟩ t, subset_closure ⟨_, mem_range_self _, rfl⟩⟩,
      isClosed_closure, (Metric.isBounded_iff_subset_closedBall a₀).mpr ⟨L + rA, fun y hy ↦
        closure_minimal (by
          rintro z ⟨_, ⟨p, rfl⟩, rfl⟩
          exact Metric.mem_closedBall.mpr ((dist_triangle (c p t) p.1.1 a₀).trans (add_le_add (by
            have h := (hc_lip p).dist_le_mul t 0
            rw [Real.coe_toNNReal L hL, hc0 p, Subtype.dist_eq, Real.dist_eq, Icc.coe_zero,
              sub_zero, abs_of_nonneg t.2.1] at h; exact h.trans (mul_le_of_le_one_right hL t.2.2))
            (hrA ((isCompleteRel_iff.mp hR_comp).1 p.2).1)))) Metric.isClosed_closedBall hy⟩⟩
  have hSrel : {(γ 0, γ 1) | γ ∈ S} = R := by
    ext q; refine ⟨?_, fun hq ↦ ⟨c ⟨q, hq⟩, mem_range_self _, Prod.ext (hc0 _) (hc1 _)⟩⟩
    rintro ⟨_, ⟨p, rfl⟩, rfl⟩; rw [hc0 p, hc1 p]; exact p.2
  obtain ⟨γ, hγ0, hγ1, hγLip⟩ := exists_lipschitzPath_of_isLipschitzXConnected (mem_univ A)
    (mem_univ B) ⟨hL, S, by rintro _ ⟨p, rfl⟩; exact hc_lip p,
      by rintro _ ⟨p, rfl⟩; rw [hc0 p, hc1 p]; exact (isCompleteRel_iff.mp hR_comp).1 p.2,
      hSrel ▸ hR_comp.isDenselyCompleteRel, fun t ↦ ⟨C t, mem_univ _, rfl⟩⟩
  refine ⟨⟨fun t ↦ (γ t : ClosedBoundeds X), continuous_subtype_val.comp γ.continuous⟩,
    congrArg Subtype.val hγ0, congrArg Subtype.val hγ1, h1_mul, fun s t ↦ ?_⟩
  have h := hγLip.dist_le_mul s t; rw [Real.coe_toNNReal L hL, Subtype.dist_eq, Real.dist_eq] at h
  simpa only [ContinuousMap.coe_mk, congrArg Subtype.val hγ0, congrArg Subtype.val hγ1] using h

/-- If `X` is `sig`-quasiconvex and `1 < lam`, then `ClosedBoundeds X` is
`(sig * lam)`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_closedBoundeds_of_lt {X : Type*} [MetricSpace X] {sig lam : ℝ}
    (hX : IsQuasiconvexSpaceWith sig X) (hlam : 1 < lam) :
    IsQuasiconvexSpaceWith (sig * lam) (ClosedBoundeds X) :=
  isQuasiconvexSpaceWith_closedBoundeds_of_rel hX hlam.le fun A B ↦
    exists_proximalRelWith_isCompleteRel_of_one_lt hlam A B

/-- If `X` is `λ`-quasiconvex, then `NonemptyFinset X` is `λ`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_nonemptyFinset {X : Type*} [MetricSpace X] {lam : ℝ}
    (hX : IsQuasiconvexSpaceWith lam X) :
    IsQuasiconvexSpaceWith lam (NonemptyFinset X) := by
  classical
  refine ⟨hX.one_le, fun A B ↦ ?_⟩
  let R : Set (X × X) :=
    nonemptyCompactsProximalRel A.toNonemptyCompacts B.toNonemptyCompacts
  have hR_comp : IsCompleteRel R (A.1 : Set X) (B.1 : Set X) :=
    isCompleteRel_nonemptyCompactsProximalRel _ _
  have hR_prox : IsProximalRel R (A.1 : Set X) (B.1 : Set X) :=
    isProximalRel_nonemptyCompactsProximalRel _ _
  have hR_fin : Finite R :=
    ((A.1.finite_toSet.prod B.1.finite_toSet).subset
      (isCompleteRel_iff.mp hR_comp).1).to_subtype
  obtain ⟨a₀, ha₀⟩ := A.2
  obtain ⟨b₀, -, hab₀⟩ := (isCompleteRel_iff.mp hR_comp).2.1 a₀ ha₀
  choose c hc0 hc1 hcq using fun p : R ↦ hX.exists_isQuasigeodesicPath p.1.1 p.1.2
  have hdist_le : ∀ p : R, ∀ s t : I,
      dist (c p s) (c p t) ≤ lam * dist A B * |(s : ℝ) - t| := fun p s t ↦ by
    have hdp : dist p.1.1 p.1.2 ≤ dist A B := by
      simpa [TopologicalSpace.NonemptyCompacts.dist_eq, nonemptyFinset_dist_eq] using
        (isProximalRel_iff.mp hR_prox).2 p.1 p.2
    have hle := (hcq p).dist_le s t; rw [hc0 p, hc1 p] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdp (zero_le_one.trans hX.one_le)) (abs_nonneg _))
  let γFun : I → NonemptyFinset X := fun t ↦
    ⟨(Set.finite_range fun p : R ↦ c p t).toFinset,
      ⟨c ⟨(a₀, b₀), hab₀⟩ t, (Set.finite_range _).mem_toFinset.mpr ⟨_, rfl⟩⟩⟩
  have hγ_mem : ∀ t : I, ∀ x : X, x ∈ (γFun t).1 ↔ ∃ p : R, c p t = x := fun t x ↦ by
    simp [γFun]
  have hγ_dist : ∀ s t : I, dist (γFun s) (γFun t) ≤ lam * dist A B * |(s : ℝ) - t| :=
    fun s t ↦ by
      rw [nonemptyFinset_dist_eq]
      refine Metric.hausdorffDist_le_of_mem_dist
        (mul_nonneg (mul_nonneg (zero_le_one.trans hX.one_le) dist_nonneg) (abs_nonneg _))
        (fun x hx ↦ let ⟨p, hp⟩ := (hγ_mem s x).mp (Finset.mem_coe.mp hx)
          ⟨c p t, Finset.mem_coe.mpr ((hγ_mem t _).mpr ⟨p, rfl⟩), hp ▸ hdist_le p s t⟩)
        (fun y hy ↦ let ⟨p, hp⟩ := (hγ_mem t y).mp (Finset.mem_coe.mp hy)
          ⟨c p s, Finset.mem_coe.mpr ((hγ_mem s _).mpr ⟨p, rfl⟩),
            by rw [abs_sub_comm (s : ℝ) t]; exact hp ▸ hdist_le p t s⟩)
  have hγ_lip : LipschitzWith (lam * dist A B).toNNReal γFun := LipschitzWith.of_dist_le'
    fun s t ↦ by simpa only [Subtype.dist_eq, Real.dist_eq] using hγ_dist s t
  have hγ0 : γFun 0 = A := Subtype.ext <| Finset.ext fun x ↦ by
    rw [hγ_mem 0 x]
    refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ hc0 p ▸ ((isCompleteRel_iff.mp hR_comp).1 p.2).1, fun hx ↦ ?_⟩
    obtain ⟨b, -, hab⟩ := (isCompleteRel_iff.mp hR_comp).2.1 x hx; exact ⟨⟨(x, b), hab⟩, hc0 _⟩
  have hγ1 : γFun 1 = B := Subtype.ext <| Finset.ext fun x ↦ by
    rw [hγ_mem 1 x]
    refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ hc1 p ▸ ((isCompleteRel_iff.mp hR_comp).1 p.2).2, fun hx ↦ ?_⟩
    obtain ⟨a, -, hab⟩ := (isCompleteRel_iff.mp hR_comp).2.2 x hx; exact ⟨⟨(a, x), hab⟩, hc1 _⟩
  refine ⟨⟨γFun, hγ_lip.continuous⟩, hγ0, hγ1, hX.one_le, fun s t ↦ ?_⟩
  simpa only [ContinuousMap.coe_mk, hγ0, hγ1] using hγ_dist s t

/-- If `X` is proper and `λ`-quasiconvex, then `ClosedBoundeds X` is `λ`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_closedBoundeds_of_properSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) :
    IsQuasiconvexSpaceWith lam (ClosedBoundeds X) := by
  simpa only [mul_one] using isQuasiconvexSpaceWith_closedBoundeds_of_rel hX le_rfl fun A B ↦
    ⟨nonemptyCompactsProximalRel A.toPrecompactClosed.toNonemptyCompacts
        B.toPrecompactClosed.toNonemptyCompacts,
      by simpa only [PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed]
          using isCompleteRel_nonemptyCompactsProximalRel A.toPrecompactClosed.toNonemptyCompacts
            B.toPrecompactClosed.toNonemptyCompacts,
      by simpa only [PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed]
          using (isProximalRel_nonemptyCompactsProximalRel A.toPrecompactClosed.toNonemptyCompacts
            B.toPrecompactClosed.toNonemptyCompacts).mono le_rfl⟩

/-- If `X` is proper and `λ`-quasiconvex, then `NonemptyCompacts X` is `λ`-quasiconvex. -/
theorem isQuasiconvexSpaceWith_nonemptyCompacts_of_properSpace {X : Type*} [MetricSpace X]
    [ProperSpace X] {lam : ℝ} (hX : IsQuasiconvexSpaceWith lam X) :
    IsQuasiconvexSpaceWith lam (NonemptyCompacts X) :=
  (isQuasiconvexSpaceWith_closedBoundeds_of_properSpace hX).of_isometryEquiv
    { toFun := fun A ↦ A.toPrecompactClosed.toNonemptyCompacts
      invFun := fun K ↦ K.toClosedBoundeds
      left_inv := fun _ ↦ SetLike.coe_injective (by
        simp only [TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds,
          PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed])
      right_inv := fun _ ↦ SetLike.coe_injective (by
        simp only [PrecompactClosed.coe_toNonemptyCompacts, ClosedBoundeds.coe_toPrecompactClosed,
          TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds])
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [PrecompactClosed.dist_toNonemptyCompacts, ClosedBoundeds.dist_toPrecompactClosed] }

end QuasiconvexityTransfer

/-! ### Four-Way Equivalence (`QGeodExist`) and Path Representation Theorem (`RepThmPCl`) -/

section PrecompactRepresentation

private noncomputable def liftToCompletionPath {X : Type*} [MetricSpace X]
    (J : Set (PrecompactClosed X)) (γ : C(I, J)) : C(I, completionLift J) :=
  ⟨fun t ↦ ⟨(γ t : PrecompactClosed X).toCompletionCompacts,
      toCompletionCompacts_mem_completionLift (γ t).2⟩,
    Continuous.subtype_mk (PrecompactClosed.isometry_toCompletionCompacts.continuous.comp
      (continuous_subtype_val.comp γ.continuous)) _⟩

private lemma image_coe_precompactClosed {X : Type*} [MetricSpace X] (C : PrecompactClosed X) :
    (((↑) : X → Completion X) '' (C : Set X)) =
      (C.toCompletionCompacts : Set (Completion X)) ∩ range ((↑) : X → Completion X) := by
  rw [← image_preimage_eq_inter_range]
  exact congrArg ((((↑) : X → Completion X) '' ·))
    (PrecompactClosed.preimage_coe_toCompletionCompacts C).symm

/-- Given an `L`-Lipschitz path `γ : C(I, J)` from `A` to `B` in `J ⊆ PrecompactClosed X`,
there exists a maximal family `S` of `L`-Lipschitz paths in `Completion X` witnessing
`IsLipschitzDenseWeaklyXConnected` and recovering `γ` pointwise via
`((γ t : PrecompactClosed X) : Set X) = coe ⁻¹' closure {c t | c ∈ S}`. -/
theorem exists_maximal_completionPaths_of_precompactClosed {X : Type*} [MetricSpace X]
    {L : ℝ} (hL : 0 ≤ L) {J : Set (PrecompactClosed X)}
    {A B : PrecompactClosed X} (hA : A ∈ J) (hB : B ∈ J) (γ : C(I, J))
    (hγ0 : (γ 0 : PrecompactClosed X) = A) (hγ1 : (γ 1 : PrecompactClosed X) = B)
    (hγLip : LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X))) :
    ∃ S : Set C(I, Completion X),
      (∀ c ∈ S, LipschitzWith L.toNNReal c ∧
        c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧
      IsDenselyCompleteRel {(c 0, c 1) | c ∈ S}
        (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧
      (∀ t : I, ((γ t : PrecompactClosed X) : Set X) =
        ((↑) : X → Completion X) ⁻¹' closure {c t | c ∈ S}) ∧
      (∀ t : I, (((↑) : X → Completion X) '' ((γ t : PrecompactClosed X) : Set X)) =
        closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) ∧
      (∀ t : I, closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) =
        closure {c t | c ∈ S}) ∧
      (∀ S' : Set C(I, Completion X), S ⊆ S' →
        (∀ c ∈ S', LipschitzWith L.toNNReal c ∧
          c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) →
        (∀ t : I, closure {c t | c ∈ S'} ⊆ closure {c t | c ∈ S}) → S' = S) := by
  let γtilde := liftToCompletionPath J γ
  have hLip' : LipschitzWith L.toNNReal (fun t ↦ (γtilde t : NonemptyCompacts (Completion X))) :=
    fun s t ↦ by simpa only [γtilde, liftToCompletionPath, ContinuousMap.coe_mk, edist_dist,
      PrecompactClosed.dist_toCompletionCompacts] using hγLip s t
  obtain ⟨S, hEnd, hRel, hSlice, hMax⟩ := exists_maximal_lipschitzPaths_of_nonemptyCompacts hL
    (isStableCoveringCompacts_completionLift J) γtilde
    (Subtype.ext (by simp [γtilde, liftToCompletionPath, hγ0]) :
      γtilde 0 = ⟨A.toCompletionCompacts, toCompletionCompacts_mem_completionLift hA⟩)
    (Subtype.ext (by simp [γtilde, liftToCompletionPath, hγ1]) :
      γtilde 1 = ⟨B.toCompletionCompacts, toCompletionCompacts_mem_completionLift hB⟩) hLip'
  have hSlice' : ∀ t : I,
      closure {c t | c ∈ S} = ((γ t : PrecompactClosed X).toCompletionCompacts : Set _) := hSlice
  refine ⟨S, fun c hc ↦ by simpa only [SetLike.mem_coe,
      ← PrecompactClosed.coe_toCompletionCompacts] using hEnd c hc,
    by simpa only [← PrecompactClosed.coe_toCompletionCompacts] using hRel,
    fun t ↦ (hSlice' t).symm ▸
      (PrecompactClosed.preimage_coe_toCompletionCompacts (γ t : PrecompactClosed X)).symm,
    fun t ↦ by rw [hSlice' t]; exact image_coe_precompactClosed _,
    fun t ↦ by rw [hSlice' t, ← image_coe_precompactClosed _]
               exact ((γ t : PrecompactClosed X).coe_toCompletionCompacts).symm,
    fun S' hSS' hEnd'' hSub' ↦ hMax S' hSS' (fun c hc ↦ by simpa only [SetLike.mem_coe,
      ← PrecompactClosed.coe_toCompletionCompacts] using hEnd'' c hc)
      fun t ↦ (hSub' t).trans_eq (hSlice t)⟩

/-- Four-way equivalence for `L`-Lipschitz paths (`0 ≤ L`) between `A, B ∈ J` for
`J ⊆ PrecompactClosed X`. -/
theorem tfae_lipschitzPath_precompactClosed {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {J : Set (PrecompactClosed X)} {A B : PrecompactClosed X} (hA : A ∈ J) (hB : B ∈ J) :
    List.TFAE [
      ∃ γ : C(I, J), (γ 0 : PrecompactClosed X) = A ∧ (γ 1 : PrecompactClosed X) = B ∧
        LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X)),
      ∃ γtilde : C(I, completionLift J),
        (γtilde 0 : NonemptyCompacts (Completion X)) = A.toCompletionCompacts ∧
        (γtilde 1 : NonemptyCompacts (Completion X)) = B.toCompletionCompacts ∧
        LipschitzWith L.toNNReal (fun t ↦ (γtilde t : NonemptyCompacts (Completion X))) ∧
        ∀ t : I, ∃ C ∈ J, (((↑) : X → Completion X) '' (C : Set X)) =
          ((γtilde t : NonemptyCompacts (Completion X)) : Set (Completion X)) ∩
            range ((↑) : X → Completion X) ∧ closure (((↑) : X → Completion X) '' (C : Set X)) =
            ((γtilde t : NonemptyCompacts (Completion X)) : Set (Completion X)),
      ∃ S : Set C(I, Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c ∧
          c 0 ∈ A.toCompletionCompacts ∧ c 1 ∈ B.toCompletionCompacts) ∧
        IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A.toCompletionCompacts : Set (Completion X))
          (B.toCompletionCompacts : Set (Completion X)) ∧
        (∀ t : I, ∃ D ∈ completionLift J, (D : Set (Completion X)) = closure {c t | c ∈ S}) ∧
        (∀ t : I, ∃ C ∈ J, (((↑) : X → Completion X) '' (C : Set X)) =
          closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) ∧
        (∀ t : I, closure (closure {c t | c ∈ S} ∩ range ((↑) : X → Completion X)) =
          closure {c t | c ∈ S}) ∧
        (∀ S' : Set C(I, Completion X), S ⊆ S' → (∀ c ∈ S', LipschitzWith L.toNNReal c ∧
            c 0 ∈ A.toCompletionCompacts ∧ c 1 ∈ B.toCompletionCompacts) →
          (∀ t : I, closure {c t | c ∈ S'} ⊆ closure {c t | c ∈ S}) → S' = S),
      IsLipschitzDenseWeaklyXConnected L (PrecompactClosed.toClosedBoundeds '' J)
        A.toClosedBoundeds B.toClosedBoundeds] := by
  tfae_have 1 → 2 := fun ⟨γ, hγ0, hγ1, hγLip⟩ ↦ ⟨liftToCompletionPath J γ,
    by simp [liftToCompletionPath, hγ0], by simp [liftToCompletionPath, hγ1], fun s t ↦ by
      simpa only [liftToCompletionPath, ContinuousMap.coe_mk, edist_dist,
        PrecompactClosed.dist_toCompletionCompacts] using hγLip s t,
    fun t ↦ ⟨(γ t : PrecompactClosed X), (γ t).2, image_coe_precompactClosed _,
      ((γ t : PrecompactClosed X).coe_toCompletionCompacts).symm⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨γtilde, h0, h1, hLip, hTrace⟩
    obtain ⟨S, hEnd, hRel, hSlice, hMax⟩ := exists_maximal_lipschitzPaths_of_nonemptyCompacts hL
      (isStableCoveringCompacts_completionLift J) γtilde (Subtype.ext h0 : γtilde 0 =
        ⟨A.toCompletionCompacts, toCompletionCompacts_mem_completionLift hA⟩)
      (Subtype.ext h1 : γtilde 1 =
        ⟨B.toCompletionCompacts, toCompletionCompacts_mem_completionLift hB⟩) hLip
    refine ⟨S, hEnd, hRel, fun t ↦ ⟨_, (γtilde t).2, (hSlice t).symm⟩, fun t ↦ ?_, fun t ↦ ?_,
      fun S' hSS' hEnd' hSub' ↦ hMax S' hSS' hEnd' fun t ↦ (hSub' t).trans_eq (hSlice t)⟩
    · obtain ⟨C, hCJ, hCeq, -⟩ := hTrace t; exact ⟨C, hCJ, hCeq.trans (by rw [hSlice t])⟩
    · obtain ⟨C, -, hCeq, hCcl⟩ := hTrace t; rw [hSlice t, ← hCeq, hCcl]
  tfae_have 3 → 4 := by
    rintro ⟨S, hEnd, hRel, -, hTrace, hDense, -⟩
    refine ⟨hL, S, fun c hc ↦ (hEnd c hc).1,
      fun c hc ↦ by simpa only [SetLike.mem_coe, PrecompactClosed.coe_toClosedBoundeds,
        ← PrecompactClosed.coe_toCompletionCompacts] using (hEnd c hc).2,
      by simpa only [PrecompactClosed.coe_toClosedBoundeds,
        ← PrecompactClosed.coe_toCompletionCompacts] using hRel, fun t ↦ ?_, hDense⟩
    obtain ⟨C, hCJ, hCeq⟩ := hTrace t
    exact ⟨C.toClosedBoundeds, mem_image_of_mem _ hCJ, by
      simpa only [PrecompactClosed.coe_toClosedBoundeds] using hCeq⟩
  tfae_have 4 → 1 := fun h ↦ by
    obtain ⟨γ₀, hγ0, hγ1, hγLip⟩ := exists_lipschitzPath_of_isLipschitzDenseWeaklyXConnected
      (mem_image_of_mem _ hA) (mem_image_of_mem _ hB) h
    choose C hCJ hCeq using fun t : I ↦ (γ₀ t).2
    have hLipC : LipschitzWith L.toNNReal C := fun s t ↦ by
      simpa only [← PrecompactClosed.isometry_toClosedBoundeds.edist_eq, hCeq s, hCeq t] using
        hγLip s t
    exact ⟨⟨fun t ↦ ⟨C t, hCJ t⟩, Continuous.subtype_mk hLipC.continuous _⟩,
      PrecompactClosed.toClosedBoundeds_injective ((hCeq 0).trans (congrArg Subtype.val hγ0)),
      PrecompactClosed.toClosedBoundeds_injective ((hCeq 1).trans (congrArg Subtype.val hγ1)),
      hLipC⟩
  tfae_finish

/-- When a stable covering subspace `J ⊆ PrecompactClosed X` consists of compact sets, any
`L`-Lipschitz path `γ : C(I, J)` from `A` to `B` admits a maximal representation by `L`-Lipschitz
paths in `X` itself. -/
theorem exists_maximal_lipschitzPaths_of_precompactClosed_subset_compacts {X : Type*}
    [MetricSpace X] {L : ℝ} (hL : 0 ≤ L) {J : Set (PrecompactClosed X)}
    (hJ : IsStableCoveringPrecompact J)
    (hJK : J ⊆ range (NonemptyCompacts.toPrecompactClosed (X := X)))
    {A B : PrecompactClosed X} (hA : A ∈ J) (hB : B ∈ J) (γ : C(I, J))
    (hγ0 : (γ 0 : PrecompactClosed X) = A) (hγ1 : (γ 1 : PrecompactClosed X) = B)
    (hγLip : LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X))) :
    ∃ S : Set C(I, X),
      (∀ c ∈ S, LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
      IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
      (∀ t : I, closure {c t | c ∈ S} = ((γ t : PrecompactClosed X) : Set X)) ∧
      (∀ S' : Set C(I, X), S ⊆ S' →
        (∀ c ∈ S', LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) →
        (∀ t : I, closure {c t | c ∈ S'} ⊆ ((γ t : PrecompactClosed X) : Set X)) → S' = S) := by
  let K : Set (NonemptyCompacts X) := NonemptyCompacts.toPrecompactClosed ⁻¹' J
  have hK : IsStableCoveringCompacts K := isStableCoveringPrecompact_image_toPrecompactClosed_iff.mp
    ((image_preimage_eq_iff.mpr hJK).symm ▸ hJ)
  obtain ⟨AK, hAKA⟩ := hJK hA; obtain ⟨BK, hBKB⟩ := hJK hB
  choose C hCeq using fun t : I ↦ hJK (γ t).2
  have hCLip : LipschitzWith L.toNNReal C := fun s t ↦ by
    simpa only [← NonemptyCompacts.isometry_toPrecompactClosed.edist_eq, hCeq s, hCeq t] using
      hγLip s t
  let γK : C(I, K) := ⟨fun t ↦ ⟨C t, by
      change (C t).toPrecompactClosed ∈ J; rw [hCeq t]; exact (γ t).2⟩,
    Continuous.subtype_mk hCLip.continuous fun t ↦ by
      change (C t).toPrecompactClosed ∈ J; rw [hCeq t]; exact (γ t).2⟩
  have hinj := (NonemptyCompacts.isometry_toPrecompactClosed (X := X)).injective
  obtain ⟨S, hEnd, hRel, hSlice, hMax⟩ := exists_maximal_lipschitzPaths_of_nonemptyCompacts hL hK γK
    (Subtype.ext (hinj ((hCeq 0).trans (hγ0.trans hAKA.symm))) :
      γK 0 = ⟨AK, mem_preimage.mpr (hAKA.symm ▸ hA)⟩)
    (Subtype.ext (hinj ((hCeq 1).trans (hγ1.trans hBKB.symm))) :
      γK 1 = ⟨BK, mem_preimage.mpr (hBKB.symm ▸ hB)⟩) hCLip
  have hAeq : (AK : Set X) = A := by rw [← hAKA, NonemptyCompacts.coe_toPrecompactClosed]
  have hBeq : (BK : Set X) = B := by rw [← hBKB, NonemptyCompacts.coe_toPrecompactClosed]
  have hCcoe : ∀ t : I, ((γK t : NonemptyCompacts X) : Set X) =
      ((γ t : PrecompactClosed X) : Set X) := fun t ↦ by
    change (C t : Set X) = _; rw [← NonemptyCompacts.coe_toPrecompactClosed, hCeq t]
  refine ⟨S, fun c hc ↦ by simpa only [← SetLike.mem_coe, hAeq, hBeq] using hEnd c hc,
    by simpa only [hAeq, hBeq] using hRel, fun t ↦ (hSlice t).trans (hCcoe t), fun S' hSS' hEnd'
      hSub' ↦ hMax S' hSS' (fun c hc ↦ by
        simpa only [← SetLike.mem_coe, hAeq, hBeq] using hEnd' c hc)
      fun t ↦ (hSub' t).trans_eq (hCcoe t).symm⟩

/-- Path Representation Theorem in `PrecompactClosed X` (`RepThmPCl`): existence of an
`L`-Lipschitz path in a stable covering subspace `J ⊆ PrecompactClosed X` from `A` to `B` is
equivalent to `IsLipschitzDenseWeaklyXConnected`, every such path admits a maximal
completion-path representation recovering `γ t` by preimage, and when `J` consists of compact
sets it admits a maximal representation by `L`-Lipschitz paths in `X`. -/
theorem repThmPCl {X : Type*} [MetricSpace X] {L : ℝ} (hL : 0 ≤ L)
    {J : Set (PrecompactClosed X)} (hJ : IsStableCoveringPrecompact J)
    {A B : PrecompactClosed X} (hA : A ∈ J) (hB : B ∈ J) :
    ((∃ γ : C(I, J), (γ 0 : PrecompactClosed X) = A ∧ (γ 1 : PrecompactClosed X) = B ∧
        LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X))) ↔
      IsLipschitzDenseWeaklyXConnected L (PrecompactClosed.toClosedBoundeds '' J)
        A.toClosedBoundeds B.toClosedBoundeds) ∧
    (∀ γ : C(I, J), (γ 0 : PrecompactClosed X) = A → (γ 1 : PrecompactClosed X) = B →
      LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X)) →
      ∃ S : Set C(I, Completion X), (∀ c ∈ S, LipschitzWith L.toNNReal c ∧
          c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) ∧
        IsDenselyCompleteRel {(c 0, c 1) | c ∈ S}
          (closure ((↑) '' (A : Set X))) (closure ((↑) '' (B : Set X))) ∧
        (∀ t : I, ((γ t : PrecompactClosed X) : Set X) =
          ((↑) : X → Completion X) ⁻¹' closure {c t | c ∈ S}) ∧
        (∀ S' : Set C(I, Completion X), S ⊆ S' → (∀ c ∈ S', LipschitzWith L.toNNReal c ∧
            c 0 ∈ closure ((↑) '' (A : Set X)) ∧ c 1 ∈ closure ((↑) '' (B : Set X))) →
          (∀ t : I, closure {c t | c ∈ S'} ⊆ closure {c t | c ∈ S}) → S' = S)) ∧
    (J ⊆ range (NonemptyCompacts.toPrecompactClosed (X := X)) →
      ∀ γ : C(I, J), (γ 0 : PrecompactClosed X) = A → (γ 1 : PrecompactClosed X) = B →
      LipschitzWith L.toNNReal (fun t ↦ (γ t : PrecompactClosed X)) →
      ∃ S : Set C(I, X), (∀ c ∈ S, LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) ∧
        IsDenselyCompleteRel {(c 0, c 1) | c ∈ S} (A : Set X) (B : Set X) ∧
        (∀ t : I, closure {c t | c ∈ S} = ((γ t : PrecompactClosed X) : Set X)) ∧
        (∀ S' : Set C(I, X), S ⊆ S' → (∀ c ∈ S', LipschitzWith L.toNNReal c ∧ c 0 ∈ A ∧ c 1 ∈ B) →
          (∀ t : I, closure {c t | c ∈ S'} ⊆ ((γ t : PrecompactClosed X) : Set X)) → S' = S)) :=
  ⟨(tfae_lipschitzPath_precompactClosed hL hA hB).out 1 4, fun γ h0 h1 hLip ↦
    let ⟨S, hEnd, hRel, hPre, _, _, hMax⟩ :=
      exists_maximal_completionPaths_of_precompactClosed hL hA hB γ h0 h1 hLip
    ⟨S, hEnd, hRel, hPre, hMax⟩,
  fun hJK γ h0 h1 hLip ↦
    exists_maximal_lipschitzPaths_of_precompactClosed_subset_compacts hL hJ hJK hA hB γ h0 h1 hLip⟩

end PrecompactRepresentation

/-! ### Separating Examples (`CEx3Rmk` and `WeakConnRmk`) -/

section Counterexamples

/-- The natural numbers `ℕ` equipped with the discrete `0`-`1` metric. -/
@[ext]
structure DiscreteNat where
  /-- Underlying natural number. -/
  val : ℕ
  deriving DecidableEq

namespace DiscreteNat

/-- The constructor `DiscreteNat.mk` is injective. -/
theorem mk_injective : Function.Injective DiscreteNat.mk := fun _ _ h ↦ congrArg DiscreteNat.val h

/-- Discrete `0`-`1` metric space structure on `DiscreteNat`. -/
noncomputable instance instMetricSpace : MetricSpace DiscreteNat where
  dist a b := if a = b then 0 else 1
  dist_self a := by simp
  dist_comm a b := by split_ifs with h1 h2 <;> simp_all [eq_comm]
  dist_triangle a b c := by split_ifs <;> simp_all
  eq_of_dist_eq_zero {a b} h := by by_contra hne; simp [hne] at h

/-- Definitional unfolding of distance on `DiscreteNat`. -/
theorem dist_def (a b : DiscreteNat) : dist a b = if a = b then 0 else 1 := rfl

/-- Distance between distinct elements of `DiscreteNat` equals `1`. -/
@[simp, grind =] theorem dist_eq_one_of_ne {a b : DiscreteNat} (h : a ≠ b) : dist a b = 1 := by
  simp [dist_def, h]

/-- Every distance in `DiscreteNat` is at most `1`. -/
theorem dist_le_one (a b : DiscreteNat) : dist a b ≤ 1 := by rw [dist_def]; split_ifs <;> norm_num

/-- `DiscreteNat` has discrete topology. -/
instance instDiscreteTopology : DiscreteTopology DiscreteNat :=
  DiscreteTopology.of_forall_le_dist zero_lt_one fun _ _ h ↦ by simp [h]

end DiscreteNat

/-- Separating example (`CEx3Rmk`): on `DiscreteNat`, the strictly increasing sequence
`A n = {0, ..., n}` in `PrecompactClosed DiscreteNat` has union `B = univ`, yet
`dist (A n).toClosedBoundeds B = 1` for all `n` and does not tend to `0`. -/
theorem exists_strictMono_tendsto_union_not_tendsto_hausdorffDist :
    ∃ (A : ℕ → PrecompactClosed DiscreteNat) (B : ClosedBoundeds DiscreteNat),
      StrictMono (fun n ↦ ((A n : PrecompactClosed DiscreteNat) : Set DiscreteNat)) ∧
      (⋃ n, ((A n : PrecompactClosed DiscreteNat) : Set DiscreteNat)) = (B : Set DiscreteNat) ∧
      (∀ n, dist (A n).toClosedBoundeds B = 1) ∧
      ¬ Tendsto (fun n ↦ dist (A n).toClosedBoundeds B) atTop (𝓝 0) := by
  let A : ℕ → PrecompactClosed DiscreteNat := fun n ↦
    ⟨{x : DiscreteNat | x.val ≤ n}, ⟨⟨0⟩, Nat.zero_le n⟩, isClosed_discrete _,
      ((Finset.range (n + 1)).finite_toSet.image DiscreteNat.mk).subset (fun x hx ↦
        ⟨x.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hx)), rfl⟩)
        |>.totallyBounded⟩
  let B : ClosedBoundeds DiscreteNat := ⟨univ, ⟨⟨0⟩, trivial⟩, isClosed_univ,
    (Metric.isBounded_iff_subset_closedBall ⟨0⟩).mpr
      ⟨1, fun x _ ↦ Metric.mem_closedBall.mpr (DiscreteNat.dist_le_one x ⟨0⟩)⟩⟩
  have hmono : StrictMono (fun n ↦ ((A n : PrecompactClosed DiscreteNat) : Set DiscreteNat)) :=
    strictMono_nat_of_lt_succ fun n ↦ ⟨fun _ hx ↦ Nat.le_succ_of_le hx, fun hsub ↦
      Nat.not_succ_le_self n (show (⟨n + 1⟩ : DiscreteNat) ∈ (A n : Set DiscreteNat) from
        hsub (le_rfl : n + 1 ≤ n + 1))⟩
  have hunion : (⋃ n, ((A n : PrecompactClosed DiscreteNat) : Set DiscreteNat)) = (B : Set _) :=
    eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ⟨x.val, show x.val ≤ x.val from le_rfl⟩
  have hdist : ∀ n, dist (A n).toClosedBoundeds B = 1 := fun n ↦ le_antisymm
    ((ClosedBoundeds.dist_le_iff_infDist zero_le_one).mpr
      ⟨fun x _ ↦ (Metric.infDist_le_dist_of_mem (y := ⟨0⟩) trivial).trans
        (DiscreteNat.dist_le_one _ _), fun x _ ↦ (Metric.infDist_le_dist_of_mem (y := ⟨0⟩)
        (show (⟨0⟩ : DiscreteNat) ∈ ((A n).toClosedBoundeds : Set DiscreteNat) by
          rw [PrecompactClosed.coe_toClosedBoundeds]; exact Nat.zero_le n)).trans
        (DiscreteNat.dist_le_one _ _)⟩)
    (by
      rw [dist_comm]
      refine ((Metric.le_infDist ((A n).toClosedBoundeds).nonempty).mpr fun a ha ↦ ?_).trans
        (ClosedBoundeds.infDist_le_dist_of_mem (s := B) (t := (A n).toClosedBoundeds)
          (x := (⟨n + 1⟩ : DiscreteNat)) trivial)
      rw [SetLike.mem_coe, PrecompactClosed.mem_toClosedBoundeds] at ha
      exact (DiscreteNat.dist_eq_one_of_ne fun h ↦ by
        subst h; exact Nat.not_succ_le_self n ha).ge)
  refine ⟨A, B, hmono, hunion, hdist, fun ht ↦ ?_⟩
  have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ)))
    (ht.congr fun n ↦ hdist n)
  norm_num at hlim

/-- Separating example (`WeakConnRmk`): on `ℚ`, `t ↦ [t, t + 1] ∩ ℚ` is a geodesic in
`PrecompactClosed ℚ` from `[0, 1] ∩ ℚ` to `[1, 2] ∩ ℚ`, yet its endpoints are not
`L`-Lipschitz `ℚ`-connected in `univ : Set (ClosedBoundeds ℚ)` for any `L : ℝ`. -/
theorem exists_geodesic_precompactClosed_rat_not_isLipschitzXConnected :
    ∃ γ : C(I, PrecompactClosed ℚ), γ ∈ TauCeti.geodesicPaths (PrecompactClosed ℚ) ∧
      (γ 0 : Set ℚ) = {q : ℚ | 0 ≤ q ∧ q ≤ 1} ∧ (γ 1 : Set ℚ) = {q : ℚ | 1 ≤ q ∧ q ≤ 2} ∧
      dist (γ 0) (γ 1) = 1 ∧ ¬ IsLipschitzXConnected 1 (univ : Set (ClosedBoundeds ℚ))
        (γ 0).toClosedBoundeds (γ 1).toClosedBoundeds ∧ ∀ L : ℝ, ¬ IsLipschitzXConnected L
        (univ : Set (ClosedBoundeds ℚ)) (γ 0).toClosedBoundeds (γ 1).toClosedBoundeds := by
  let S : I → Set ℚ := fun t ↦ {q : ℚ | (t : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) + 1}
  let γFun : I → PrecompactClosed ℚ := fun t ↦ ⟨S t, ⟨1, by simpa using t.2.2, by simp [t.2.1]⟩,
    isClosed_Icc.preimage Rat.continuous_coe_real, TotallyBounded.subset (fun q hq ↦
      show q ∈ Icc (0 : ℚ) 2 from ⟨by exact_mod_cast (t.2.1.trans hq.1 : (0 : ℝ) ≤ q),
        by exact_mod_cast (hq.2.trans (by push_cast; linarith [t.2.2]) : (q : ℝ) ≤ ((2 : ℚ) : ℝ))⟩)
      (Rat.totallyBounded_Icc 0 2)⟩
  have hinf_le : ∀ u v : I, ∀ p ∈ S u, Metric.infDist p (S v) ≤ |(u : ℝ) - v| := by
    intro u v p ⟨hpu1, hpu2⟩; refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rcases le_total (v : ℝ) (p : ℝ) with hvp | hpv
    · rcases le_total (p : ℝ) ((v : ℝ) + 1) with hpv1 | hv1p
      · rw [Metric.infDist_zero_of_mem (show p ∈ S v from ⟨hvp, hpv1⟩)]
        exact add_pos_of_nonneg_of_pos (abs_nonneg _) hε
      · obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn
          (max_lt (show (v : ℝ) < v + 1 by linarith) (sub_lt_self ((v : ℝ) + 1) hε))
        refine (Metric.infDist_le_dist_of_mem (show q ∈ S v from
          ⟨(le_max_left _ _).trans hqlo.le, hqhi.le⟩)).trans_lt ?_
        rw [Rat.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hqhi.le.trans hv1p))]
        linarith [(le_max_right _ _).trans_lt hqlo, le_abs_self ((u : ℝ) - v)]
    · obtain ⟨q, hqlo, hqhi⟩ := exists_rat_btwn
        (lt_min (show (v : ℝ) < v + 1 by linarith) (lt_add_of_pos_right (v : ℝ) hε))
      refine (Metric.infDist_le_dist_of_mem (show q ∈ S v from
        ⟨hqlo.le, hqhi.le.trans (min_le_left _ _)⟩)).trans_lt ?_
      rw [Rat.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hpv.trans hqlo.le))]
      linarith [hqhi.trans_le (min_le_right _ _), neg_le_abs ((u : ℝ) - v)]
  have hdist_le : ∀ s t : I, dist (γFun s) (γFun t) ≤ |(s : ℝ) - t| := fun s t ↦
    (PrecompactClosed.dist_le_iff_infDist (abs_nonneg _)).mpr
      ⟨fun p hp ↦ hinf_le s t p hp, fun q hq ↦ by rw [abs_sub_comm]; exact hinf_le t s q hq⟩
  let γ : C(I, PrecompactClosed ℚ) := ⟨γFun, (LipschitzWith.of_dist_le_mul (K := 1) fun s t ↦ by
    simpa only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using
      hdist_le s t).continuous⟩
  have hγ0 : (γ 0 : Set ℚ) = {q : ℚ | 0 ≤ q ∧ q ≤ 1} := by
    ext q; change q ∈ S 0 ↔ _; simp only [S, Icc.coe_zero, zero_add, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩⟩
  have hγ1 : (γ 1 : Set ℚ) = {q : ℚ | 1 ≤ q ∧ q ≤ 2} := by
    ext q; change q ∈ S 1 ↔ _; simp only [S, Icc.coe_one, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, ?_⟩⟩
    · have hq2 : (q : ℝ) ≤ ((2 : ℚ) : ℝ) := by norm_num at h2 ⊢; exact h2
      exact_mod_cast hq2
    · have hq2 : (q : ℝ) ≤ 2 := by exact_mod_cast h2
      linarith
  have hdist01 : dist (γ 0) (γ 1) = 1 := le_antisymm
    ((show dist (γFun 0) (γFun 1) ≤ _ from hdist_le 0 1).trans_eq (by simp))
    (((Metric.le_infDist (γ 1).nonempty).mpr fun q hq ↦ by
        rw [hγ1] at hq; rw [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (by exact_mod_cast (le_trans zero_le_one hq.1))]; exact_mod_cast hq.1).trans
      (PrecompactClosed.infDist_le_dist_of_mem (A := γ 0) (B := γ 1) (a := (0 : ℚ))
        (by rw [← SetLike.mem_coe, hγ0]; exact ⟨le_rfl, zero_le_one⟩)))
  have hgeod : γ ∈ TauCeti.geodesicPaths (PrecompactClosed ℚ) :=
    ((geodCharLmm γ).out 1 2).mpr fun s t ↦ by rw [hdist01, one_mul]; exact hdist_le s t
  have hnot_conn : ∀ L : ℝ, ¬ IsLipschitzXConnected L (univ : Set (ClosedBoundeds ℚ))
      (γ 0).toClosedBoundeds (γ 1).toClosedBoundeds := fun L hL ↦ by
    rcases isLipschitzXConnected_iff.mp hL with ⟨_, F, -, hEnd, hRel, -⟩
    have h0_mem : (0 : ℚ) ∈ ((γ 0).toClosedBoundeds : Set ℚ) := by
      rw [PrecompactClosed.coe_toClosedBoundeds, hγ0]; exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨_, ⟨-, _, -, c, hcF, hceq⟩, hadist⟩ := Metric.mem_closure_iff.mp
      ((isDenselyCompleteRel_iff.mp hRel).2.1 h0_mem) (1 / 2) (by norm_num)
    rcases Prod.ext_iff.mp hceq with ⟨rfl, rfl⟩
    have hconst : c 1 = c 0 := (isPreconnected_univ.image c c.continuous.continuousOn).subsingleton
      (mem_image_of_mem c (mem_univ 1)) (mem_image_of_mem c (mem_univ 0))
    have hc1 : c 0 ∈ (γ 1 : Set ℚ) := by
      rw [← hconst]; exact PrecompactClosed.mem_toClosedBoundeds.mp (hEnd c hcF).2
    rw [hγ1] at hc1; rw [Rat.dist_eq, Rat.cast_zero, zero_sub, abs_neg] at hadist
    linarith [le_abs_self (c 0 : ℝ), (by exact_mod_cast hc1.1 : (1 : ℝ) ≤ c 0)]
  exact ⟨γ, hgeod, hγ0, hγ1, hdist01, hnot_conn 1, hnot_conn⟩

/-- Closedness of `PrecompactClosed X` in `ClosedBoundeds X` (`CEx3Rmk`). -/
theorem isClosed_range_precompactClosed_toClosedBoundeds (X : Type*) [MetricSpace X] :
    IsClosed (range (PrecompactClosed.toClosedBoundeds (X := X))) :=
  PrecompactClosed.isClosed_range_toClosedBoundeds

/-- Separating example (`DenseCompl` / `QGeodSuff`): on `ℚ`, `A = {0}` and `B = {1}` are
`2`-Lipschitz weakly `ℚ`-connected in `J = range (FiniteSubset.toClosedBoundeds (n := 2))` via
`γ₁ t = max 0 (2t - 1)` and `γ₂ t = min 1 (2t)` in `Completion ℚ`, yet no continuous path in `J`
connects `⟨A, hA⟩` to `⟨B, hB⟩`. -/
theorem exists_weaklyXConnected_rat_not_exists_path :
    ∃ (J : Set (ClosedBoundeds ℚ)) (A B : ClosedBoundeds ℚ) (hA : A ∈ J) (hB : B ∈ J),
      IsStableCoveringSubspace J ∧
      J ⊆ range (PrecompactClosed.toClosedBoundeds (X := ℚ)) ∧
      IsLipschitzWeaklyXConnected 2 J A B ∧
      ¬ ∃ γ : C(I, J), γ 0 = ⟨A, hA⟩ ∧ γ 1 = ⟨B, hB⟩ := by
  let A₀ : FiniteSubset ℚ 2 := FiniteSubset.ofSingleton (by decide : 1 ≤ 2) (0 : ℚ)
  let B₀ : FiniteSubset ℚ 2 := FiniteSubset.ofSingleton (by decide : 1 ≤ 2) (1 : ℚ)
  let A : ClosedBoundeds ℚ := A₀.toClosedBoundeds
  let B : ClosedBoundeds ℚ := B₀.toClosedBoundeds
  let J : Set (ClosedBoundeds ℚ) := range (FiniteSubset.toClosedBoundeds (X := ℚ) (n := 2))
  have hA : A ∈ J := ⟨A₀, rfl⟩
  have hB : B ∈ J := ⟨B₀, rfl⟩
  have hJ_stab : IsStableCoveringSubspace J := by
    have himg : J = PrecompactClosed.toClosedBoundeds ''
        range (FiniteSubset.toPrecompactClosed (X := ℚ) (n := 2)) := by
      ext D; simp only [J, mem_image, mem_range, exists_exists_eq_and,
        FiniteSubset.toClosedBoundeds_def]
    rw [himg, isStableCoveringSubspace_image_toBoundedClosed_iff]
    exact isStableCoveringPrecompact_range_finiteSubset ℚ (by decide : 1 ≤ 2)
  have hJ_pre : J ⊆ range (PrecompactClosed.toClosedBoundeds (X := ℚ)) := by
    rintro _ ⟨C, rfl⟩; exact ⟨C.toPrecompactClosed, (FiniteSubset.toClosedBoundeds_def C).symm⟩
  have hcoe_iso : Isometry ((↑) : ℚ → ℝ) :=
    Isometry.of_dist_eq fun x y ↦ by rw [Real.dist_eq, Rat.dist_eq]
  let di : IsDenseInducing ((↑) : ℚ → ℝ) :=
    hcoe_iso.isUniformInducing.isDenseInducing Rat.denseRange_cast
  let emb : ℝ → Completion ℚ := di.extend ((↑) : ℚ → Completion ℚ)
  have hemb_uc : UniformContinuous emb := uniformContinuous_uniformly_extend
    hcoe_iso.isUniformInducing Rat.denseRange_cast (Completion.uniformContinuous_coe ℚ)
  have hemb_coe : ∀ q : ℚ, emb q = (q : Completion ℚ) := fun q ↦
    di.extend_eq (Completion.continuous_coe ℚ) q
  have hemb_iso : Isometry emb := Isometry.of_dist_eq fun x y ↦ by
    have h1 : ∀ z : ℝ, ∀ q : ℚ, dist (emb z) (emb q) = dist z q := fun z q ↦
      Rat.denseRange_cast.induction_on z
        (isClosed_eq (hemb_uc.continuous.dist continuous_const)
          (continuous_id.dist continuous_const))
        fun p ↦ by rw [hemb_coe p, hemb_coe q, Completion.dist_eq, Rat.dist_eq, Real.dist_eq]
    exact Rat.denseRange_cast.induction_on y
      (isClosed_eq (continuous_const.dist hemb_uc.continuous)
        (continuous_const.dist continuous_id))
      fun q ↦ h1 x q
  let γ₁Fun : I → ℝ := fun t ↦ max 0 (2 * (t : ℝ) - 1)
  let γ₂Fun : I → ℝ := fun t ↦ min 1 (2 * (t : ℝ))
  have hγ₁Fun_lip : LipschitzWith (2 : ℝ).toNNReal γ₁Fun := LipschitzWith.of_dist_le' fun s t ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (abs_max_sub_max_le_max 0 (2 * (s : ℝ) - 1) 0 (2 * (t : ℝ) - 1)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show (2 * (s : ℝ) - 1) - (2 * (t : ℝ) - 1) = 2 * ((s : ℝ) - t) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hγ₂Fun_lip : LipschitzWith (2 : ℝ).toNNReal γ₂Fun := LipschitzWith.of_dist_le' fun s t ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    refine (abs_min_sub_min_le_max 1 (2 * (s : ℝ)) 1 (2 * (t : ℝ))).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  let γ₁ : C(I, Completion ℚ) := ⟨fun t ↦ emb (γ₁Fun t),
    hemb_iso.continuous.comp hγ₁Fun_lip.continuous⟩
  let γ₂ : C(I, Completion ℚ) := ⟨fun t ↦ emb (γ₂Fun t),
    hemb_iso.continuous.comp hγ₂Fun_lip.continuous⟩
  have hγ₁_lip : LipschitzWith (2 : ℝ).toNNReal γ₁ := fun s t ↦
    (hemb_iso.edist_eq _ _).trans_le (hγ₁Fun_lip s t)
  have hγ₂_lip : LipschitzWith (2 : ℝ).toNNReal γ₂ := fun s t ↦
    (hemb_iso.edist_eq _ _).trans_le (hγ₂Fun_lip s t)
  have hγ₁0 : γ₁ 0 = ((0 : ℚ) : Completion ℚ) := by
    change emb (max 0 (2 * ((0 : I) : ℝ) - 1)) = ((0 : ℚ) : Completion ℚ)
    rw [Icc.coe_zero, mul_zero, zero_sub, max_eq_left (by norm_num), ← Rat.cast_zero, hemb_coe]
  have hγ₁1 : γ₁ 1 = ((1 : ℚ) : Completion ℚ) := by
    change emb (max 0 (2 * ((1 : I) : ℝ) - 1)) = ((1 : ℚ) : Completion ℚ)
    rw [Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num, max_eq_right (by norm_num),
      ← Rat.cast_one, hemb_coe]
  have hγ₂0 : γ₂ 0 = ((0 : ℚ) : Completion ℚ) := by
    change emb (min 1 (2 * ((0 : I) : ℝ))) = ((0 : ℚ) : Completion ℚ)
    rw [Icc.coe_zero, mul_zero, min_eq_right (by norm_num), ← Rat.cast_zero, hemb_coe]
  have hγ₂1 : γ₂ 1 = ((1 : ℚ) : Completion ℚ) := by
    change emb (min 1 (2 * ((1 : I) : ℝ))) = ((1 : ℚ) : Completion ℚ)
    rw [Icc.coe_one, mul_one, min_eq_left (by norm_num), ← Rat.cast_one, hemb_coe]
  have h0A : ((0 : ℚ) : Completion ℚ) ∈ closure (((↑) : ℚ → Completion ℚ) '' (A : Set ℚ)) :=
    subset_closure ⟨0, by simp [A, A₀], rfl⟩
  have h1B : ((1 : ℚ) : Completion ℚ) ∈ closure (((↑) : ℚ → Completion ℚ) '' (B : Set ℚ)) :=
    subset_closure ⟨1, by simp [B, B₀], rfl⟩
  let S : Set C(I, Completion ℚ) := {γ₁, γ₂}
  have hA_cl :
      closure (((↑) : ℚ → Completion ℚ) '' (A : Set ℚ)) = {((0 : ℚ) : Completion ℚ)} := by
    have himg : ((↑) : ℚ → Completion ℚ) '' (A : Set ℚ) = {((0 : ℚ) : Completion ℚ)} := by
      ext z; simp [A, A₀]
    rw [himg, closure_singleton]
  have hB_cl :
      closure (((↑) : ℚ → Completion ℚ) '' (B : Set ℚ)) = {((1 : ℚ) : Completion ℚ)} := by
    have himg : ((↑) : ℚ → Completion ℚ) '' (B : Set ℚ) = {((1 : ℚ) : Completion ℚ)} := by
      ext z; simp [B, B₀]
    rw [himg, closure_singleton]
  have hWConn : IsLipschitzWeaklyXConnected 2 J A B := by
    refine ⟨by norm_num, S, ?_, ?_, ?_, ?_⟩
    · rintro c (rfl | rfl)
      · exact hγ₁_lip
      · exact hγ₂_lip
    · rintro c (rfl | rfl)
      · exact ⟨hγ₁0 ▸ h0A, hγ₁1 ▸ h1B⟩
      · exact ⟨hγ₂0 ▸ h0A, hγ₂1 ▸ h1B⟩
    · refine isDenselyCompleteRel_iff.mpr ⟨?_, ?_, ?_⟩
      · rintro _ ⟨c, rfl | rfl, rfl⟩
        · exact ⟨hγ₁0 ▸ h0A, hγ₁1 ▸ h1B⟩
        · exact ⟨hγ₂0 ▸ h0A, hγ₂1 ▸ h1B⟩
      · rw [hA_cl, hB_cl]; intro a ha; rw [mem_singleton_iff.mp ha]
        exact subset_closure ⟨mem_singleton _, (1 : ℚ), mem_singleton _,
          γ₁, mem_insert γ₁ {γ₂}, Prod.ext hγ₁0 hγ₁1⟩
      · rw [hA_cl, hB_cl]; intro b hb; rw [mem_singleton_iff.mp hb]
        exact subset_closure ⟨mem_singleton _, (0 : ℚ), mem_singleton _,
          γ₁, mem_insert γ₁ {γ₂}, Prod.ext hγ₁0 hγ₁1⟩
    · intro t
      have hcl : closure {c t | c ∈ S} = {γ₁ t, γ₂ t} := by
        have hset : {c t | c ∈ S} = {γ₁ t, γ₂ t} := by
          ext z; exact ⟨by rintro ⟨c, rfl | rfl, rfl⟩ <;> simp,
            by rintro (rfl | rfl) <;> [exact ⟨γ₁, Or.inl rfl, rfl⟩; exact ⟨γ₂, Or.inr rfl, rfl⟩]⟩
        rw [hset, ({γ₁ t, γ₂ t} : Set (Completion ℚ)).toFinite.isClosed.closure_eq]
      rw [hcl]
      have hemb_mem : ∀ x : ℝ, emb x ∈ range ((↑) : ℚ → Completion ℚ) ↔ ∃ q : ℚ, (q : ℝ) = x :=
        fun x ↦ ⟨fun ⟨q, hq⟩ ↦ ⟨q, hemb_iso.injective ((hemb_coe q).trans hq)⟩,
          fun ⟨q, hq⟩ ↦ ⟨q, hq ▸ (hemb_coe q).symm⟩⟩
      rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
      · have hγ₁t : γ₁ t = ((0 : ℚ) : Completion ℚ) := by
          change emb (max 0 (2 * (t : ℝ) - 1)) = ((0 : ℚ) : Completion ℚ)
          rw [max_eq_left (by linarith), ← Rat.cast_zero, hemb_coe]
        have hγ₂t : γ₂ t = emb (2 * (t : ℝ)) := by
          change emb (min 1 (2 * (t : ℝ))) = emb (2 * (t : ℝ))
          rw [min_eq_right (by linarith)]
        by_cases hrat : ∃ q : ℚ, (q : ℝ) = 2 * (t : ℝ)
        · obtain ⟨q, hq⟩ := hrat
          have hγ₂q : γ₂ t = ((q : ℚ) : Completion ℚ) := by rw [hγ₂t, ← hq, hemb_coe]
          refine ⟨(FiniteSubset.ofPair (le_rfl : 2 ≤ 2) (0 : ℚ) q).toClosedBoundeds,
            ⟨_, rfl⟩, ?_⟩
          ext z
          simp only [FiniteSubset.coe_toClosedBoundeds, FiniteSubset.toSet_ofPair,
            mem_image, mem_insert_iff, mem_singleton_iff, mem_inter_iff, mem_range]
          rw [hγ₁t, hγ₂q]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases hw with hw | hw <;> [exact ⟨Or.inl (by rw [hw]), 0, by rw [hw]⟩;
              exact ⟨Or.inr (by rw [hw]), q, by rw [hw]⟩]
          · rintro ⟨hz, _⟩
            rcases hz with rfl | rfl <;> [exact ⟨0, Or.inl rfl, rfl⟩; exact ⟨q, Or.inr rfl, rfl⟩]
        · have hnot : γ₂ t ∉ range ((↑) : ℚ → Completion ℚ) := by
            rw [hγ₂t, hemb_mem]; exact hrat
          refine ⟨A, hA, ?_⟩
          ext z
          simp only [A, A₀, FiniteSubset.coe_toClosedBoundeds, FiniteSubset.ofSingleton_toSet,
            mem_image, mem_singleton_iff, mem_inter_iff, mem_insert_iff, exists_eq_left]
          rw [hγ₁t]
          exact ⟨fun hz ↦ ⟨Or.inl hz.symm, 0, hz⟩, fun ⟨hz, hzr⟩ ↦
            hz.elim (fun h ↦ h.symm) fun h ↦ absurd (h ▸ hzr) hnot⟩
      · have hγ₂t : γ₂ t = ((1 : ℚ) : Completion ℚ) := by
          change emb (min 1 (2 * (t : ℝ))) = ((1 : ℚ) : Completion ℚ)
          rw [min_eq_left (by linarith), ← Rat.cast_one, hemb_coe]
        have hγ₁t : γ₁ t = emb (2 * (t : ℝ) - 1) := by
          change emb (max 0 (2 * (t : ℝ) - 1)) = emb (2 * (t : ℝ) - 1)
          rw [max_eq_right (by linarith)]
        by_cases hrat : ∃ q : ℚ, (q : ℝ) = 2 * (t : ℝ) - 1
        · obtain ⟨q, hq⟩ := hrat
          have hγ₁q : γ₁ t = ((q : ℚ) : Completion ℚ) := by rw [hγ₁t, ← hq, hemb_coe]
          refine ⟨(FiniteSubset.ofPair (le_rfl : 2 ≤ 2) q (1 : ℚ)).toClosedBoundeds,
            ⟨_, rfl⟩, ?_⟩
          ext z
          simp only [FiniteSubset.coe_toClosedBoundeds, FiniteSubset.toSet_ofPair,
            mem_image, mem_insert_iff, mem_singleton_iff, mem_inter_iff, mem_range]
          rw [hγ₁q, hγ₂t]
          constructor
          · rintro ⟨w, hw, rfl⟩
            rcases hw with hw | hw <;> [exact ⟨Or.inl (by rw [hw]), q, by rw [hw]⟩;
              exact ⟨Or.inr (by rw [hw]), 1, by rw [hw]⟩]
          · rintro ⟨hz, _⟩
            rcases hz with rfl | rfl <;> [exact ⟨q, Or.inl rfl, rfl⟩; exact ⟨1, Or.inr rfl, rfl⟩]
        · have hnot : γ₁ t ∉ range ((↑) : ℚ → Completion ℚ) := by
            rw [hγ₁t, hemb_mem]; exact hrat
          refine ⟨B, hB, ?_⟩
          ext z
          simp only [B, B₀, FiniteSubset.coe_toClosedBoundeds, FiniteSubset.ofSingleton_toSet,
            mem_image, mem_singleton_iff, mem_inter_iff, mem_insert_iff, exists_eq_left]
          rw [hγ₂t]
          exact ⟨fun hz ↦ ⟨Or.inr hz.symm, 1, hz⟩, fun ⟨hz, hzr⟩ ↦
            hz.elim (fun h ↦ absurd (h ▸ hzr) hnot) fun h ↦ h.symm⟩
  refine ⟨J, A, B, hA, hB, hJ_stab, hJ_pre, hWConn, ?_⟩
  rintro ⟨γ, hγ0, hγ1⟩
  let r : ℝ := 1 / Real.sqrt 2
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_pos : 0 < r := one_div_pos.mpr hsqrt_pos
  have hr_lt_one : r < 1 :=
    (div_lt_one hsqrt_pos).mpr (Real.lt_sqrt_of_sq_lt (by norm_num))
  have hr_ne_rat : ∀ q : ℚ, (q : ℝ) ≠ r := fun q hq ↦ by
    have hsq : (q : ℝ) ^ 2 = 1 / 2 := by
      rw [hq]; dsimp only [r]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hq2 : (2 : ℚ) * q ^ 2 = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (q : ℝ) ^ 2 = 1)
    have hmul : 2 * q.num ^ 2 = (q.den : ℤ) ^ 2 := by
      have hqd : (q : ℚ) = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      rw [hqd, div_pow, mul_div_assoc', div_eq_one_iff_eq (pow_ne_zero 2 (Nat.cast_ne_zero.mpr
        q.den_nz))] at hq2
      exact_mod_cast hq2
    have hden_even : Even q.den := by
      have h1 : Even ((q.den : ℤ) ^ 2) := ⟨q.num ^ 2, by linarith⟩
      have h2 : Even (q.den ^ 2) := by rw [← Int.even_natCast]; exact_mod_cast h1
      exact (Nat.even_pow.mp h2).1
    rcases hden_even with ⟨k, hk⟩
    have hnum_even : Even q.num := by
      have h1 : Even (q.num ^ 2) := ⟨(k : ℤ) ^ 2, by rw [hk] at hmul; push_cast at hmul; linarith⟩
      exact (Int.even_pow.mp h1).1
    rcases hnum_even with ⟨m, hm⟩
    have hgcd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
      Nat.dvd_gcd ⟨m.natAbs, by omega⟩ ⟨k, by omega⟩
    rw [q.reduced] at hgcd
    omega
  let U : Set J := {C : J | ∀ q ∈ (C : ClosedBoundeds ℚ), (q : ℝ) < r}
  have hU_open : IsOpen U := Metric.isOpen_iff.mpr fun C hCU ↦ by
    obtain ⟨C₀, hC₀⟩ := C.2
    obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := C₀.val.exists_max_image id C₀.nonempty
    have hq₀C : q₀ ∈ (C : ClosedBoundeds ℚ) := by
      rw [← hC₀, ← SetLike.mem_coe, FiniteSubset.coe_toClosedBoundeds]; exact hq₀_mem
    have hδ : 0 < r - (q₀ : ℝ) := sub_pos.mpr (hCU q₀ hq₀C)
    refine ⟨r - (q₀ : ℝ), hδ, fun D hDC p hpD ↦ ?_⟩
    have hdist : dist (D : ClosedBoundeds ℚ) (C : ClosedBoundeds ℚ) < r - (q₀ : ℝ) := by
      simpa only [Subtype.dist_eq] using Metric.mem_ball.mp hDC
    obtain ⟨q, hqC, hpq⟩ := ClosedBoundeds.exists_dist_lt_of_dist_lt hpD hdist
    have hq_val : q ∈ C₀.val := by
      rw [← hC₀, ← SetLike.mem_coe, FiniteSubset.coe_toClosedBoundeds] at hqC; exact hqC
    have hq_le : (q : ℝ) ≤ (q₀ : ℝ) := Rat.cast_le.mpr (hq₀_max q hq_val)
    rw [Rat.dist_eq, abs_lt] at hpq
    linarith
  have hUc_open : IsOpen Uᶜ := Metric.isOpen_iff.mpr fun C hCUc ↦ by
    simp only [U, mem_compl_iff, mem_ofPred_eq, not_forall, not_lt] at hCUc
    obtain ⟨q₁, hq₁C, hq₁_ge⟩ := hCUc
    have hq₁_gt : r < (q₁ : ℝ) := lt_of_le_of_ne hq₁_ge (hr_ne_rat q₁).symm
    refine ⟨(q₁ : ℝ) - r, sub_pos.mpr hq₁_gt, fun D hDC hDU ↦ ?_⟩
    have hdist : dist (C : ClosedBoundeds ℚ) (D : ClosedBoundeds ℚ) < (q₁ : ℝ) - r := by
      simpa only [Subtype.dist_eq] using Metric.mem_ball'.mp hDC
    obtain ⟨p, hpD, hqp⟩ := ClosedBoundeds.exists_dist_lt_of_dist_lt hq₁C hdist
    have hp_lt : (p : ℝ) < r := hDU p hpD
    rw [Rat.dist_eq, abs_lt] at hqp
    linarith
  have h0U : γ 0 ∈ U := fun q hq ↦ by
    have hq0 : q = 0 := by
      rw [hγ0, ← SetLike.mem_coe] at hq
      simpa [A, A₀] using hq
    simpa [hq0] using hr_pos
  have h1Uc : γ 1 ∈ Uᶜ := fun hU ↦ by
    have h1B : (1 : ℚ) ∈ ((γ 1 : J) : ClosedBoundeds ℚ) := by
      rw [hγ1, ← SetLike.mem_coe]
      simp [B, B₀]
    have h1lt : ((1 : ℚ) : ℝ) < r := hU 1 h1B
    rw [Rat.cast_one] at h1lt
    linarith
  have hpre : IsPreconnected (γ '' (univ : Set I)) :=
    isPreconnected_univ.image γ γ.continuous.continuousOn
  obtain ⟨x, -, hxU, hxUc⟩ := hpre U Uᶜ hU_open hUc_open (fun x _ ↦ em _)
    ⟨γ 0, mem_image_of_mem γ (mem_univ 0), h0U⟩
    ⟨γ 1, mem_image_of_mem γ (mem_univ 1), h1Uc⟩
  exact hxUc hxU

end Counterexamples

end Papers.arxiv_2308_07725
