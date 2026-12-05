module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Xu, Shangyou Zhang, "A family of
   stabilizer-free virtual elements on triangular meshes", arXiv:2309.09660,
   https://arxiv.org/abs/2309.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09660.GlobalHctMesh
public import TauCeti.Analysis.PDE.DirichletProblem

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Global VEM Space, HCT Gradient Projection, and Well-Posedness (Section 2)

This module formalizes the global stabilizer-free virtual element spaces and well-posedness
results of Xu–Zhang (`arXiv:2309.09660`, Sections 1–2):

1. **Global virtual element space $\tilde{V}_h$ (`\label{t-V-h}`)**: `globalVemSpace hmesh k` as
   the submodule of $H^1_0(\Omega)$ consisting of functions whose restriction to every
   $K \in \mathcal{T}_h$ lies in $\tilde{V}_k(K)$ (`\tilde{v}|_{\partial K} \in
   \mathbb{B}_k(\partial K)` and `-\Delta \tilde{v}|_K \in P_{k-2}(K)`).
2. **Global HCT gradient interpolation $\Pi_h^\nabla$ (`\label{l-e}`) and discrete space $V_h$
   (`\label{V-h}`)**: `globalHctGradInterp hmesh k` mapping `globalVemSpace hmesh k` into
   `globalHctZeroSpace hmesh k` by gluing the local projections `localHctGradInterp` across shared
   edges via `globalHctZeroOfLocalFamily`, and
   `vemInterpSpace hmesh k := LinearMap.range (globalHctGradInterp hmesh k)`.
3. **Lemma 2.1 (`\label{p-p}` and global injectivity of $\Pi_h^\nabla$ on $\tilde{V}_h$)**:
   `globalHctGradInterp` preserves $P_k$ polynomials elementwise and globally
   (`globalHctZeroRestrict_globalHctGradInterp_of_polyFun`, `globalHctGradInterp_lagrangeZero`),
   satisfies local interior gradient orthogonality (`globalHctGradInterp_grad_eq`), and is
   injective on $\tilde{V}_h$ (`globalHctGradInterp_injective`, `finrank_vemInterpSpace_eq`).
4. **Lemma 2.2 (Unique solvability of the stabilizer-free VEM equation `\eqref{f-e}`)**:
   `existsUnique_sfVemSolution`, `existsUnique_sfVemTildeSolution`, and `sfVemSolution`.

## Main declarations

* `globalVemSpace`, `vemRestrictLocal`, `lagrangeZeroToVem`.
* `globalHctGradInterp`, `globalHctZeroRestrict_globalHctGradInterp`, `vemInterpSpace`,
  `instFiniteDimensionalVemInterpSpace`, `finrank_vemInterpSpace_eq`.
* `globalHctZeroRestrict_globalHctGradInterp_of_polyFun`, `globalHctGradInterp_grad_eq`,
  `globalHctGradInterp_lagrangeZero`, `globalHctGradInterp_injective`, `globalHctGradInterpEquiv`.
* `poincare_const_w1p0`, `existsUnique_sfVemSolution`, `existsUnique_sfVemTildeSolution`,
  `sfVemSolution`, `sfVemTildeSolution`, `sfVemSolution_spec`.

## Source correspondence

`main.tex` (`arXiv:2309.09660`): `\label{t-V-h}`, `\label{V-h}`,
`\label{l-e}`, `\label{f-e}`, `\label{p-p}`, Lemma 2.1, and Lemma 2.2.
-/

public section

namespace Papers.arxiv_2309_09660

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace FiniteElement
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Polynomial
open scoped RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)
local notation "Tri2" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2

/-! ### 1. Global Virtual Element Space $\tilde{V}_h$ (`\label{t-V-h}`) -/

section GlobalVemSpace

/-- Global virtual element space $\tilde{V}_h = \{ v \in H^1_0(\Omega) : v|_K \in \tilde{V}_k(K)
\ \forall K \in \mathcal{T}_h \}$ (`\label{t-V-h}`). -/
noncomputable def globalVemSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) where
  carrier := {u | ∀ K : Tri2, ∀ hK : K ∈ mesh,
    TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK) (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) ∈
        localVemSpace K k}
  zero_mem' K _ := by
    change TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩) _ 0 ∈ _
    rw [map_zero]
    exact (localVemSpace K k).zero_mem
  add_mem' {u₁ u₂} hu₁ hu₂ K hK := by
    change TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩) _
      ((u₁ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) +
        (u₂ : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) ∈ _
    rw [map_add]
    exact (localVemSpace K k).add_mem (hu₁ K hK) (hu₂ K hK)
  smul_mem' c {u} hu K hK := by
    change TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩) _
      (c • (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) ∈ _
    rw [map_smul]
    exact (localVemSpace K k).smul_mem c (hu K hK)

@[simp, grind =]
theorem mem_globalVemSpace_iff {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {u : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2} :
    u ∈ globalVemSpace hmesh k ↔
      ∀ K : Tri2, ∀ hK : K ∈ mesh,
        TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK) (u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) ∈
            localVemSpace K k :=
  Iff.rfl

/-- Elementwise restriction `globalVemSpace hmesh k →ₗ[ℝ] localVemSpace K k`. -/
noncomputable def vemRestrictLocal {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh) :
    globalVemSpace hmesh k →ₗ[ℝ] localVemSpace K k where
  toFun u :=
    ⟨TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK) (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2),
      u.2 K hK⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem coe_vemRestrictLocal {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (u : globalVemSpace hmesh k) :
    ((vemRestrictLocal hmesh k K hK u : localVemSpace K k) : TauCeti.W1p volume (hctOpen K) 2) =
      TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK) (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) := by
  rfl

/-- Canonical inclusion of standard $P_k$ Lagrange finite elements into `globalVemSpace hmesh k`. -/
noncomputable def lagrangeZeroToVem {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    lagrangeZeroSpace hmesh k →ₗ[ℝ] globalVemSpace hmesh k :=
  ((globalHctZeroToW1p0 hmesh k).comp (lagrangeZeroToGlobalHctZero hmesh k)).codRestrict
    (globalVemSpace hmesh k) fun p K hK ↦ by
      rw [LinearMap.comp_apply, coe_globalHctZeroToW1p0,
        ← hctLocalToW1p_globalHctZeroRestrict hmesh k K hK,
        globalHctZeroRestrict_lagrangeZero hmesh k K hK p]
      exact polyToHctLocal_mem_localVemSpace K k _

theorem coe_lagrangeZeroToVem {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) :
    (lagrangeZeroToVem hmesh k p : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) =
      globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k p) := by
  rfl

attribute [local irreducible] vemRestrictLocal lagrangeZeroToVem

end GlobalVemSpace

/-! ### 2. Boundary Vanishing and Shared-Facet Trace Compatibility on $H^1_0(\Omega)$ -/

section SharedFacetTraces

private theorem hctFacetTrace_restrictL_eq_zero_of_subset_frontier {Ω : Set Vec2}
    {mesh : Finset Tri2} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {K : Tri2} (hK : K ∈ mesh) (i : Fin 3) (hsub : simplexFace K i ⊆ frontier Ω)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu : u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2) :
    hctFacetTrace K i
      (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK) u) = 0 := by
  let L : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (simplexFace K i)) :=
    (hctFacetTrace K i).comp
      (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK))
  have hclosed : IsClosed {v : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2 | L v = 0} :=
    isClosed_singleton.preimage L.continuous
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hu
  change L (TauCeti.W1p.ofTestFunctionₗ volume ⟨Ω, hmesh.isOpen⟩ 2 φ) = 0
  apply Lp.ext
  have hae := hctFacetTrace_ae_eq_of_continuousOn K i φ.continuous.continuousOn
    (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (hmesh.interior_subset hK) φ)
  refine hae.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm)
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_simplexFace K i)]
  refine Eventually.of_forall fun x hx ↦ ?_
  have hx_not : x ∉ (⟨Ω, hmesh.isOpen⟩ : Opens Vec2) := (hmesh.isOpen.frontier_eq ▸ hsub hx).2
  exact (notMem_tsupport_iff_eventuallyEq.mp fun hts ↦ hx_not (φ.tsupport_subset hts)).self_of_nhds

private theorem exists_ball_shared_openFace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) {K₁ K₂ : Tri2} (hK₁ : K₁ ∈ mesh) (hK₂ : K₂ ∈ mesh)
    {i₁ i₂ : Fin 3} (hface : simplexFace K₁ i₁ = simplexFace K₂ i₂)
    (hnorm : simplexOutwardNormal K₂ i₂ = -simplexOutwardNormal K₁ i₁)
    {x₀ : Vec2} (hx₀ : x₀ ∈ openSimplexFace K₁ i₁) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ K₁.closedInterior ∪ K₂.closedInterior ∧
      Metric.ball x₀ δ ⊆ Ω ∧
      (∀ j : Fin 3, j ≠ i₁ → Disjoint (Metric.ball x₀ δ) (simplexFace K₁ j)) ∧
      (∀ j : Fin 3, j ≠ i₂ → Disjoint (Metric.ball x₀ δ) (simplexFace K₂ j)) := by
  have hx₀₂ : x₀ ∈ openSimplexFace K₂ i₂ := mem_openSimplexFace_of_simplexFace_eq hface hx₀
  obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace K₁ i₁ hx₀
  obtain ⟨δ₂, hδ₂, _, hb₂, _⟩ := exists_ball_interior_of_mem_openSimplexFace K₂ i₂ hx₀₂
  have hmiss₁ : ∀ j : Fin 3, j ≠ i₁ → ∃ r > 0, Disjoint (Metric.ball x₀ r) (simplexFace K₁ j) := by
    intro j hji
    have hx_not : x₀ ∉ simplexFace K₁ j := fun hxj ↦
      ne_of_gt ((mem_openSimplexFace_iff.mp hx₀).2 j hji) hxj.2
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isClosed_simplexFace K₁ j).isOpen_compl x₀ hx_not
    exact ⟨r, hr, Set.disjoint_left.mpr fun _ hw hwf ↦ hsub hw hwf⟩
  have hmiss₂ : ∀ j : Fin 3, j ≠ i₂ → ∃ r > 0, Disjoint (Metric.ball x₀ r) (simplexFace K₂ j) := by
    intro j hji
    have hx_not : x₀ ∉ simplexFace K₂ j := fun hxj ↦
      ne_of_gt ((mem_openSimplexFace_iff.mp hx₀₂).2 j hji) hxj.2
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isClosed_simplexFace K₂ j).isOpen_compl x₀ hx_not
    exact ⟨r, hr, Set.disjoint_left.mpr fun _ hw hwf ↦ hsub hw hwf⟩
  let r₁₀ := (hmiss₁ (i₁.succAbove 0) (Fin.succAbove_ne i₁ 0)).choose
  let r₁₁ := (hmiss₁ (i₁.succAbove 1) (Fin.succAbove_ne i₁ 1)).choose
  let r₂₀ := (hmiss₂ (i₂.succAbove 0) (Fin.succAbove_ne i₂ 0)).choose
  let r₂₁ := (hmiss₂ (i₂.succAbove 1) (Fin.succAbove_ne i₂ 1)).choose
  let δ := min (min δ₁ δ₂) (min (min r₁₀ r₁₁) (min r₂₀ r₂₁))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδ₁ hδ₂)
      (lt_min (lt_min (hmiss₁ _ (Fin.succAbove_ne i₁ 0)).choose_spec.1
          (hmiss₁ _ (Fin.succAbove_ne i₁ 1)).choose_spec.1)
        (lt_min (hmiss₂ _ (Fin.succAbove_ne i₂ 0)).choose_spec.1
          (hmiss₂ _ (Fin.succAbove_ne i₂ 1)).choose_spec.1))
  have hthr₁ : ⟪x₀, simplexOutwardNormal K₁ i₁⟫ = simplexFacetThreshold K₁ i₁ :=
    (openSimplexFace_eq_openPolyhedronFacet K₁ i₁ ▸ hx₀).2.1
  have hthr₂ : ⟪x₀, simplexOutwardNormal K₂ i₂⟫ = simplexFacetThreshold K₂ i₂ :=
    (openSimplexFace_eq_openPolyhedronFacet K₂ i₂ ▸ hx₀₂).2.1
  have hthr_neg : simplexFacetThreshold K₂ i₂ = -simplexFacetThreshold K₁ i₁ := by
    rw [← hthr₂, hnorm, inner_neg_right, hthr₁]
  have hball_union : Metric.ball x₀ δ ⊆ K₁.closedInterior ∪ K₂.closedInterior := fun w hw ↦ by
    have hw₁₂ : w ∈ Metric.ball x₀ (min δ₁ δ₂) := Metric.ball_subset_ball (min_le_left _ _) hw
    by_cases hside : ⟪w, simplexOutwardNormal K₁ i₁⟫ ≤ simplexFacetThreshold K₁ i₁
    · exact Or.inl (hb₁ w (Metric.ball_subset_ball (min_le_left _ _) hw₁₂) hside)
    · have hw₂ : ⟪w, simplexOutwardNormal K₂ i₂⟫ ≤ simplexFacetThreshold K₂ i₂ := by
        rw [hnorm, inner_neg_right, hthr_neg]; linarith
      exact Or.inr (hb₂ w (Metric.ball_subset_ball (min_le_right _ _) hw₁₂) hw₂)
  have hball_Ω : Metric.ball x₀ δ ⊆ Ω := by
    rw [← hmesh.interior_closure]
    refine interior_maximal (hball_union.trans (Set.union_subset
      (hmesh.closedInterior_subset_closure hK₁) (hmesh.closedInterior_subset_closure hK₂)))
      isOpen_ball
  refine ⟨δ, hδ_pos, hball_union, hball_Ω, fun j hji ↦ ?_, fun j hji ↦ ?_⟩
  · have hj_or : j = i₁.succAbove 0 ∨ j = i₁.succAbove 1 := by
      revert hji; fin_cases i₁ <;> fin_cases j <;> decide
    rcases hj_or with rfl | rfl
    · exact (hmiss₁ _ (Fin.succAbove_ne i₁ 0)).choose_spec.2.mono_left
        (Metric.ball_subset_ball ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_left _ _))))
    · exact (hmiss₁ _ (Fin.succAbove_ne i₁ 1)).choose_spec.2.mono_left
        (Metric.ball_subset_ball ((min_le_right _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _))))
  · have hj_or : j = i₂.succAbove 0 ∨ j = i₂.succAbove 1 := by
      revert hji; fin_cases i₂ <;> fin_cases j <;> decide
    rcases hj_or with rfl | rfl
    · exact (hmiss₂ _ (Fin.succAbove_ne i₂ 0)).choose_spec.2.mono_left
        (Metric.ball_subset_ball ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
    · exact (hmiss₂ _ (Fin.succAbove_ne i₂ 1)).choose_spec.2.mono_left
        (Metric.ball_subset_ball ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))

private theorem setIntegral_bump_fderiv_mul_w1p_eq_zero {Ω : Opens Vec2}
    (u : TauCeti.W1p volume Ω 2) {x₀ : Vec2} {δ : ℝ} (hball : Metric.ball x₀ δ ⊆ Ω)
    (b : ContDiffBump x₀) (hb_out : b.rOut < δ) (ν : Vec2) :
    ∫ x in Metric.ball x₀ δ,
      (fderiv ℝ b x ν * TauCeti.W1p.value u x + b x * ⟪ν, TauCeti.W1p.gradient u x⟫) = 0 := by
  let B : Opens Vec2 := ⟨Metric.ball x₀ δ, isOpen_ball⟩
  let uB : TauCeti.W1p volume B 2 := TauCeti.W1p.restrictL (U := B) (Omega := Ω) hball u
  have hb_cd : ContDiff ℝ 1 b := b.contDiff
  have hK : IsCompact (Metric.closedBall x₀ δ) := isCompact_closedBall x₀ δ
  have hfin_B : IsFiniteMeasure (volume.restrict (Metric.ball x₀ δ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  obtain ⟨M_d, hMd⟩ := hK.exists_bound_of_continuousOn
    (((hb_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
  obtain ⟨M_c, hMc⟩ := hK.exists_bound_of_continuousOn hb_cd.continuous.continuousOn
  have hD : MemLp (fun x ↦ fderiv ℝ b x ν) 2 (volume.restrict (Metric.ball x₀ δ)) :=
    MemLp.of_bound
      (((hb_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
      M_d ((ae_restrict_iff' isOpen_ball.measurableSet).2
        (Eventually.of_forall fun x hx ↦ hMd x (Metric.ball_subset_closedBall hx)))
  have hG : MemLp (fun x ↦ b x • ν) 2 (volume.restrict (Metric.ball x₀ δ)) :=
    MemLp.of_bound (hb_cd.continuous.smul continuous_const).aestronglyMeasurable (M_c * ‖ν‖)
      ((ae_restrict_iff' isOpen_ball.measurableSet).2
        (Eventually.of_forall fun x hx ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hMc x (Metric.ball_subset_closedBall hx))
            (norm_nonneg ν)))
  let D_pair := (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ 2 2 (hD.toLp _)
  let G_pair := (innerSL ℝ).lpPairing _ 2 2 (hG.toLp _)
  let Φ : TauCeti.W1p volume B 2 →L[ℝ] ℝ :=
    D_pair.comp (TauCeti.W1p.valueL (mu := volume) (Omega := B) (p := 2)) +
      G_pair.comp (TauCeti.W1p.gradientL (mu := volume) (Omega := B) (p := 2))
  have hΦ_eq : ∀ w : TauCeti.W1p volume B 2,
      Φ w = ∫ x in Metric.ball x₀ δ,
        (fderiv ℝ b x ν * TauCeti.W1p.value w x + b x * ⟪ν, TauCeti.W1p.gradient w x⟫) := by
    intro w
    dsimp only [Φ]
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
      ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral,
      ← integral_add
        (memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
          (Lp.memLp (hD.toLp _)) (Lp.memLp (TauCeti.W1p.value w)))
        (memLp_one_iff_integrable.1 <| (innerSL ℝ).memLp_of_bilin 1
          (Lp.memLp (hG.toLp _)) (Lp.memLp (TauCeti.W1p.gradient w)))]
    refine integral_congr_ae ?_
    filter_upwards [hD.coeFn_toLp, hG.coeFn_toLp] with x hx1 hx2
    rw [ContinuousLinearMap.mul_apply', hx1, hx2, innerSL_apply_apply, real_inner_smul_left]
  have hΦ_uB : Φ uB = ∫ x in Metric.ball x₀ δ,
      (fderiv ℝ b x ν * TauCeti.W1p.value u x + b x * ⟪ν, TauCeti.W1p.gradient u x⟫) := by
    rw [hΦ_eq uB]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (U := B) (Omega := Ω) hball u,
      TauCeti.W1p.gradient_restrictL_ae (U := B) (Omega := Ω) hball u] with x hv hg
    rw [hv, hg]
  let Φ₁ : TauCeti.Wkp volume B 2 1 →L[ℝ] ℝ :=
    Φ.comp (TauCeti.Wkp.firstOrderL (mu := volume) (Omega := B) (p := 2) 0)
  have hΦ₁_apply : ∀ v : TauCeti.Wkp volume B 2 1,
      Φ₁ v = Φ (TauCeti.Wkp.firstOrder 0 v) := fun v ↦ by
    dsimp only [Φ₁]
    rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.firstOrderL_apply]
  let uB₁ : TauCeti.Wkp volume B 2 1 := uB
  have hΦ₁_uB : Φ₁ uB₁ = Φ uB :=
    (hΦ₁_apply uB₁).trans (congrArg Φ (TauCeti.Wkp.firstOrder_zero uB₁))
  rw [← hΦ_uB, ← hΦ₁_uB]
  have hd := denseRange_restrictL_ofTestFunctionₗ_top_of_convex (U := B)
    (convex_ball x₀ δ) Metric.isBounded_ball 1
  refine DenseRange.induction_on hd uB₁ (isClosed_singleton.preimage Φ₁.continuous) fun φ ↦ ?_
  change Φ₁ (TauCeti.Wkp.restrictL (le_top : B ≤ ⊤) 1
    (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)) = 0
  let φW : TauCeti.W1p volume ⊤ 2 := TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ
  have hφ_eq :
      TauCeti.Wkp.firstOrder 0
        (TauCeti.Wkp.restrictL (le_top : B ≤ ⊤) 1
          (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ)) =
        TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top φW := by
    have h0 := TauCeti.Wkp.firstOrder_zero
      (TauCeti.Wkp.restrictL (le_top : B ≤ ⊤) 1
        (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 1 φ))
    have h1 : (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 1 φ :
        TauCeti.W1p volume ⊤ 2) = φW :=
      LinearMap.ext_iff.mp TauCeti.Wkp.ofTestFunctionₗ_one φ
    have h2 := ContinuousLinearMap.ext_iff.mp
      (TauCeti.Wkp.restrictL_one (le_top : B ≤ ⊤) (mu := volume) (p := 2))
      (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := 2) 1 φ)
    exact h0.trans (h2.trans (congrArg (TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top) h1))
  rw [hΦ₁_apply, hφ_eq, hΦ_eq]
  have htest :
      ∫ x in Metric.ball x₀ δ,
        (fderiv ℝ b x ν *
            TauCeti.W1p.value (TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top φW) x +
          b x * ⟪ν,
            TauCeti.W1p.gradient (TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top φW) x⟫) =
      ∫ x : Vec2, fderiv ℝ (fun y ↦ b y * φ y) x ν := by
    have hball_eq :
        ∫ x in Metric.ball x₀ δ,
          (fderiv ℝ b x ν *
              TauCeti.W1p.value (TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top φW) x +
            b x * ⟪ν,
              TauCeti.W1p.gradient (TauCeti.W1p.restrictL (U := B) (Omega := ⊤) le_top φW) x⟫) =
        ∫ x in Metric.ball x₀ δ, fderiv ℝ (fun y ↦ b y * φ y) x ν := by
      refine integral_congr_ae ?_
      have hg_top : (TauCeti.W1p.gradient φW : Vec2 → Vec2) =ᵐ[volume.restrict (B : Set Vec2)]
          gradient (φ : Vec2 → ℝ) :=
        EventuallyEq.filter_mono
          (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ)
          (ae_mono Measure.restrict_le_self)
      filter_upwards [TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
          (le_top : B ≤ ⊤) φ,
        (TauCeti.W1p.gradient_restrictL_ae (le_top : B ≤ ⊤) φW).trans hg_top] with x hv hg
      dsimp only [φW] at hg ⊢
      rw [hv, hg, fderiv_fun_mul (hb_cd.differentiable one_ne_zero x)
        (φ.contDiff.differentiable (by simp) x), add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm (φ x), gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply]
      ring
    rw [hball_eq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hx_not : x ∉ tsupport b := fun hts ↦ hx (by
      rw [b.tsupport_eq] at hts; exact Metric.closedBall_subset_ball hb_out hts)
    have hev : (fun y : Vec2 ↦ b y * φ y) =ᶠ[𝓝 x] 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx_not).mono fun y hy ↦ by simp [hy]
    rw [hev.fderiv_eq]; simp
  rw [htest]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (hb_cd.mul (φ.contDiff.of_le (by simp))) b.hasCompactSupport.mul_right ν

private theorem setIntegral_openPolyhedron_bump_single_facet
    (K : Tri2) (uK : TauCeti.W1p volume (hctOpen K) 2) (i : Fin 3)
    {x₀ : Vec2} {δ : ℝ} (hmiss : ∀ j : Fin 3, j ≠ i → Disjoint (Metric.ball x₀ δ) (simplexFace K j))
    (b : ContDiffBump x₀) (hb_out : b.rOut < δ) (ν : Vec2) :
    ∫ x in interior K.closedInterior,
      (fderiv ℝ b x ν * TauCeti.W1p.value uK x + b x * ⟪ν, TauCeti.W1p.gradient uK x⟫) =
      ⟪ν, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i, b x * hctFacetTrace K i uK x ∂μHE[1] := by
  have hgb := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    (p := 2) ENNReal.ofNat_ne_top (norm_simplexOutwardNormal K)
    (pairwise_ne_simplexOutwardNormal K) (hctPolyOpen_isBounded K)
    (hctToPolyW1p K uK) (b.contDiff : ContDiff ℝ 1 b) ν
  have hlhs :
      ∫ x in TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K),
        (fderiv ℝ b x ν * TauCeti.W1p.value (hctToPolyW1p K uK) x +
          b x * ⟪ν, TauCeti.W1p.gradient (hctToPolyW1p K uK) x⟫) =
      ∫ x in interior K.closedInterior,
        (fderiv ℝ b x ν * TauCeti.W1p.value uK x + b x * ⟪ν, TauCeti.W1p.gradient uK x⟫) := by
    have hset : TauCeti.openPolyhedron (simplexOutwardNormal K) (simplexFacetThreshold K) =
        (hctPolyOpen K : Set Vec2) := rfl
    rw [hset]
    conv_rhs => rw [← coe_hctPolyOpen K]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae (hctPolyOpen_le_hctOpen K) uK,
      TauCeti.W1p.gradient_restrictL_ae (hctPolyOpen_le_hctOpen K) uK] with x hv hg
    rw [hctToPolyW1p_def, hv, hg]
  have hrhs :
      (∑ j : Fin 3, ⟪ν, simplexOutwardNormal K j⟫ *
        ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) j,
          b x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (hctPolyOpen_isBounded K) j (hctToPolyW1p K uK) x
            ∂μHE[Module.finrank ℝ Vec2 - 1]) =
      ⟪ν, simplexOutwardNormal K i⟫ *
        ∫ x in simplexFace K i, b x * hctFacetTrace K i uK x ∂μHE[1] := by
    rw [Finset.sum_eq_single i]
    · have hmeas : (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
          (TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) i) =
          (μHE[1] : Measure Vec2).restrict (simplexFace K i) := by
        rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, simplexFace_eq_polyhedronFacet]
      refine congrArg (⟪ν, simplexOutwardNormal K i⟫ * ·) ?_
      let trFun : Vec2 → ℝ := ⇑(TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (hctPolyOpen_isBounded K) i (hctToPolyW1p K uK))
      change ∫ x, b x * trFun x ∂((μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict _) = _
      rw [hmeas]
      refine integral_congr_ae ?_
      filter_upwards [hctFacetTrace_ae_eq_polyhedronFacetTrace K i uK] with x hx
      dsimp only [trFun]
      rw [hx]
    · intro j _ hji
      have hzero_int :
          ∫ x in TauCeti.polyhedronFacet (simplexOutwardNormal K) (simplexFacetThreshold K) j,
            b x * TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (hctPolyOpen_isBounded K) j (hctToPolyW1p K uK) x
              ∂μHE[Module.finrank ℝ Vec2 - 1] = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        rw [← simplexFace_eq_polyhedronFacet] at hx
        have hxb : x ∉ Metric.ball x₀ δ := Set.disjoint_right.mp (hmiss j hji) hx
        have hx_not : x ∉ tsupport b := fun hts ↦ hxb (by
          rw [b.tsupport_eq] at hts; exact Metric.closedBall_subset_ball hb_out hts)
        have hb0 : (b : Vec2 → ℝ) x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx_not).self_of_nhds
        rw [hb0, zero_mul]
      rw [hzero_int, mul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact hlhs.symm.trans (hgb.trans hrhs)

private theorem setIntegral_facet_bump_eq_zero_of_shared {Ω : Set Vec2} {mesh : Finset Tri2}
    {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    {K₁ K₂ : Tri2} (hK₁ : K₁ ∈ mesh) (hK₂ : K₂ ∈ mesh) (hne : K₁ ≠ K₂)
    {i₁ i₂ : Fin 3} (hface : simplexFace K₁ i₁ = simplexFace K₂ i₂)
    (hnorm : simplexOutwardNormal K₂ i₂ = -simplexOutwardNormal K₁ i₁)
    {x₀ : Vec2}
    {δ : ℝ} (hunion : Metric.ball x₀ δ ⊆ K₁.closedInterior ∪ K₂.closedInterior)
    (hballΩ : Metric.ball x₀ δ ⊆ Ω)
    (hmiss₁ : ∀ j : Fin 3, j ≠ i₁ → Disjoint (Metric.ball x₀ δ) (simplexFace K₁ j))
    (hmiss₂ : ∀ j : Fin 3, j ≠ i₂ → Disjoint (Metric.ball x₀ δ) (simplexFace K₂ j))
    (b : ContDiffBump x₀) (hb_out : b.rOut < δ) :
    ∫ x in simplexFace K₁ i₁,
      b x * (hctFacetTrace K₁ i₁
        (TauCeti.W1p.restrictL (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₁) u) x -
      hctFacetTrace K₂ i₂
        (TauCeti.W1p.restrictL (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₂) u) x) ∂μHE[1] = 0 := by
  let ν := simplexOutwardNormal K₁ i₁
  let u₁ := TauCeti.W1p.restrictL (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hK₁) u
  let u₂ := TauCeti.W1p.restrictL (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
    (hmesh.interior_subset hK₂) u
  have hb_cd : ContDiff ℝ 1 b := b.contDiff
  let g : Vec2 → ℝ := fun x ↦
    fderiv ℝ b x ν * TauCeti.W1p.value u x + b x * ⟪ν, TauCeti.W1p.gradient u x⟫
  have hg_zero : ∀ x ∉ Metric.ball x₀ δ, g x = 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport b := fun hts ↦ hx (by
      rw [b.tsupport_eq] at hts; exact Metric.closedBall_subset_ball hb_out hts)
    have hev := notMem_tsupport_iff_eventuallyEq.mp hx_not
    have hb0 : (b : Vec2 → ℝ) x = 0 := hev.self_of_nhds
    have hfb0 : fderiv ℝ (b : Vec2 → ℝ) x = 0 := by
      rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
    simp [g, hb0, hfb0]
  have hint_g : IntegrableOn g Ω volume := by
    have : IsFiniteMeasure (volume.restrict Ω) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hmesh.isBounded.measure_lt_top⟩
    have hK : IsCompact (Metric.closedBall x₀ δ) := isCompact_closedBall x₀ δ
    obtain ⟨M_d, hMd⟩ := hK.exists_bound_of_continuousOn
      (((hb_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn)
    obtain ⟨M_c, hMc⟩ := hK.exists_bound_of_continuousOn hb_cd.continuous.continuousOn
    have hD : MemLp (fun x ↦ fderiv ℝ b x ν) 2 (volume.restrict Ω) :=
      MemLp.of_bound
        (((hb_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
        M_d (Eventually.of_forall fun x ↦ by
          by_cases hxb : x ∈ Metric.closedBall x₀ δ
          · exact hMd x hxb
          · have hx_not : x ∉ tsupport b := fun hts ↦ hxb (by
              rw [b.tsupport_eq] at hts; exact Metric.closedBall_subset_closedBall hb_out.le hts)
            have hfb0 : fderiv ℝ (b : Vec2 → ℝ) x = 0 := by
              rw [(notMem_tsupport_iff_eventuallyEq.mp hx_not).fderiv_eq]
              exact fderiv_const_apply (0 : ℝ)
            rw [hfb0, zero_apply, norm_zero]
            exact le_trans (norm_nonneg _) (hMd x₀ (Metric.mem_closedBall_self
              (le_of_lt (lt_trans b.rOut_pos hb_out)))))
    have hG : MemLp (fun x ↦ b x • ν) 2 (volume.restrict Ω) :=
      MemLp.of_bound (hb_cd.continuous.smul continuous_const).aestronglyMeasurable (M_c * ‖ν‖)
        (Eventually.of_forall fun x ↦ by
          rw [norm_smul]
          by_cases hxb : x ∈ Metric.closedBall x₀ δ
          · exact mul_le_mul_of_nonneg_right (hMc x hxb) (norm_nonneg ν)
          · have hx_not : x ∉ tsupport b := fun hts ↦ hxb (by
              rw [b.tsupport_eq] at hts; exact Metric.closedBall_subset_closedBall hb_out.le hts)
            have hb0 : b x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx_not).self_of_nhds
            rw [hb0, norm_zero, zero_mul]
            exact mul_nonneg (le_trans (norm_nonneg _)
              (hMc x₀ (Metric.mem_closedBall_self (le_of_lt (lt_trans b.rOut_pos hb_out)))))
              (norm_nonneg ν))
    have hint1 : IntegrableOn (fun x ↦ fderiv ℝ b x ν * TauCeti.W1p.value u x) Ω volume :=
      memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
        hD (Lp.memLp (TauCeti.W1p.value u))
    have hint2 : IntegrableOn (fun x ↦ b x * ⟪ν, TauCeti.W1p.gradient u x⟫) Ω volume := by
      have hm : Integrable (fun x ↦ innerSL ℝ (b x • ν) (TauCeti.W1p.gradient u x))
          (volume.restrict Ω) :=
        memLp_one_iff_integrable.1 <| (innerSL ℝ).memLp_of_bilin 1
          hG (Lp.memLp (TauCeti.W1p.gradient u))
      exact hm.congr (Eventually.of_forall fun x ↦ by
        simp only [innerSL_apply_apply, real_inner_smul_left])
    exact hint1.add hint2
  have hbulk1 :
      ∫ x in interior K₁.closedInterior, g x =
        ∫ x in simplexFace K₁ i₁, b x * hctFacetTrace K₁ i₁ u₁ x ∂μHE[1] := by
    have hcongr :
        ∫ x in interior K₁.closedInterior, g x =
          ∫ x in interior K₁.closedInterior,
            (fderiv ℝ b x ν * TauCeti.W1p.value u₁ x + b x * ⟪ν, TauCeti.W1p.gradient u₁ x⟫) := by
      change ∫ x in (hctOpen K₁ : Set Vec2), g x = _
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₁) u,
        TauCeti.W1p.gradient_restrictL_ae (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₁) u] with x hv hg
      dsimp only [g, u₁]
      rw [hv, hg]
    have hstep1 := setIntegral_openPolyhedron_bump_single_facet K₁ u₁ i₁ hmiss₁ b hb_out ν
    have hnu1 : ⟪ν, simplexOutwardNormal K₁ i₁⟫ = 1 := by
      dsimp only [ν]
      rw [real_inner_self_eq_norm_sq, norm_simplexOutwardNormal K₁ i₁, one_pow]
    rw [hcongr, hstep1, hnu1, one_mul]
  have hbulk2 :
      ∫ x in interior K₂.closedInterior, g x =
        -∫ x in simplexFace K₁ i₁, b x * hctFacetTrace K₂ i₂ u₂ x ∂μHE[1] := by
    have hcongr :
        ∫ x in interior K₂.closedInterior, g x =
          ∫ x in interior K₂.closedInterior,
            (fderiv ℝ b x ν * TauCeti.W1p.value u₂ x + b x * ⟪ν, TauCeti.W1p.gradient u₂ x⟫) := by
      change ∫ x in (hctOpen K₂ : Set Vec2), g x = _
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₂) u,
        TauCeti.W1p.gradient_restrictL_ae (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₂) u] with x hv hg
      dsimp only [g, u₂]
      rw [hv, hg]
    have hstep2 := setIntegral_openPolyhedron_bump_single_facet K₂ u₂ i₂ hmiss₂ b hb_out ν
    have hnu2 : ⟪ν, simplexOutwardNormal K₂ i₂⟫ = -1 := by
      rw [hnorm, inner_neg_right]
      dsimp only [ν]
      rw [real_inner_self_eq_norm_sq, norm_simplexOutwardNormal K₁ i₁, one_pow]
    rw [hcongr, hstep2, hnu2, neg_one_mul]
    exact congrArg (fun s ↦ -∫ x in s, b x * hctFacetTrace K₂ i₂ u₂ x ∂μHE[1]) hface.symm
  have hsum_zero :
      (∫ x in interior K₁.closedInterior, g x) + (∫ x in interior K₂.closedInterior, g x) = 0 := by
    rw [← setIntegral_union (hmesh.disjoint_interior hK₁ hK₂ hne) isOpen_interior.measurableSet
      (hint_g.mono_set (hmesh.interior_subset hK₁)) (hint_g.mono_set (hmesh.interior_subset hK₂))]
    have hae_set : (interior K₁.closedInterior ∪ interior K₂.closedInterior : Set Vec2) =ᵐ[volume]
        (K₁.closedInterior ∪ K₂.closedInterior : Set Vec2) :=
      (ae_eq_volume_interior_closedInterior K₁).union (ae_eq_volume_interior_closedInterior K₂)
    have hint_k12 : IntegrableOn g (K₁.closedInterior ∪ K₂.closedInterior) volume := by
      unfold IntegrableOn
      rw [← Measure.restrict_congr_set hae_set]
      exact (hint_g.mono_set (hmesh.interior_subset hK₁)).union
        (hint_g.mono_set (hmesh.interior_subset hK₂))
    rw [Measure.restrict_congr_set hae_set]
    have hsplit : (K₁.closedInterior ∪ K₂.closedInterior : Set Vec2) =
        Metric.ball x₀ δ ∪ ((K₁.closedInterior ∪ K₂.closedInterior) \ Metric.ball x₀ δ) :=
      (Set.union_sdiff_cancel hunion).symm
    rw [hsplit, setIntegral_union disjoint_sdiff_self_right
      (((isClosed_closedInterior K₁).union (isClosed_closedInterior K₂)).sdiff
        isOpen_ball).measurableSet
      (hint_k12.mono_set hunion) (hint_k12.mono_set sdiff_subset)]
    have h0_ball := setIntegral_bump_fderiv_mul_w1p_eq_zero u hballΩ b hb_out ν
    have h0_diff :
        ∫ x in (K₁.closedInterior ∪ K₂.closedInterior) \ Metric.ball x₀ δ, g x = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hg_zero x hx.2
    linarith
  have hfin_F : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_simplexFace_lt_top K₁ i₁⟩
  have hC_b : MemLp b 2 ((μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)) :=
    MemLp.of_bound hb_cd.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg b.nonneg]; exact b.le_one)
  have hint1 : IntegrableOn (fun x ↦ b x * hctFacetTrace K₁ i₁ u₁ x)
      (simplexFace K₁ i₁) μHE[1] :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
      hC_b (Lp.memLp (hctFacetTrace K₁ i₁ u₁))
  have hm_tr2 : MemLp (hctFacetTrace K₂ i₂ u₂ : Vec2 → ℝ) 2
      ((μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)) := by
    rw [hface]; exact Lp.memLp (hctFacetTrace K₂ i₂ u₂)
  have hint2 : IntegrableOn (fun x ↦ b x * hctFacetTrace K₂ i₂ u₂ x)
      (simplexFace K₁ i₁) μHE[1] :=
    memLp_one_iff_integrable.1 <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
      hC_b hm_tr2
  have hsub_pt : (fun x ↦ b x * (hctFacetTrace K₁ i₁ u₁ x - hctFacetTrace K₂ i₂ u₂ x)) =
      fun x ↦ b x * hctFacetTrace K₁ i₁ u₁ x - b x * hctFacetTrace K₂ i₂ u₂ x := by
    ext x; ring
  rw [hsub_pt, integral_sub hint1 hint2]
  have hd_eq : (∫ x in simplexFace K₁ i₁, b x * hctFacetTrace K₁ i₁ u₁ x ∂μHE[1]) -
      (∫ x in simplexFace K₁ i₁, b x * hctFacetTrace K₂ i₂ u₂ x ∂μHE[1]) = 0 := by
    linarith [hbulk1, hbulk2, hsum_zero]
  exact hd_eq

private theorem hctFacetTrace_ae_eq_of_shared_facet {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {u : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2}
    (hu0 : u ∈ TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2)
    {K₁ K₂ : Tri2} (hK₁ : K₁ ∈ mesh) (hK₂ : K₂ ∈ mesh) (i₁ i₂ : Fin 3)
    (hu₁ : TauCeti.W1p.restrictL (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK₁) u ∈ localVemSpace K₁ k)
    (hu₂ : TauCeti.W1p.restrictL (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK₂) u ∈ localVemSpace K₂ k)
    (hface : simplexFace K₁ i₁ = simplexFace K₂ i₂) :
    (hctFacetTrace K₁ i₁
        (TauCeti.W1p.restrictL (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₁) u) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)]
      hctFacetTrace K₂ i₂
        (TauCeti.W1p.restrictL (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₂) u) := by
  let x_mid : Vec2 := AffineMap.lineMap (K₁.points (i₁.succAbove 0))
    (K₁.points (i₁.succAbove 1)) (1 / 2 : ℝ)
  have hx_mid : x_mid ∈ openSimplexFace K₁ i₁ := by
    rw [mem_openSimplexFace_iff]
    have hbar : ∀ m : Fin 3, barycentricCoord K₁ m x_mid =
        (1 - (1 / 2 : ℝ)) * (if m = i₁.succAbove 0 then 1 else 0) +
          (1 / 2 : ℝ) * (if m = i₁.succAbove 1 then 1 else 0) := by
      intro m
      dsimp only [x_mid]
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
        barycentricCoord_apply_vertex, barycentricCoord_apply_vertex]
    refine ⟨?_, fun j hji ↦ ?_⟩
    · fin_cases i₁ <;> simp [hbar, Fin.succAbove, Fin.lt_def, Fin.ext_iff]
    · revert hji
      fin_cases i₁ <;> fin_cases j <;> intro hji <;>
        simp [hbar, Fin.succAbove, Fin.lt_def, Fin.ext_iff] at hji ⊢ <;> norm_num
  by_cases hK_eq : K₁ = K₂
  · subst hK_eq
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have hx₀₂ : x_mid ∈ simplexFace K₁ i₂ :=
        hface ▸ openSimplexFace_subset_simplexFace K₁ i₁ hx_mid
      rw [mem_openSimplexFace_iff] at hx_mid
      exact ne_of_gt (hx_mid.2 i₂ (Ne.symm hne)) hx₀₂.2
    subst hi_eq; exact EventuallyEq.rfl
  · by_cases hbd : simplexFace K₁ i₁ ⊆ frontier Ω
    · have h1 := Lp.eq_zero_iff_ae_eq_zero.mp
        (hctFacetTrace_restrictL_eq_zero_of_subset_frontier hmesh hK₁ i₁ hbd hu0)
      have h2 := Lp.eq_zero_iff_ae_eq_zero.mp
        (hctFacetTrace_restrictL_eq_zero_of_subset_frontier hmesh hK₂ i₂ (hface ▸ hbd) hu0)
      have h2' : (hctFacetTrace K₂ i₂
          (TauCeti.W1p.restrictL (U := hctOpen K₂) (Omega := ⟨Ω, hmesh.isOpen⟩)
            (hmesh.interior_subset hK₂) u) : Vec2 → ℝ) =ᵐ[
          (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] 0 := by
        simpa only [hface] using h2
      exact h1.trans h2'.symm
    · rcases hmesh.facet_dichotomy hK₁ i₁ with hbd' | ⟨_, S', hS', i', hface', hnorm'⟩
      · exact (hbd hbd').elim
      · have hS'K₂ : S' = K₂ := by
          by_contra hneS
          obtain ⟨δ₁, hδ₁, _, hb₁, _⟩ := exists_ball_interior_of_mem_openSimplexFace K₁ i₁ hx_mid
          have hx₀S : x_mid ∈ openSimplexFace S' i' :=
            mem_openSimplexFace_of_simplexFace_eq hface' hx_mid
          obtain ⟨δ₂, hδ₂, _, hb₂, _⟩ := exists_ball_interior_of_mem_openSimplexFace S' i' hx₀S
          have hthr₁ : ⟪x_mid, simplexOutwardNormal K₁ i₁⟫ = simplexFacetThreshold K₁ i₁ :=
            (openSimplexFace_eq_openPolyhedronFacet K₁ i₁ ▸ hx_mid).2.1
          have hthr₂ : ⟪x_mid, simplexOutwardNormal S' i'⟫ = simplexFacetThreshold S' i' :=
            (openSimplexFace_eq_openPolyhedronFacet S' i' ▸ hx₀S).2.1
          have hthr_neg : simplexFacetThreshold S' i' = -simplexFacetThreshold K₁ i₁ := by
            rw [← hthr₂, hnorm', inner_neg_right, hthr₁]
          let δ := min δ₁ δ₂
          have hδ : 0 < δ := lt_min hδ₁ hδ₂
          let U : Set Vec2 := Metric.ball x_mid δ ∩ interior K₂.closedInterior
          have hU_open : IsOpen U := isOpen_ball.inter isOpen_interior
          have hx₀K₂ : x_mid ∈ K₂.closedInterior :=
            (hface ▸ openSimplexFace_subset_simplexFace K₁ i₁ hx_mid).1
          rw [← closure_interior_closedInterior K₂] at hx₀K₂
          obtain ⟨w, hwK₂, hwB⟩ := Metric.mem_closure_iff.mp hx₀K₂ δ hδ
          have hU_ne : U.Nonempty := ⟨w, Metric.mem_ball_comm.mp hwB, hwK₂⟩
          have hU_sub : U ⊆ frontier K₁.closedInterior ∪ frontier S'.closedInterior := by
            intro z ⟨hzB, hzK₂⟩
            have hnot₁ : z ∉ interior K₁.closedInterior :=
              Set.disjoint_right.mp (hmesh.disjoint_interior hK₁ hK₂ hK_eq) hzK₂
            have hnot₂ : z ∉ interior S'.closedInterior :=
              Set.disjoint_right.mp (hmesh.disjoint_interior hS' hK₂ hneS) hzK₂
            by_cases hside : ⟪z, simplexOutwardNormal K₁ i₁⟫ ≤ simplexFacetThreshold K₁ i₁
            · exact Or.inl ((isClosed_closedInterior K₁).frontier_eq ▸
                ⟨hb₁ z (Metric.ball_subset_ball (min_le_left _ _) hzB) hside, hnot₁⟩)
            · have hzS : ⟪z, simplexOutwardNormal S' i'⟫ ≤ simplexFacetThreshold S' i' := by
                rw [hnorm', inner_neg_right, hthr_neg]; linarith
              exact Or.inr ((isClosed_closedInterior S').frontier_eq ▸
                ⟨hb₂ z (Metric.ball_subset_ball (min_le_right _ _) hzB) hzS, hnot₂⟩)
          exact (hU_open.measure_pos volume hU_ne).ne'
            (measure_mono_null hU_sub
              (measure_union_null (volume_frontier_closedInterior_eq_zero K₁)
                (volume_frontier_closedInterior_eq_zero S')))
        subst hS'K₂
        have hi'i₂ : i' = i₂ := by
          by_contra hne_i
          have hx₀' : x_mid ∈ openSimplexFace S' i' :=
            mem_openSimplexFace_of_simplexFace_eq hface' hx_mid
          have hx₀₂ : x_mid ∈ simplexFace S' i₂ :=
            hface ▸ openSimplexFace_subset_simplexFace K₁ i₁ hx_mid
          rw [mem_openSimplexFace_iff] at hx₀'
          exact ne_of_gt (hx₀'.2 i₂ (Ne.symm hne_i)) hx₀₂.2
        subst hi'i₂
        let u₁ := TauCeti.W1p.restrictL (U := hctOpen K₁) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK₁) u
        let u₂ := TauCeti.W1p.restrictL (U := hctOpen S') (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hS') u
        let g₁ := vemLocalTrace K₁ k ⟨u₁, hu₁⟩
        let g₂ := vemLocalTrace S' k ⟨u₂, hu₂⟩
        have hsub₁ : simplexFace K₁ i₁ ⊆ frontier K₁.closedInterior :=
          frontier_closedInterior_eq_iUnion_simplexFace K₁ ▸ subset_iUnion (simplexFace K₁) i₁
        have hsub₂ : simplexFace S' i' ⊆ frontier S'.closedInterior :=
          frontier_closedInterior_eq_iUnion_simplexFace S' ▸ subset_iUnion (simplexFace S') i'
        have hae₁ : (hctFacetTrace K₁ i₁ u₁ : Vec2 → ℝ) =ᵐ[
            (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] frontierExtFun K₁ g₁.1 :=
          (hctFacetTrace_ae_eq_hctFrontierTrace K₁ i₁ u₁).trans
            (ae_restrict_of_ae_restrict_of_subset hsub₁
              (vemLocalTrace_ae_eq_hctFrontierTrace K₁ k ⟨u₁, hu₁⟩).symm)
        have hae₂ : (hctFacetTrace S' i' u₂ : Vec2 → ℝ) =ᵐ[
            (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] frontierExtFun S' g₂.1 := by
          rw [hface]
          exact (hctFacetTrace_ae_eq_hctFrontierTrace S' i' u₂).trans
            (ae_restrict_of_ae_restrict_of_subset hsub₂
              (vemLocalTrace_ae_eq_hctFrontierTrace S' k ⟨u₂, hu₂⟩).symm)
        let d : Vec2 → ℝ := fun x ↦ frontierExtFun K₁ g₁.1 x - frontierExtFun S' g₂.1 x
        have hcont₁ : ContinuousOn (frontierExtFun K₁ g₁.1) (simplexFace K₁ i₁) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (simplexFace K₁ i₁).domRestrict (frontierExtFun K₁ g₁.1) =
              fun y : simplexFace K₁ i₁ ↦ g₁.1 ⟨y.1, hsub₁ y.2⟩ := by
            ext y; exact frontierExtFun_apply_of_mem K₁ g₁.1 (hsub₁ y.2)
          rw [heq]
          exact g₁.1.continuous.comp (continuous_inclusion hsub₁)
        have hcont₂ : ContinuousOn (frontierExtFun S' g₂.1) (simplexFace K₁ i₁) := by
          rw [hface, continuousOn_iff_continuous_domRestrict]
          have heq : (simplexFace S' i').domRestrict (frontierExtFun S' g₂.1) =
              fun y : simplexFace S' i' ↦ g₂.1 ⟨y.1, hsub₂ y.2⟩ := by
            ext y; exact frontierExtFun_apply_of_mem S' g₂.1 (hsub₂ y.2)
          rw [heq]
          exact g₂.1.continuous.comp (continuous_inclusion hsub₂)
        have hd_cont : ContinuousOn d (simplexFace K₁ i₁) := hcont₁.sub hcont₂
        have hd_open : ∀ x₀ ∈ openSimplexFace K₁ i₁, d x₀ = 0 := by
          intro x₀ hx₀
          by_contra hd0
          have hx₀F : x₀ ∈ simplexFace K₁ i₁ := openSimplexFace_subset_simplexFace K₁ i₁ hx₀
          obtain ⟨δ, hδ_pos, hunion, hballΩ, hmiss₁, hmiss₂⟩ :=
            exists_ball_shared_openFace hmesh hK₁ hS' hface hnorm' hx₀
          obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.continuousWithinAt_iff.mp (hd_cont x₀ hx₀F)
            (|d x₀| / 2) (half_pos (abs_pos.mpr hd0))
          let r := min (δ / 2) r₀
          have hr : 0 < r := lt_min (half_pos hδ_pos) hr₀_pos
          let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
          have hb_cd : ContDiff ℝ 1 b := b.contDiff
          have hb_out : b.rOut < δ :=
            lt_of_lt_of_le (half_lt_self hr) ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
          have hint_bump_ae :
              (∫ x in simplexFace K₁ i₁, b x * d x ∂μHE[1]) = 0 := by
            have hcongr :
                (∫ x in simplexFace K₁ i₁, b x * d x ∂μHE[1]) =
                  ∫ x in simplexFace K₁ i₁,
                    b x * (hctFacetTrace K₁ i₁ u₁ x - hctFacetTrace S' i' u₂ x) ∂μHE[1] := by
              refine integral_congr_ae ?_
              filter_upwards [hae₁, hae₂] with x h1 h2
              dsimp only [d]; rw [h1, h2]
            rw [hcongr]
            exact setIntegral_facet_bump_eq_zero_of_shared hmesh hK₁ hS' hK_eq hface hnorm'
              hunion hballΩ hmiss₁ hmiss₂ b hb_out
          have hfin_F : IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)) :=
            ⟨by
              rw [Measure.restrict_apply_univ]
              exact euclideanHausdorffMeasure_simplexFace_lt_top K₁ i₁⟩
          obtain ⟨M_d, hMd⟩ := (isCompact_simplexFace K₁ i₁).exists_bound_of_continuousOn hd_cont
          have hint_bd : IntegrableOn (fun x ↦ b x * d x) (simplexFace K₁ i₁) μHE[1] :=
            memLp_one_iff_integrable.1 <| MemLp.of_bound
              ((hb_cd.continuous.continuousOn.mul hd_cont).aestronglyMeasurable
                (measurableSet_simplexFace K₁ i₁)) M_d
              ((ae_restrict_iff' (measurableSet_simplexFace K₁ i₁)).2
                (Eventually.of_forall fun x hxF ↦ by
                  rw [norm_mul, Real.norm_of_nonneg b.nonneg]
                  exact mul_le_of_le_one_left (norm_nonneg _) b.le_one |>.trans (hMd x hxF)))
          have hpos_meas : 0 < μHE[1] (Metric.ball x₀ (r / 4) ∩ simplexFace K₁ i₁) :=
            hausdorffMeasure_ball_inter_simplexFace_pos K₁ i₁ hx₀F (by positivity)
          have hmeas_top : μHE[1] (Metric.ball x₀ (r / 4) ∩ simplexFace K₁ i₁) ≠ ⊤ :=
            ne_top_of_le_ne_top (euclideanHausdorffMeasure_simplexFace_lt_top K₁ i₁).ne
              (measure_mono inter_subset_right)
          let A := Metric.ball x₀ (r / 4) ∩ simplexFace K₁ i₁
          let B := simplexFace K₁ i₁ \ Metric.ball x₀ (r / 4)
          have hA_meas : MeasurableSet A :=
            isOpen_ball.measurableSet.inter (measurableSet_simplexFace K₁ i₁)
          have hB_meas : MeasurableSet B :=
            (measurableSet_simplexFace K₁ i₁).diff isOpen_ball.measurableSet
          have hAB_eq : A ∪ B = simplexFace K₁ i₁ := by
            ext x; simp only [A, B, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
          have hAB_disj : Disjoint A B :=
            Set.disjoint_left.mpr fun _ hxA hxB ↦ hxB.2 hxA.1
          have hsplit_int : (∫ x in simplexFace K₁ i₁, b x * d x ∂μHE[1]) =
              (∫ x in A, b x * d x ∂μHE[1]) + (∫ x in B, b x * d x ∂μHE[1]) := by
            conv_lhs => rw [← hAB_eq]
            exact setIntegral_union hAB_disj hB_meas
              (hint_bd.mono_set inter_subset_right) (hint_bd.mono_set Set.sdiff_subset)
          rcases lt_or_gt_of_ne hd0 with hneg | hpos
          · have hle_zero : ∀ x ∈ simplexFace K₁ i₁, b x * d x ≤ 0 := by
              intro x hxF
              by_cases hxr : x ∈ Metric.ball x₀ r
              · have hdx : d x < 0 := by
                  have hdist := hr₀ hxF ((Metric.ball_subset_ball (min_le_right _ _)) hxr)
                  rw [Real.dist_eq, abs_of_neg hneg] at hdist
                  linarith [(abs_lt.mp hdist).2]
                exact mul_nonpos_of_nonneg_of_nonpos b.nonneg hdx.le
              · have hx_not : x ∉ tsupport b := fun hts ↦ hxr (by
                  rw [b.tsupport_eq] at hts
                  exact Metric.closedBall_subset_ball (half_lt_self hr) hts)
                have hb0 : b x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx_not).self_of_nhds
                rw [hb0, zero_mul]
            have hle_half : ∀ x ∈ A, b x * d x ≤ d x₀ / 2 := by
              intro x ⟨hxb, hxF⟩
              have hbx1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
              have hdist := hr₀ hxF ((Metric.ball_subset_ball
                ((by linarith : r / 4 ≤ r).trans (min_le_right _ _))) hxb)
              rw [hbx1, one_mul]
              rw [Real.dist_eq, abs_of_neg hneg] at hdist
              linarith [(abs_lt.mp hdist).2]
            have hlt : (∫ x in simplexFace K₁ i₁, b x * d x ∂μHE[1]) < 0 := by
              have hB_nonpos : (∫ x in B, b x * d x ∂μHE[1]) ≤ 0 :=
                setIntegral_nonpos hB_meas fun x hxB ↦ hle_zero x hxB.1
              have hmono2 :
                  (∫ x in A, b x * d x ∂μHE[1]) ≤ ∫ _ in A, d x₀ / 2 ∂μHE[1] :=
                setIntegral_mono_on (hint_bd.mono_set inter_subset_right)
                  (integrableOn_const (hs := hmeas_top)) hA_meas hle_half
              rw [setIntegral_const, Measure.real, smul_eq_mul] at hmono2
              have hprod_neg : (μHE[1] A).toReal * (d x₀ / 2) < 0 :=
                mul_neg_of_pos_of_neg (ENNReal.toReal_pos hpos_meas.ne' hmeas_top) (by linarith)
              linarith [hsplit_int]
            exact hlt.ne hint_bump_ae
          · have hge_zero : ∀ x ∈ simplexFace K₁ i₁, 0 ≤ b x * d x := by
              intro x hxF
              by_cases hxr : x ∈ Metric.ball x₀ r
              · have hdx : 0 < d x := by
                  have hdist := hr₀ hxF ((Metric.ball_subset_ball (min_le_right _ _)) hxr)
                  rw [Real.dist_eq, abs_of_pos hpos] at hdist
                  linarith [(abs_lt.mp hdist).1]
                exact mul_nonneg b.nonneg hdx.le
              · have hx_not : x ∉ tsupport b := fun hts ↦ hxr (by
                  rw [b.tsupport_eq] at hts
                  exact Metric.closedBall_subset_ball (half_lt_self hr) hts)
                have hb0 : b x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx_not).self_of_nhds
                rw [hb0, zero_mul]
            have hge_half : ∀ x ∈ A, d x₀ / 2 ≤ b x * d x := by
              intro x ⟨hxb, hxF⟩
              have hbx1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hxb)
              have hdist := hr₀ hxF ((Metric.ball_subset_ball
                ((by linarith : r / 4 ≤ r).trans (min_le_right _ _))) hxb)
              rw [hbx1, one_mul]
              rw [Real.dist_eq, abs_of_pos hpos] at hdist
              linarith [(abs_lt.mp hdist).1]
            have hgt : 0 < ∫ x in simplexFace K₁ i₁, b x * d x ∂μHE[1] := by
              have hB_nonneg : 0 ≤ ∫ x in B, b x * d x ∂μHE[1] :=
                setIntegral_nonneg hB_meas fun x hxB ↦ hge_zero x hxB.1
              have hmono2 :
                  (∫ _ in A, d x₀ / 2 ∂μHE[1]) ≤ ∫ x in A, b x * d x ∂μHE[1] :=
                setIntegral_mono_on (integrableOn_const (hs := hmeas_top))
                  (hint_bd.mono_set inter_subset_right) hA_meas hge_half
              rw [setIntegral_const, Measure.real, smul_eq_mul] at hmono2
              have hprod_pos : 0 < (μHE[1] A).toReal * (d x₀ / 2) :=
                mul_pos (ENNReal.toReal_pos hpos_meas.ne' hmeas_top) (half_pos hpos)
              linarith [hsplit_int]
            exact hgt.ne' hint_bump_ae
        have hsub_diff : {x | x ∈ simplexFace K₁ i₁ ∧ d x ≠ 0} ⊆
            simplexFace K₁ i₁ \ openSimplexFace K₁ i₁ := fun x hx ↦
          show x ∈ simplexFace K₁ i₁ ∧ x ∉ openSimplexFace K₁ i₁ from
            ⟨hx.1, fun hxo ↦ hx.2 (hd_open x hxo)⟩
        have hnull : μHE[1] {x | x ∈ simplexFace K₁ i₁ ∧ d x ≠ 0} = 0 :=
          measure_mono_null hsub_diff
            (euclideanHausdorffMeasure_simplexFace_diff_openSimplexFace_eq_zero K₁ i₁)
        have hd_ae : d =ᵐ[(μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)] 0 := by
          rw [EventuallyEq, ae_restrict_iff' (measurableSet_simplexFace K₁ i₁), ae_iff]
          exact measure_mono_null (fun x hx ↦ by
            simp only [Pi.zero_apply, Classical.not_imp] at hx
            exact ⟨hx.1, hx.2⟩) hnull
        have hd_eqOn := eq_zero_of_continuousOn_simplexFace_ae_eq_zero K₁ i₁ hd_cont hd_ae
        refine hae₁.trans (EventuallyEq.trans ?_ hae₂.symm)
        rw [EventuallyEq, ae_restrict_iff' (measurableSet_simplexFace K₁ i₁)]
        exact Eventually.of_forall fun x hx ↦ sub_eq_zero.mp (@hd_eqOn x hx)

end SharedFacetTraces

/-! ### 3. Global HCT Gradient Interpolation $\Pi_h^\nabla$ (`\label{l-e}`) and Space $V_h$ -/

section GlobalHctGradInterp

private theorem localHctGradInterp_ae_eq_hctFacetTrace (K : Tri2) (k : ℕ)
    (u : localVemSpace K k) (i : Fin 3) :
    (localHctGradInterp K k (vemLocalTrace K k u, u.1) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K i)]
      hctFacetTrace K i u.1 := by
  let vh := localHctGradInterp K k (vemLocalTrace K k u, u.1)
  have htr_fr : (vh : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (frontier K.closedInterior)]
      hctFrontierTrace K u.1 := by
    have h1 := hctFrontierTrace_ae_eq_of_continuousOn K
      (by simpa only [closure_interior_closedInterior K] using vh.continuousOn_closure)
      (value_hctLocalToW1p_ae K k vh)
    have h2 : hctFrontierTrace K (hctLocalToW1p K k vh) = hctFrontierTrace K u.1 := by
      rw [← boundaryPolyToL2_hctBoundaryTrace K k vh, localHctGradInterp_boundaryTrace,
        boundaryPolyToL2_vemLocalTrace]
    exact h1.symm.trans (Lp.ext_iff.mp h2)
  have hsub : simplexFace K i ⊆ frontier K.closedInterior :=
    frontier_closedInterior_eq_iUnion_simplexFace K ▸ subset_iUnion (simplexFace K) i
  exact (EventuallyEq.filter_mono htr_fr (ae_mono (Measure.restrict_mono hsub le_rfl))).trans
    (hctFacetTrace_ae_eq_hctFrontierTrace K i u.1).symm

private theorem globalHctZeroSpace_ext_restrict {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (v₁ v₂ : globalHctZeroSpace hmesh k)
    (h : ∀ K (hK : K ∈ mesh),
      globalHctZeroRestrict hmesh k K hK v₁ = globalHctZeroRestrict hmesh k K hK v₂) :
    v₁ = v₂ := by
  apply Subtype.ext; apply ConformingFE.ext_iff_eqOn_closure.mpr
  intro x hx
  rw [← hmesh.iUnion_closedInterior] at hx
  obtain ⟨K, hK, hxK⟩ := mem_iUnion₂.mp hx
  rw [← globalHctZeroRestrict_apply hmesh k K hK v₁ hxK,
    ← globalHctZeroRestrict_apply hmesh k K hK v₂ hxK, h K hK]

private noncomputable def vemLocalInterpFamily {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : globalVemSpace hmesh k)
    (K : Tri2) (hK : K ∈ mesh) : hctLocalSpace K k :=
  localHctGradInterp K k
    (vemLocalTrace K k (vemRestrictLocal hmesh k K hK u),
      (vemRestrictLocal hmesh k K hK u).1)

private lemma vemLocalInterpFamily_bdry {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : globalVemSpace hmesh k)
    (K : Tri2) (hK : K ∈ mesh) (i : Fin 3) (hsub : simplexFace K i ⊆ frontier Ω) :
    (vemLocalInterpFamily hmesh k u K hK : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K i)] 0 :=
  (localHctGradInterp_ae_eq_hctFacetTrace K k (vemRestrictLocal hmesh k K hK u) i).trans
    (Lp.eq_zero_iff_ae_eq_zero.mp
      (hctFacetTrace_restrictL_eq_zero_of_subset_frontier hmesh hK i hsub u.1.2))

private lemma vemLocalInterpFamily_adj {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : globalVemSpace hmesh k)
    (K₁ : Tri2) (hK₁ : K₁ ∈ mesh) (K₂ : Tri2) (hK₂ : K₂ ∈ mesh)
    (i₁ i₂ : Fin 3) (hface : simplexFace K₁ i₁ = simplexFace K₂ i₂) :
    (vemLocalInterpFamily hmesh k u K₁ hK₁ : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)]
      vemLocalInterpFamily hmesh k u K₂ hK₂ := by
  have h2 := localHctGradInterp_ae_eq_hctFacetTrace K₂ k
    (vemRestrictLocal hmesh k K₂ hK₂ u) i₂
  have h2' : (vemLocalInterpFamily hmesh k u K₂ hK₂ : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (simplexFace K₁ i₁)]
      hctFacetTrace K₂ i₂ (vemRestrictLocal hmesh k K₂ hK₂ u).1 := by
    simpa only [vemLocalInterpFamily, hface] using h2
  exact (localHctGradInterp_ae_eq_hctFacetTrace K₁ k (vemRestrictLocal hmesh k K₁ hK₁ u) i₁).trans
    ((hctFacetTrace_ae_eq_of_shared_facet hmesh k u.1.2 hK₁ hK₂ i₁ i₂ (u.2 K₁ hK₁)
      (u.2 K₂ hK₂) hface).trans h2'.symm)

/-- Global Hsieh–Clough–Tocher gradient interpolation operator
$\Pi_h^\nabla : \tilde{V}_h \to V_h \le H^1_0(\Omega)$ (`\label{l-e}`). -/
noncomputable def globalHctGradInterp {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    globalVemSpace hmesh k →ₗ[ℝ] globalHctZeroSpace hmesh k where
  toFun u :=
    globalHctZeroOfLocalFamily hmesh k (vemLocalInterpFamily hmesh k u)
      (vemLocalInterpFamily_bdry hmesh k u) (vemLocalInterpFamily_adj hmesh k u)
  map_add' u₁ u₂ := by
    apply globalHctZeroSpace_ext_restrict hmesh k
    intro K hK
    have h12 := globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k
      (vemLocalInterpFamily hmesh k (u₁ + u₂)) (vemLocalInterpFamily_bdry hmesh k (u₁ + u₂))
      (vemLocalInterpFamily_adj hmesh k (u₁ + u₂)) K hK
    have h1 := globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k
      (vemLocalInterpFamily hmesh k u₁) (vemLocalInterpFamily_bdry hmesh k u₁)
      (vemLocalInterpFamily_adj hmesh k u₁) K hK
    have h2 := globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k
      (vemLocalInterpFamily hmesh k u₂) (vemLocalInterpFamily_bdry hmesh k u₂)
      (vemLocalInterpFamily_adj hmesh k u₂) K hK
    have hrhs : globalHctZeroRestrict hmesh k K hK
        (globalHctZeroOfLocalFamily hmesh k (vemLocalInterpFamily hmesh k u₁)
          (vemLocalInterpFamily_bdry hmesh k u₁) (vemLocalInterpFamily_adj hmesh k u₁) +
        globalHctZeroOfLocalFamily hmesh k (vemLocalInterpFamily hmesh k u₂)
          (vemLocalInterpFamily_bdry hmesh k u₂) (vemLocalInterpFamily_adj hmesh k u₂)) =
        vemLocalInterpFamily hmesh k u₁ K hK + vemLocalInterpFamily hmesh k u₂ K hK :=
      ((globalHctZeroRestrict hmesh k K hK).map_add _ _).trans (congrArg₂ (· + ·) h1 h2)
    refine h12.trans (Eq.trans ?_ hrhs.symm)
    simp only [vemLocalInterpFamily, map_add, Submodule.coe_add]
    exact (localHctGradInterp K k).map_add (_, _) (_, _)
  map_smul' c u := by
    apply globalHctZeroSpace_ext_restrict hmesh k
    intro K hK
    have hcu := globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k
      (vemLocalInterpFamily hmesh k (c • u)) (vemLocalInterpFamily_bdry hmesh k (c • u))
      (vemLocalInterpFamily_adj hmesh k (c • u)) K hK
    have hu := globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k
      (vemLocalInterpFamily hmesh k u) (vemLocalInterpFamily_bdry hmesh k u)
      (vemLocalInterpFamily_adj hmesh k u) K hK
    have hrhs : (RingHom.id ℝ c) • globalHctZeroRestrict hmesh k K hK
        (globalHctZeroOfLocalFamily hmesh k (vemLocalInterpFamily hmesh k u)
          (vemLocalInterpFamily_bdry hmesh k u) (vemLocalInterpFamily_adj hmesh k u)) =
        c • vemLocalInterpFamily hmesh k u K hK := by
      rw [RingHom.id_apply, hu]
    refine hcu.trans (Eq.trans ?_ (hrhs.symm.trans
      ((globalHctZeroRestrict hmesh k K hK).map_smul c _).symm))
    simp only [vemLocalInterpFamily, map_smul, Submodule.coe_smul]
    exact (localHctGradInterp K k).map_smul c (_, _)

theorem globalHctZeroRestrict_globalHctGradInterp {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (u : globalVemSpace hmesh k) :
    globalHctZeroRestrict hmesh k K hK (globalHctGradInterp hmesh k u) =
      localHctGradInterp K k
        (vemLocalTrace K k (vemRestrictLocal hmesh k K hK u),
          (vemRestrictLocal hmesh k K hK u).1) :=
  globalHctZeroRestrict_globalHctZeroOfLocalFamily hmesh k _ _ _ K hK

attribute [local irreducible] globalHctGradInterp

/-- Local interior gradient orthogonality (`\eqref{l-e}`) satisfied by `globalHctGradInterp`
against every interior HCT bubble $w_h \in H^1_0(K) \cap \mathbb{V}_k(K)$. -/
theorem globalHctGradInterp_grad_eq {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (K : Tri2) (hK : K ∈ mesh)
    (u : globalVemSpace hmesh k) (w_h : hctLocalZeroSpace K k) :
    ⟪TauCeti.W1p.gradient
        (hctLocalToW1p K k (globalHctZeroRestrict hmesh k K hK (globalHctGradInterp hmesh k u))),
      TauCeti.W1p.gradient (hctLocalToW1p K k w_h.1)⟫ =
    ⟪TauCeti.W1p.gradient (vemRestrictLocal hmesh k K hK u).1,
      TauCeti.W1p.gradient (hctLocalToW1p K k w_h.1)⟫ :=
  (congrArg (fun z ↦ ⟪TauCeti.W1p.gradient (hctLocalToW1p K k z),
      TauCeti.W1p.gradient (hctLocalToW1p K k w_h.1)⟫)
    (globalHctZeroRestrict_globalHctGradInterp hmesh k K hK u)).trans
    (localHctGradInterp_grad_eq K k _ _ w_h)

/-- **Lemma 2.1 (elementwise polynomial preservation, `\label{p-p}`)**: if $u \in \tilde{V}_h$
agrees on triangle $K \in \mathcal{T}_h$ with a polynomial $p \in P_k(K)$, then
$(\Pi_h^\nabla u)|_K = p|_K$. -/
theorem globalHctZeroRestrict_globalHctGradInterp_of_polyFun
    {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) {K : Tri2} (hK : K ∈ mesh)
    (u : globalVemSpace hmesh k) (p : Module.polyFunSubmodule Vec2 k)
    (hp : (vemRestrictLocal hmesh k K hK u).1 = hctLocalToW1p K k (polyToHctLocal K k p)) :
    globalHctZeroRestrict hmesh k K hK (globalHctGradInterp hmesh k u) =
      polyToHctLocal K k p := by
  rw [globalHctZeroRestrict_globalHctGradInterp]
  have hu_eq : vemRestrictLocal hmesh k K hK u =
      ⟨hctLocalToW1p K k (polyToHctLocal K k p), polyToHctLocal_mem_localVemSpace K k p⟩ :=
    Subtype.ext hp
  rw [hu_eq, vemLocalTrace_polyToHctLocal K k p]
  exact localHctGradInterp_polyFun K k p

/-- The stabilizer-free interpolated virtual finite element space
$V_h = \Pi_h^\nabla(\tilde{V}_h) \le H^1_0(\Omega)$ (`\label{V-h}`). -/
noncomputable def vemInterpSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Submodule ℝ (globalHctZeroSpace hmesh k) :=
  LinearMap.range (globalHctGradInterp hmesh k)

@[simp, grind =]
theorem mem_vemInterpSpace_iff {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    {hmesh : IsConformingMesh Ω mesh σ Q} {k : ℕ}
    {v : globalHctZeroSpace hmesh k} :
    v ∈ vemInterpSpace hmesh k ↔ ∃ u : globalVemSpace hmesh k, globalHctGradInterp hmesh k u = v :=
  LinearMap.mem_range

instance instFiniteDimensionalVemInterpSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (vemInterpSpace hmesh k) := by
  have _ : FiniteDimensional ℝ (globalHctZeroSpace hmesh k) :=
    instFiniteDimensionalGlobalHctZeroSpace hmesh k
  exact Submodule.finiteDimensional_of_le (le_top : vemInterpSpace hmesh k ≤ ⊤)

/-- **Lemma 2.1 (global polynomial preservation, `\label{p-p}`)**: $\Pi_h^\nabla$ reproduces every
conforming $P_k$ Lagrange finite element function $p \in S_h^k(\mathcal{T}_h) \cap H^1_0(\Omega)$.
-/
theorem globalHctGradInterp_lagrangeZero {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (p : lagrangeZeroSpace hmesh k) :
    globalHctGradInterp hmesh k (lagrangeZeroToVem hmesh k p) =
      lagrangeZeroToGlobalHctZero hmesh k p := by
  apply globalHctZeroSpace_ext_restrict hmesh k
  intro K hK
  let qK := localPolyRep hK (ConformingFE.toSubmoduleLM p.1)
  refine (globalHctZeroRestrict_globalHctGradInterp_of_polyFun hmesh k hK _ qK ?_).trans
    (globalHctZeroRestrict_lagrangeZero hmesh k K hK p).symm
  exact (coe_vemRestrictLocal hmesh k K hK (lagrangeZeroToVem hmesh k p)).trans <|
    (congrArg (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK))
      ((congrArg Subtype.val (coe_lagrangeZeroToVem hmesh k p)).trans
        (coe_globalHctZeroToW1p0 hmesh k (lagrangeZeroToGlobalHctZero hmesh k p)))).trans <|
    (hctLocalToW1p_globalHctZeroRestrict hmesh k K hK _).symm.trans
      (congrArg (hctLocalToW1p K k) (globalHctZeroRestrict_lagrangeZero hmesh k K hK p))

/-- **Lemma 2.1 / Lemma 2.2 (global injectivity of $\Pi_h^\nabla$ on $\tilde{V}_h$)**:
$\Pi_h^\nabla : \tilde{V}_h \to V_h$ is injective (`\label{p-u-0}`–`\label{p-k-2}`). -/
theorem globalHctGradInterp_injective {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Function.Injective (globalHctGradInterp hmesh k) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hloc0 : ∀ K : Tri2, ∀ hK : K ∈ mesh, vemRestrictLocal hmesh k K hK u = 0 := by
    intro K hK
    have hK0 : globalHctZeroRestrict hmesh k K hK (globalHctGradInterp hmesh k u) = 0 :=
      (congrArg (globalHctZeroRestrict hmesh k K hK) hu).trans
        (map_zero (globalHctZeroRestrict hmesh k K hK))
    rw [globalHctZeroRestrict_globalHctGradInterp] at hK0
    have h0 : localHctGradInterp K k (vemLocalTrace K k 0, (0 : localVemSpace K k).1) = 0 := by
      have hp : (vemLocalTrace K k 0, (0 : localVemSpace K k).1) = 0 :=
        Prod.ext (map_zero (vemLocalTrace K k)) (localVemSpace K k).coe_zero
      exact (congrArg (localHctGradInterp K k) hp).trans (map_zero (localHctGradInterp K k))
    exact localHctGradInterp_injective_on_localVemSpace K k
      (a₁ := vemRestrictLocal hmesh k K hK u) (a₂ := 0) (hK0.trans h0.symm)
  have hae_K : ∀ K ∈ mesh.attach,
      ∀ᵐ x ∂volume, x ∈ interior K.1.closedInterior →
        (TauCeti.W1p.value (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : Vec2 → ℝ) x = 0 := by
    rintro ⟨K, hK⟩ _
    have hv1 := TauCeti.W1p.value_restrictL_ae (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
      (hmesh.interior_subset hK) (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)
    have hres0 : TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
        (hmesh.interior_subset hK) (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
      (coe_vemRestrictLocal hmesh k K hK u).symm.trans
        ((congrArg Subtype.val (hloc0 K hK)).trans (localVemSpace K k).coe_zero)
    have hv2 : TauCeti.W1p.value
        (TauCeti.W1p.restrictL (U := hctOpen K) (Omega := ⟨Ω, hmesh.isOpen⟩)
          (hmesh.interior_subset hK) (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) = 0 :=
      (congrArg TauCeti.W1p.value hres0).trans
        ((TauCeti.W1p.valueL_apply 0).symm.trans (map_zero TauCeti.W1p.valueL))
    have hv3 := Lp.eq_zero_iff_ae_eq_zero.mp hv2
    exact (ae_restrict_iff' isOpen_interior.measurableSet).mp (hv1.symm.trans hv3)
  have hfr_K : ∀ K ∈ mesh.attach, ∀ᵐ x ∂volume, x ∉ frontier K.1.closedInterior := by
    rintro ⟨K, _⟩ _
    rw [ae_iff]
    have hset : {x | ¬ x ∉ frontier K.closedInterior} = frontier K.closedInterior := by
      ext x; simp
    rw [hset]
    exact volume_frontier_closedInterior_eq_zero K
  have hzero_ae : ∀ᵐ x ∂volume, x ∈ Ω →
      (TauCeti.W1p.value (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : Vec2 → ℝ) x = 0 := by
    filter_upwards [(Filter.eventually_all_finset mesh.attach).mpr hae_K,
      (Filter.eventually_all_finset mesh.attach).mpr hfr_K] with x hxK hxfr hxΩ
    have hxcl : x ∈ closure Ω := subset_closure hxΩ
    rw [← hmesh.iUnion_closedInterior] at hxcl
    obtain ⟨K, hK, hxKcl⟩ := mem_iUnion₂.mp hxcl
    have hxint : x ∈ interior K.closedInterior := by
      by_contra hnot
      exact hxfr ⟨K, hK⟩ (Finset.mem_attach _ _)
        ((isClosed_closedInterior K).frontier_eq ▸ ⟨hxKcl, hnot⟩)
    exact hxK ⟨K, hK⟩ (Finset.mem_attach _ _) hxint
  have hae_res : (TauCeti.W1p.value (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) : Vec2 → ℝ) =ᵐ[
      volume.restrict Ω] 0 :=
    (ae_restrict_iff' hmesh.isOpen.measurableSet).mpr hzero_ae
  have hval0 : TauCeti.W1p.value (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mpr hae_res
  have hw1p0 : (u.1 : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
    TauCeti.W1p.ext_value (hval0.trans
      ((TauCeti.W1p.valueL_apply 0).symm.trans (map_zero TauCeti.W1p.valueL)).symm)
  have hu0 : (u : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2) = 0 :=
    Subtype.ext (hw1p0.trans (TauCeti.w1p0Submodule volume ⟨Ω, hmesh.isOpen⟩ 2).coe_zero.symm)
  exact Subtype.ext (hu0.trans (globalVemSpace hmesh k).coe_zero.symm)

/-- Canonical linear isomorphism $\tilde{V}_h \simeq V_h$ induced by $\Pi_h^\nabla$. -/
noncomputable def globalHctGradInterpEquiv {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    globalVemSpace hmesh k ≃ₗ[ℝ] vemInterpSpace hmesh k :=
  LinearEquiv.ofInjective (globalHctGradInterp hmesh k) (globalHctGradInterp_injective hmesh k)

theorem coe_globalHctGradInterpEquiv_apply {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) (u : globalVemSpace hmesh k) :
    (globalHctGradInterpEquiv hmesh k u : globalHctZeroSpace hmesh k) =
      globalHctGradInterp hmesh k u :=
  LinearEquiv.ofInjective_apply (globalHctGradInterp hmesh k) u

attribute [local irreducible] vemInterpSpace globalHctGradInterpEquiv

instance instFiniteDimensionalGlobalVemSpace {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    FiniteDimensional ℝ (globalVemSpace hmesh k) :=
  (globalHctGradInterpEquiv hmesh k).symm.finiteDimensional

/-- Exact dimension equality $\dim V_h = \dim \tilde{V}_h$ under HCT macro-triangle interpolation
(contrasting with the rank deficiency $\dim V_h < \dim \tilde{V}_h$ of standard VEM for $k \ge 2$).
-/
theorem finrank_vemInterpSpace_eq {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ) :
    Module.finrank ℝ (vemInterpSpace hmesh k) = Module.finrank ℝ (globalVemSpace hmesh k) :=
  (globalHctGradInterpEquiv hmesh k).symm.finrank_eq

end GlobalHctGradInterp

/-! ### 4. Poincaré Bound and Unique Solvability of `\eqref{f-e}` (Lemma 2.2) -/

section WellPosednessEquation

attribute [local irreducible] globalVemSpace

/-- Poincaré constant on $W^{1,2}_0(\Omega)$ for any $(\sigma, Q)$-conforming planar mesh domain:
`‖w‖_{L^2(Ω)} ≤ C_P ‖∇w‖_{L^2(Ω)}` for all `w ∈ W^{1,2}_0(Ω)`. -/
theorem poincare_const_w1p0 {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ w : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2,
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ ≤
        C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ := by
  have hΩ_fin : (volume : Measure Vec2) Ω ≠ (∞ : ℝ≥0∞) := hmesh.isBounded.measure_lt_top.ne
  have hfin : Module.finrank ℝ Vec2 = Fintype.card (Fin 2) := finrank_euclideanSpace
  obtain ⟨P, hPfin, hP⟩ :
      ∃ P : ℝ≥0∞, P ≠ (∞ : ℝ≥0∞) ∧ ∀ w : TauCeti.W1p0 volume ⟨Ω, hmesh.isOpen⟩ 2,
        eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) 2
            (volume.restrict Ω) ≤
          P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ₑ :=
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by rw [hfin, sub_zero]; positivity) hΩ_fin), fun w ↦
      TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt (mu := volume) (q := 2)
        ENNReal.ofNat_ne_top hΩ_fin le_rfl (δ := 0) (by simp) (by rw [hfin]; positivity) w.2⟩
  refine ⟨P.toReal + 1, by positivity, fun w ↦ ?_⟩
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hPfin eNorm_ne_top) (hP w)
  rw [ENNReal.toReal_mul, toReal_eNorm] at h1
  have hnorm_eq :
      (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)) 2
        (volume.restrict Ω)).toReal =
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume ⟨Ω, hmesh.isOpen⟩ 2)‖ := rfl
  rw [hnorm_eq] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- **Lemma 2.2 (Unique solvability of the stabilizer-free VEM equation `\eqref{f-e}`)**:
for every $f \in L^2(\Omega)$ and every $k \in \mathbb{N}$, there exists a unique discrete solution
$u_h \in V_h = \Pi_h^\nabla(\tilde{V}_h)$ satisfying
$(\nabla u_h, \nabla v_h)_h = (f, v_h)$ for all $v_h \in V_h$. -/
theorem existsUnique_sfVemSolution {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∃! u_h : vemInterpSpace hmesh k, ∀ v_h : vemInterpSpace hmesh k,
      pressureGradInner (isConformingMesh_globalHctMesh hmesh) k u_h.1.1 v_h.1.1 =
        ⟪f, globalHctZeroToL2 hmesh k v_h.1⟫ := by
  let V := vemInterpSpace hmesh k
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u_h ↦
        { toFun := fun v_h ↦
            pressureGradInner (isConformingMesh_globalHctMesh hmesh) k u_h.1.1 v_h.1.1
          map_add' := fun v₁ v₂ ↦ by simp [map_add]
          map_smul' := fun r v ↦ by simp [map_smul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp [map_add]
      map_smul' := fun r u ↦ by ext v; simp [map_smul] }
  let ℓ : V →ₗ[ℝ] ℝ :=
    { toFun := fun v_h ↦ ⟪f, globalHctZeroToL2 hmesh k v_h.1⟫
      map_add' := fun v₁ v₂ ↦ by simp [map_add, inner_add_right]
      map_smul' := fun r v ↦ by simp [map_smul, real_inner_smul_right] }
  obtain ⟨C_P, hCP, hpoinc⟩ := poincare_const_w1p0 hmesh
  have hdef : ∀ u_h : V, u_h ≠ 0 → B u_h u_h ≠ 0 := by
    intro u_h hu_ne hB0
    have hgrad_inner :
        ⟪TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k u_h.1),
          TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k u_h.1)⟫ = 0 := by
      rw [inner_gradient_globalHctZeroToW1p]; exact hB0
    have hgrad0 : TauCeti.W1p.gradient (globalHctZeroToW1p hmesh k u_h.1) = 0 :=
      inner_self_eq_zero.mp hgrad_inner
    have hval_le := hpoinc (globalHctZeroToW1p0 hmesh k u_h.1)
    rw [coe_globalHctZeroToW1p0, hgrad0, norm_zero, mul_zero] at hval_le
    have hval0 : TauCeti.W1p.value (globalHctZeroToW1p hmesh k u_h.1) = 0 :=
      norm_le_zero_iff.mp hval_le
    have hw1p0 : globalHctZeroToW1p hmesh k u_h.1 = 0 :=
      TauCeti.W1p.ext_value (hval0.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
    exact hu_ne (Subtype.ext (globalHctZeroToW1p_injective hmesh k
      (hw1p0.trans (map_zero _).symm)))
  exact existsUnique_bilinear_eq_of_definite B hdef ℓ

/-- The unique stabilizer-free virtual element solution $u_h \in V_h$ of `\eqref{f-e}`. -/
noncomputable def sfVemSolution {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) : vemInterpSpace hmesh k :=
  (existsUnique_sfVemSolution hmesh k f).choose

/-- Defining variational equation `\eqref{f-e}` satisfied by `sfVemSolution`. -/
theorem sfVemSolution_spec {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (v_h : vemInterpSpace hmesh k) :
    pressureGradInner (isConformingMesh_globalHctMesh hmesh) k
        (sfVemSolution hmesh k f).1.1 v_h.1.1 =
      ⟪f, globalHctZeroToL2 hmesh k v_h.1⟫ :=
  (existsUnique_sfVemSolution hmesh k f).choose_spec.1 v_h

attribute [local irreducible] sfVemSolution

/-- Equivalent test-function formulation of `\eqref{f-e}` over all $\tilde{v} \in \tilde{V}_h$
with $v_h = \Pi_h^\nabla \tilde{v}$. -/
theorem sfVemSolution_spec_vem {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (v_tilde : globalVemSpace hmesh k) :
    pressureGradInner (isConformingMesh_globalHctMesh hmesh) k
        (sfVemSolution hmesh k f).1.1 (globalHctGradInterp hmesh k v_tilde).1 =
      ⟪f, globalHctZeroToL2 hmesh k (globalHctGradInterp hmesh k v_tilde)⟫ :=
  sfVemSolution_spec hmesh k f
    ⟨globalHctGradInterp hmesh k v_tilde,
      (mem_vemInterpSpace_iff (hmesh := hmesh) (k := k)).mpr ⟨v_tilde, rfl⟩⟩

private noncomputable def hctForm {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (u v : globalHctZeroSpace hmesh k) : ℝ :=
  pressureGradInner (isConformingMesh_globalHctMesh hmesh) k u.1 v.1

/-- **Lemma 2.2 ($\tilde{V}_h$ formulation of `\eqref{f-e}`)**: for every $f \in L^2(\Omega)$ and
$k \in \mathbb{N}$, there exists a unique $\tilde{u} \in \tilde{V}_h$ whose HCT projection
$u_h = \Pi_h^\nabla \tilde{u}$ satisfies $(\nabla u_h, \nabla \Pi_h^\nabla \tilde{v})_h =
(f, \Pi_h^\nabla \tilde{v})$ for all $\tilde{v} \in \tilde{V}_h$. -/
theorem existsUnique_sfVemTildeSolution {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    ∃! u_tilde : globalVemSpace hmesh k, ∀ v_tilde : globalVemSpace hmesh k,
      pressureGradInner (isConformingMesh_globalHctMesh hmesh) k
        (globalHctGradInterp hmesh k u_tilde).1 (globalHctGradInterp hmesh k v_tilde).1 =
        ⟪f, globalHctZeroToL2 hmesh k (globalHctGradInterp hmesh k v_tilde)⟫ := by
  let u_tilde := (globalHctGradInterpEquiv hmesh k).symm (sfVemSolution hmesh k f)
  have hu_eq : globalHctGradInterp hmesh k u_tilde = (sfVemSolution hmesh k f).1 :=
    (coe_globalHctGradInterpEquiv_apply hmesh k u_tilde).symm.trans
      (congrArg Subtype.val ((globalHctGradInterpEquiv hmesh k).apply_symm_apply _))
  refine ⟨u_tilde, fun v_tilde ↦ ?_, fun w_tilde hw ↦ ?_⟩
  · exact (congrArg (fun z ↦ hctForm hmesh k z (globalHctGradInterp hmesh k v_tilde)) hu_eq).trans
      (sfVemSolution_spec_vem hmesh k f v_tilde)
  · have hw_eq : globalHctGradInterpEquiv hmesh k w_tilde = sfVemSolution hmesh k f := by
      refine (existsUnique_sfVemSolution hmesh k f).unique (fun v_h ↦ ?_)
        (sfVemSolution_spec hmesh k f)
      let v_tilde := (globalHctGradInterpEquiv hmesh k).symm v_h
      have hv_eq : (v_h : globalHctZeroSpace hmesh k) = globalHctGradInterp hmesh k v_tilde :=
        (congrArg Subtype.val ((globalHctGradInterpEquiv hmesh k).apply_symm_apply v_h)).symm.trans
          (coe_globalHctGradInterpEquiv_apply hmesh k v_tilde)
      have hw_coe : ((globalHctGradInterpEquiv hmesh k w_tilde : vemInterpSpace hmesh k) :
          globalHctZeroSpace hmesh k) = globalHctGradInterp hmesh k w_tilde :=
        coe_globalHctGradInterpEquiv_apply hmesh k w_tilde
      have h1 : hctForm hmesh k (globalHctGradInterpEquiv hmesh k w_tilde).1 v_h.1 =
          hctForm hmesh k (globalHctGradInterp hmesh k w_tilde)
            (globalHctGradInterp hmesh k v_tilde) :=
        congrArg₂ (hctForm hmesh k) hw_coe hv_eq
      have h2 : ⟪f, globalHctZeroToL2 hmesh k (globalHctGradInterp hmesh k v_tilde)⟫ =
          ⟪f, globalHctZeroToL2 hmesh k v_h.1⟫ :=
        congrArg (fun z ↦ ⟪f, globalHctZeroToL2 hmesh k z⟫) hv_eq.symm
      exact h1.trans ((hw v_tilde).trans h2)
    exact (globalHctGradInterpEquiv hmesh k).injective <|
      hw_eq.trans ((globalHctGradInterpEquiv hmesh k).apply_symm_apply _).symm

/-- The unique virtual element preimage $\tilde{u} \in \tilde{V}_h$ solving `\eqref{f-e}` with
$\Pi_h^\nabla \tilde{u} = u_h$. -/
noncomputable def sfVemTildeSolution {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) : globalVemSpace hmesh k :=
  (existsUnique_sfVemTildeSolution hmesh k f).choose

theorem sfVemTildeSolution_spec {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) (v_tilde : globalVemSpace hmesh k) :
    pressureGradInner (isConformingMesh_globalHctMesh hmesh) k
      (globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f)).1
      (globalHctGradInterp hmesh k v_tilde).1 =
      ⟪f, globalHctZeroToL2 hmesh k (globalHctGradInterp hmesh k v_tilde)⟫ :=
  (existsUnique_sfVemTildeSolution hmesh k f).choose_spec.1 v_tilde

attribute [local irreducible] sfVemTildeSolution

theorem globalHctGradInterp_sfVemTildeSolution {Ω : Set Vec2} {mesh : Finset Tri2} {σ Q : ℝ}
    (hmesh : IsConformingMesh Ω mesh σ Q) (k : ℕ)
    (f : Lp ℝ 2 (volume.restrict Ω)) :
    globalHctGradInterp hmesh k (sfVemTildeSolution hmesh k f) = (sfVemSolution hmesh k f).1 := by
  let u_tilde := (globalHctGradInterpEquiv hmesh k).symm (sfVemSolution hmesh k f)
  have hu_eq : globalHctGradInterp hmesh k u_tilde = (sfVemSolution hmesh k f).1 :=
    (coe_globalHctGradInterpEquiv_apply hmesh k u_tilde).symm.trans
      (congrArg Subtype.val ((globalHctGradInterpEquiv hmesh k).apply_symm_apply _))
  have huniq : sfVemTildeSolution hmesh k f = u_tilde :=
    (existsUnique_sfVemTildeSolution hmesh k f).unique
      (sfVemTildeSolution_spec hmesh k f)
      (fun v_tilde ↦
        (congrArg (fun z ↦ hctForm hmesh k z (globalHctGradInterp hmesh k v_tilde)) hu_eq).trans
          (sfVemSolution_spec_vem hmesh k f v_tilde))
  exact (congrArg (globalHctGradInterp hmesh k) huniq).trans hu_eq

end WellPosednessEquation

end Papers.arxiv_2309_09660

end
