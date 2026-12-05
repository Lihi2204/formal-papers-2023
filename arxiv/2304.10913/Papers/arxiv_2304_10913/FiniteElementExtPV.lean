module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10913.FiniteElementExtPVDefs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Compact

/-!
# Extended 4-Field Finite Element Potential Vorticity Identities

Formalization of the Section 3 (line 546) extension of `\label{mainFEPV}`–`\label{mainFEPV2}`
and the weak-to-strong equivalence (lines 543–546) to 4-field systems `(x, y, u, v)` (`pot_ext`,
e.g. Salmon's shallow water Lagrangian `\label{eq:6.1}` and Hydon's semi-geostrophic Lagrangian
`\label{eq:7.1}`) from Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for
variational shallow water systems* (`arXiv:2304.10913v2`, `PotVortPrePr-FEMv2.tex`), proved
unconditionally under standard Lean axioms:

1. **4-Field Space-Time Finite Element Identity (`fe_ext_relabelling_pv_identity`)**:
   On any conforming 2D simplicial mesh and time slab `[t_n, t_{n+1}]`, assuming `L_ext` is locally
   `C^2` on the jet image of `[t_n, t_{n+1}] × T.closedInterior`, the sum of the 4-field
   Euler–Lagrange residual integral, momentum slab jump, and oriented facet jump of `L_ext - Δ L_Δ`
   vanishes identically.
2. **4-Field Continuum Limit (`fe_ext_relabelling_pv_continuum_limit`)**:
   Dividing by `t_{n+1} - t_n` and taking `t_{n+1} → t_n⁺` on a tube neighborhood yields the
   semi-discrete 4-field FE potential vorticity identity at `t_n`.
3. **4-Field Weak-to-Strong Equivalence (`fe_ext_relabelling_pv_weak_iff_strong`)**:
   On strong 4-field Euler–Lagrange solutions with zero facet jumps, testing against compactly
   supported smooth `φ` on `interior T.closedInterior` is equivalent to `potvortsmoothoneSGPOT`
   holding everywhere on `interior T.closedInterior`.

## Main declarations

* `Papers.arxiv_2304_10913.fe_ext_relabelling_pv_identity`
* `Papers.arxiv_2304_10913.fe_ext_relabelling_pv_continuum_limit`
* `Papers.arxiv_2304_10913.fe_ext_relabelling_pv_weak_iff_strong`

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Section 3, line 546 (extending `\label{mainFEPV}`, and weak↔strong
    equivalence to 4-field systems): `fe_ext_relabelling_pv_identity`,
    `fe_ext_relabelling_pv_continuum_limit`, `fe_ext_relabelling_pv_weak_iff_strong`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace Topology

/-! ### 1. Local Facet, Continuity, and Divergence Helpers -/

section ExtendedHelpers

private lemma simplexFace_subset_closedInterior
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (i : Fin 3) :
    FiniteElement.simplexFace T i ⊆ T.closedInterior := fun _ hz ↦
  (FiniteElement.isCompact_closedInterior T).isClosed.frontier_subset
    (FiniteElement.frontier_closedInterior_eq_iUnion_simplexFace T ▸ Set.mem_iUnion_of_mem i hz)

private lemma embed2DT_cont_uncurry :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT p.2 p.1) := by
  simp_rw [embed2DT_def]
  exact ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd).prodMk
    (((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
      continuous_snd).prodMk continuous_fst)

private lemma embed2DT_cont_space (t : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ embed2DT z t) :=
  embed2DT_cont_uncurry.comp (continuous_const.prodMk continuous_id)

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {A : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_facet_orientedFacetJump_eq_on
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {H : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ} (t : ℝ)
    (hH : ∀ T ∈ mesh, ContinuousOn (fun z ↦ H T (embed2DT z t)) T.closedInterior)
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v) :
    ∑ T ∈ mesh, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh H T i z t *
            ⟪v z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] =
      ∑ T ∈ mesh, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          H T (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] := by
  have hint_face : ∀ S R, R ∈ mesh → ∀ (i : Fin 3) (n : EuclideanSpace ℝ (Fin 2)),
      FiniteElement.simplexFace S i ⊆ R.closedInterior →
      IntegrableOn (fun z ↦ H R (embed2DT z t) * ⟪v z, n⟫)
        (FiniteElement.simplexFace S i) μHE[1] := fun S R hR i n hsub ↦ by
    let μ₀ := (μHE[1]).restrict (FiniteElement.simplexFace S i)
    have : IsFiniteMeasure μ₀ :=
      ⟨by simp [μ₀, FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top S i]⟩
    have hc : ContinuousOn (fun z ↦ H R (embed2DT z t) * ⟪v z, n⟫)
        (FiniteElement.simplexFace S i) :=
      ((hH R hR).mono hsub).mul (hv.inner continuous_const).continuousOn
    have h := hc.integrableOn_compact (μ := μ₀) (FiniteElement.isCompact_simplexFace S i)
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h
  rw [FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
        (fun p ↦ ∫ z in FiniteElement.simplexFace p.1 p.2,
          orientedFacetJump hmesh H p.1 p.2 z t *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]),
      FiniteElement.sum_mesh_facets_eq_boundary_add_interior Ω mesh
        (fun p ↦ ∫ z in FiniteElement.simplexFace p.1 p.2,
          H p.1 (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1])]
  congr 1
  · refine Finset.sum_congr rfl fun p hp ↦
      setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ by
        simp [orientedFacetJump_def, Finset.disjoint_left.mp
          (FiniteElement.disjoint_boundaryMeshFacets_interiorMeshFacets Ω mesh) hp]
  · set S := ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
      ∫ z in FiniteElement.simplexFace p.1 p.2,
        H p.1 (embed2DT z t) * ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]
    have hsplit : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
        ∫ z in FiniteElement.simplexFace p.1 p.2,
          orientedFacetJump hmesh H p.1 p.2 z t *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1] =
        (S - ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
          ∫ z in FiniteElement.simplexFace p.1 p.2,
            H (hmesh.interiorPartner p).1 (embed2DT z t) *
              ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1]) / 2 := by
      rw [sub_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hq1 : (hmesh.interiorPartner p).1 ∈ mesh :=
        (FiniteElement.mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1
      have hsub1 := simplexFace_subset_closedInterior p.1 p.2
      have hsub2 : FiniteElement.simplexFace p.1 p.2 ⊆ (hmesh.interiorPartner p).1.closedInterior :=
        (hmesh.interiorPartner_spec hp).2.1 ▸
          simplexFace_subset_closedInterior (hmesh.interiorPartner p).1 (hmesh.interiorPartner p).2
      rw [← integral_div, ← integral_div, ← integral_sub
        ((hint_face p.1 p.1 (FiniteElement.mem_interiorMeshFacets_iff.mp hp).1 p.2 _
          hsub1).div_const 2)
        ((hint_face p.1 (hmesh.interiorPartner p).1 hq1 p.2 _ hsub2).div_const 2)]
      refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ ?_
      simp only [orientedFacetJump_def, hp, ↓reduceIte]; ring
    have hbij : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
        ∫ z in FiniteElement.simplexFace p.1 p.2,
          H (hmesh.interiorPartner p).1 (embed2DT z t) *
            ⟪v z, FiniteElement.simplexOutwardNormal p.1 p.2⟫ ∂μHE[1] = -S := by
      have hinv : ∑ p ∈ FiniteElement.interiorMeshFacets Ω mesh,
          ∫ z in FiniteElement.simplexFace (hmesh.interiorPartner p).1
              (hmesh.interiorPartner p).2,
            H (hmesh.interiorPartner p).1 (embed2DT z t) *
              ⟪v z, FiniteElement.simplexOutwardNormal (hmesh.interiorPartner p).1
                (hmesh.interiorPartner p).2⟫ ∂μHE[1] = S :=
        Finset.sum_nbij hmesh.interiorPartner (fun _ hp ↦ (hmesh.interiorPartner_spec hp).1)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ by
            have := congrArg hmesh.interiorPartner heq
            rwa [hmesh.interiorPartner_interiorPartner hp₁,
              hmesh.interiorPartner_interiorPartner hp₂] at this)
          (fun q hq ↦ ⟨hmesh.interiorPartner q, (hmesh.interiorPartner_spec hq).1,
            hmesh.interiorPartner_interiorPartner hq⟩) fun _ _ ↦ rfl
      rw [← hinv, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      obtain ⟨_, hface, hnorm⟩ := hmesh.interiorPartner_spec hp
      rw [← hface, hnorm, ← integral_neg]
      exact setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace p.1 p.2) fun z _ ↦ by
        simp [inner_neg_right]
    rw [hsplit, hbij]; ring

private lemma contOn_extHamDensity_prod
    {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ}
    {s : Set ℝ} {K R : Set (EuclideanSpace ℝ (Fin 2))} (hKR : K ⊆ R)
    (hL : ∀ t ∈ s, ∀ z ∈ R, ContDiffAt ℝ 2 L_ext (extRedJet x y u v (embed2DT z t)))
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ extHamDensity L_ext x y u v (embed2DT p.2 p.1))
      (s ×ˢ K) := fun ⟨t, z⟩ ⟨ht, hz⟩ ↦
  (ContinuousAt.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT p.2 p.1)
    (contDiffAt_extHamDensity (n := 1) (hL t ht z (hKR hz)) hx.contDiffAt hy.contDiffAt
      hu.contDiffAt hv.contDiffAt).continuousAt
    (embed2DT_cont_uncurry.continuousAt (x := (t, z)))).continuousWithinAt

private lemma contOn_facetJump_sum
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_ext : ExtRedLagSpace → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} {s : Set ℝ} (hs : IsCompact s)
    (hL : ∀ S ∈ mesh, ∀ t ∈ s, ∀ z ∈ S.closedInterior,
      ContDiffAt ℝ 2 L_ext (extRedJet (X S) (Y S) (U S) (V S) (embed2DT z t)))
    (hX : ∀ S ∈ mesh, ContDiff ℝ 2 (X S)) (hY : ∀ S ∈ mesh, ContDiff ℝ 2 (Y S))
    (hU : ∀ S ∈ mesh, ContDiff ℝ 2 (U S)) (hV : ∀ S ∈ mesh, ContDiff ℝ 2 (V S))
    (hφ : ContDiff ℝ 2 φ) {T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2} (hT : T ∈ mesh) :
    ContinuousOn (fun t ↦ ∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
      orientedFacetJump hmesh (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
        ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) s := by
  have htan_cont := continuous_relabellingTangent2D hφ
  refine continuousOn_finset_sum Finset.univ fun i _ ↦ ?_
  have : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace T i)) :=
    ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
  refine continuousOn_setIntegral_compact (g := fun t z ↦
    orientedFacetJump hmesh (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
      ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫)
    hs (FiniteElement.isCompact_simplexFace T i) ?_
  have hcT := contOn_extHamDensity_prod (simplexFace_subset_closedInterior T i) (hL T hT)
    (hX T hT) (hY T hT) (hU T hT) (hV T hT)
  have hdot : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      ⟪relabellingTangent2D φ p.2, FiniteElement.simplexOutwardNormal T i⟫) :=
    (htan_cont.comp continuous_snd).inner continuous_const
  by_cases hp : (T, i) ∈ FiniteElement.interiorMeshFacets Ω mesh
  · have hq1 : (hmesh.interiorPartner (T, i)).1 ∈ mesh :=
      (FiniteElement.mem_interiorMeshFacets_iff.mp (hmesh.interiorPartner_spec hp).1).1
    have hsub2 : FiniteElement.simplexFace T i ⊆ (hmesh.interiorPartner (T, i)).1.closedInterior :=
      (hmesh.interiorPartner_spec hp).2.1 ▸
        simplexFace_subset_closedInterior (hmesh.interiorPartner (T, i)).1
          (hmesh.interiorPartner (T, i)).2
    have hcP := contOn_extHamDensity_prod hsub2 (hL _ hq1)
      (hX _ hq1) (hY _ hq1) (hU _ hq1) (hV _ hq1)
    simp_rw [orientedFacetJump_def, hp, ite_true]
    exact ((hcT.sub hcP).div_const 2).mul hdot.continuousOn
  · simp_rw [orientedFacetJump_def, hp, ite_false]
    exact hcT.mul hdot.continuousOn

private lemma setIntegral_simplex_extHam_div
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} (t : ℝ)
    (hL : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 2 L_ext (extRedJet x y u v (embed2DT z t)))
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hφ : ContDiff ℝ 2 φ) :
    ∫ z in T.closedInterior,
        (pdA (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1))
          (embed2DT z t) -
         pdB (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1))
          (embed2DT z t)) =
      ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          extHamDensity L_ext x y u v (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1] := by
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hFA_at : ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1
        (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t) := fun z hz ↦
    ((contDiffAt_extHamDensity (n := 1) (hL z hz) hx.contDiffAt hy.contDiffAt hu.contDiffAt
      hv.contDiffAt).of_le (by norm_num)).mul ((contDiff_labelPartialB hφ).comp hpAB).contDiffAt
  have hFB_at : ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1
        (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t) := fun z hz ↦
    ((contDiffAt_extHamDensity (n := 1) (hL z hz) hx.contDiffAt hy.contDiffAt hu.contDiffAt
      hv.contDiffAt).of_le (by norm_num)).mul ((contDiff_labelPartialA hφ).comp hpAB).contDiffAt
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ extHamDensity L_ext x y u v (embed2DT z t) * labelPartialB φ (z 0, z 1)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ extHamDensity L_ext x y u v (embed2DT z t) * labelPartialA φ (z 0, z 1)
  have hg₁_eq : g₁ = fun z ↦
      (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1)) (embed2DT z t) :=
    funext fun z ↦ by simp [g₁, embed2DT_def]
  have hg₂_eq : g₂ = fun z ↦
      (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1)) (embed2DT z t) :=
    funext fun z ↦ by simp [g₂, embed2DT_def]
  have hemb_c : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ embed2DT z t) := by
    simp_rw [embed2DT_def]
    exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
        contDiff_const)
  have hg₁_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g₁ z := fun z hz ↦ by
    rw [hg₁_eq]
    exact (hFA_at z hz).comp z hemb_c.contDiffAt
  have hg₂_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g₂ z := fun z hz ↦ by
    rw [hg₂_eq]
    exact (hFB_at z hz).comp z hemb_c.contDiffAt
  have hgg₁ := setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt T hg₁_at
    (EuclideanSpace.single 0 1)
  have hgg₂ := setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt T hg₂_at
    (EuclideanSpace.single 1 1)
  have hfd₁ : ∀ z ∈ T.closedInterior,
      fderiv ℝ g₁ z (EuclideanSpace.single 0 1) =
        pdA (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1))
          (embed2DT z t) := fun z hz ↦ by
    simpa [hg₁_eq] using
      fderiv_comp_embed2DT_single ((hFA_at z hz).differentiableAt one_ne_zero) 0
  have hfd₂ : ∀ z ∈ T.closedInterior,
      fderiv ℝ g₂ z (EuclideanSpace.single 1 1) =
        pdB (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1))
          (embed2DT z t) := fun z hz ↦ by
    simpa [hg₂_eq] using
      fderiv_comp_embed2DT_single ((hFB_at z hz).differentiableAt one_ne_zero) 1
  have hcont_fd : ∀ {F : ℝ × ℝ × ℝ → ℝ} (v : ℝ × ℝ × ℝ),
      (∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 F (embed2DT z t)) →
      ContinuousOn (fun z ↦ fderiv ℝ F (embed2DT z t) v) T.closedInterior := fun {F} v hF z hz ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
      (ContinuousAt.comp (g := fderiv ℝ F) (f := fun w ↦ embed2DT w t)
        ((hF z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
        hemb_c.continuous.continuousAt)).continuousWithinAt
  have hint₁ : IntegrableOn
      (fun z ↦ pdA (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t)) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
      (by simpa only [pdA_def] using hcont_fd (1, 0, 0) hFA_at)
  have hint₂ : IntegrableOn
      (fun z ↦ pdB (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t)) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T)
      (by simpa only [pdB_def] using hcont_fd (0, 1, 0) hFB_at)
  have hint_eq₁ : (∫ z in T.closedInterior,
      pdA (fun q ↦ extHamDensity L_ext x y u v q * labelPartialB φ (q.1, q.2.1)) (embed2DT z t)) =
      ∫ z in T.closedInterior, fderiv ℝ g₁ z (EuclideanSpace.single 0 1) :=
    setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet
      fun z hz ↦ (hfd₁ z hz).symm
  have hint_eq₂ : (∫ z in T.closedInterior,
      pdB (fun q ↦ extHamDensity L_ext x y u v q * labelPartialA φ (q.1, q.2.1)) (embed2DT z t)) =
      ∫ z in T.closedInterior, fderiv ℝ g₂ z (EuclideanSpace.single 1 1) :=
    setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet
      fun z hz ↦ (hfd₂ z hz).symm
  rw [integral_sub hint₁ hint₂, hint_eq₁, hint_eq₂, hgg₁, hgg₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hface_sub := simplexFace_subset_closedInterior T i
  have hface_int₁ : IntegrableOn g₁ (FiniteElement.simplexFace T i) μHE[1] := by
    let μ₀ := (μHE[1]).restrict (FiniteElement.simplexFace T i)
    have : IsFiniteMeasure μ₀ :=
      ⟨by simp [μ₀, FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
    have hc : ContinuousOn g₁ (FiniteElement.simplexFace T i) := fun z hz ↦
      (hg₁_at z (hface_sub hz)).continuousAt.continuousWithinAt
    have h := hc.integrableOn_compact (μ := μ₀) (FiniteElement.isCompact_simplexFace T i)
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h
  have hface_int₂ : IntegrableOn g₂ (FiniteElement.simplexFace T i) μHE[1] := by
    let μ₀ := (μHE[1]).restrict (FiniteElement.simplexFace T i)
    have : IsFiniteMeasure μ₀ :=
      ⟨by simp [μ₀, FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
    have hc : ContinuousOn g₂ (FiniteElement.simplexFace T i) := fun z hz ↦
      (hg₂_at z (hface_sub hz)).continuousAt.continuousWithinAt
    have h := hc.integrableOn_compact (μ := μ₀) (FiniteElement.isCompact_simplexFace T i)
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    (hface_int₁.const_mul _) (hface_int₂.const_mul _)]
  refine setIntegral_congr_fun (FiniteElement.measurableSet_simplexFace T i) fun z _ ↦ ?_
  simp only [g₁, g₂, EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real,
    inner_relabellingTangent2D]; ring

end ExtendedHelpers

/-! ### 2. 4-Field Space-Time Identity, Continuum Limit, and Weak↔Strong Equivalence -/

section ExtendedFEPVTheorems

/-- **Extended 4-Field Space-Time Finite Element Potential Vorticity Identity**
(Section 3, line 546, extending `\label{mainFEPV}`): on any 2D conforming simplicial mesh and
time slab `[t_n, t_{n+1}]`, assuming `L_ext` is `C^2` along the image of `[t_n, t_{n+1}] × T`
for every `T ∈ mesh`, the sum of the 4-field Euler–Lagrange residual integral, temporal slab
momentum jump, and oriented facet jump integral of `L_ext - Δ ∂L_ext/∂Δ` vanishes identically. -/
theorem fe_ext_relabelling_pv_identity
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_ext : ExtRedLagSpace → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} {t_n t_np1 : ℝ}
    (hL : ∀ T ∈ mesh, ∀ t ∈ Set.uIcc t_n t_np1, ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 2 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t)))
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hU : ∀ T ∈ mesh, ContDiff ℝ 2 (U T)) (hV : ∀ T ∈ mesh, ContDiff ℝ 2 (V T))
    (hφ : ContDiff ℝ 2 φ) :
    ∑ T ∈ mesh,
      ((∫ t in t_n..t_np1, ∫ z in T.closedInterior,
          feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) +
       ((∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_np1)) -
        (∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_n))) +
       (∫ t in t_n..t_np1, ∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 := by
  have hpAB : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ (q.1, q.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have htan_cont := continuous_relabellingTangent2D hφ
  have hfacet_swap :
      ∑ T ∈ mesh, (∫ t in t_n..t_np1, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh
              (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) =
      ∑ T ∈ mesh, (∫ t in t_n..t_np1, ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          extHamDensity L_ext (X T) (Y T) (U T) (V T) (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) := by
    have hcont_jump : ∀ T ∈ mesh, IntervalIntegrable (fun t ↦ ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh
              (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1])
        volume t_n t_np1 := fun T hT ↦
      (contOn_facetJump_sum hmesh isCompact_uIcc hL hX hY hU hV hφ hT).intervalIntegrable
    have hcont_elem : ∀ T ∈ mesh, IntervalIntegrable (fun t ↦ ∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          extHamDensity L_ext (X T) (Y T) (U T) (V T) (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1])
        volume t_n t_np1 := fun T hT ↦ by
      refine (continuousOn_finset_sum Finset.univ fun i _ ↦ ?_).intervalIntegrable
      have : IsFiniteMeasure ((μHE[1]).restrict (FiniteElement.simplexFace T i)) :=
        ⟨by simp [FiniteElement.euclideanHausdorffMeasure_simplexFace_lt_top T i]⟩
      refine continuousOn_setIntegral_compact (g := fun t z ↦
        extHamDensity L_ext (X T) (Y T) (U T) (V T) (embed2DT z t) *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫)
        isCompact_uIcc (FiniteElement.isCompact_simplexFace T i) ?_
      exact (contOn_extHamDensity_prod (simplexFace_subset_closedInterior T i) (hL T hT)
        (hX T hT) (hY T hT) (hU T hT) (hV T hT)).mul
        ((htan_cont.comp continuous_snd).inner continuous_const).continuousOn
    rw [← intervalIntegral_finset_sum mesh hcont_jump,
      ← intervalIntegral_finset_sum mesh hcont_elem]
    exact intervalIntegral.integral_congr fun t ht ↦
      sum_facet_orientedFacetJump_eq_on hmesh t
        (fun S hS z hz ↦ (ContinuousAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t)
          (contDiffAt_extHamDensity (n := 1) (hL S hS t ht z hz)
            (hX S hS).contDiffAt (hY S hS).contDiffAt (hU S hS).contDiffAt
            (hV S hS).contDiffAt).continuousAt
          ((embed2DT_cont_space t).continuousAt (x := z))).continuousWithinAt)
        htan_cont
  simp only [Finset.sum_add_distrib]
  rw [hfacet_swap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
    ⟨by simp [(FiniteElement.isCompact_closedInterior T).measure_lt_top]⟩
  let M : ℝ × ℝ × ℝ → ℝ := feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ
  have hM_at : ∀ t ∈ Set.uIcc t_n t_np1, ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1 M (embed2DT z t) := fun t ht z hz ↦ by
    simpa only [Nat.cast_one] using contDiffAt_feExtPVMomentumIntegrand (n := 1) (hL T hT t ht z hz)
      (hX T hT).contDiffAt (hY T hT).contDiffAt (hU T hT).contDiffAt (hV T hT).contDiffAt
      hφ.contDiffAt
  have hM_pdT_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      pdT M (embed2DT p.2 p.1)) (Set.uIcc t_n t_np1 ×ˢ T.closedInterior) := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    rw [show (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ pdT M (embed2DT p.2 p.1)) =
        fun p ↦ fderiv ℝ M (embed2DT p.2 p.1) (0, 0, 1) from funext fun p ↦ pdT_def M _]
    exact ((ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
      (ContinuousAt.comp (g := fderiv ℝ M) (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          embed2DT p.2 p.1)
        ((hM_at t ht z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
        (embed2DT_cont_uncurry.continuousAt (x := (t, z))))).continuousWithinAt
  have hM_sub : (∫ z in T.closedInterior, M (embed2DT z t_np1)) -
      (∫ z in T.closedInterior, M (embed2DT z t_n)) =
      ∫ t in t_n..t_np1, ∫ z in T.closedInterior, pdT M (embed2DT z t) := by
    have hM_int : ∀ t ∈ Set.uIcc t_n t_np1,
        IntegrableOn (fun z ↦ M (embed2DT z t)) T.closedInterior volume := fun t ht ↦
      ContinuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T) fun z hz ↦
        (ContinuousAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t)
          (hM_at t ht z hz).continuousAt
          ((embed2DT_cont_space t).continuousAt (x := z))).continuousWithinAt
    rw [← integral_sub (hM_int t_np1 Set.right_mem_uIcc) (hM_int t_n Set.left_mem_uIcc)]
    have hftc : ∀ z ∈ T.closedInterior,
        M (embed2DT z t_np1) - M (embed2DT z t_n) =
          ∫ t in t_n..t_np1, pdT M (embed2DT z t) := fun z hz ↦ by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ M (embed2DT z s))
        (f' := fun t ↦ pdT M (embed2DT z t)) ?_ ?_).symm
      · exact fun t ht ↦ hasDerivAt_comp_embed2DT ((hM_at t ht z hz).differentiableAt one_ne_zero)
      · exact (hM_pdT_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, hz⟩).intervalIntegrable
    rw [setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet hftc]
    have hprod_int : Integrable (Function.uncurry fun t z ↦ pdT M (embed2DT z t))
        ((volume.restrict (uIoc t_n t_np1)).prod (volume.restrict T.closedInterior)) := by
      have hio : IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ pdT M (embed2DT p.2 p.1))
          (uIoc t_n t_np1 ×ˢ T.closedInterior) (volume.prod volume) :=
        (hM_pdT_cont.integrableOn_compact
          (isCompact_uIcc.prod (FiniteElement.isCompact_closedInterior T))).mono_set
          (Set.prod_mono uIoc_subset_uIcc Subset.rfl)
      rwa [IntegrableOn, ← Measure.prod_restrict] at hio
    exact (MeasureTheory.intervalIntegral_integral_swap hprod_int).symm
  have hfac_div : ∀ t ∈ Set.uIcc t_n t_np1,
      (∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
          extHamDensity L_ext (X T) (Y T) (U T) (V T) (embed2DT z t) *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) =
      ∫ z in T.closedInterior,
        (pdA (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
            labelPartialB φ (q.1, q.2.1)) (embed2DT z t) -
         pdB (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
            labelPartialA φ (q.1, q.2.1)) (embed2DT z t)) := fun t ht ↦
    (setIntegral_simplex_extHam_div T t (hL T hT t ht) (hX T hT) (hY T hT) (hU T hT)
      (hV T hT) hφ).symm
  rw [hM_sub, intervalIntegral.integral_congr hfac_div]
  have hgRes_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT p.2 p.1))
      (Set.uIcc t_n t_np1 ×ˢ T.closedInterior) := fun ⟨t, z⟩ ⟨ht, hz⟩ ↦
    (ContinuousAt.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT p.2 p.1)
      (continuousAt_feExtPVResidualIntegrand (hL T hT t ht z hz) (hX T hT) (hY T hT)
        (hU T hT) (hV T hT) hφ)
      (embed2DT_cont_uncurry.continuousAt (x := (t, z)))).continuousWithinAt
  have hFA_at : ∀ t ∈ Set.uIcc t_n t_np1, ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1
        (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q * labelPartialB φ (q.1, q.2.1))
        (embed2DT z t) := fun t ht z hz ↦
    ((contDiffAt_extHamDensity (n := 1) (hL T hT t ht z hz) (hX T hT).contDiffAt
      (hY T hT).contDiffAt (hU T hT).contDiffAt (hV T hT).contDiffAt).of_le
      (by norm_num)).mul ((contDiff_labelPartialB hφ).comp hpAB).contDiffAt
  have hFB_at : ∀ t ∈ Set.uIcc t_n t_np1, ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1
        (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q * labelPartialA φ (q.1, q.2.1))
        (embed2DT z t) := fun t ht z hz ↦
    ((contDiffAt_extHamDensity (n := 1) (hL T hT t ht z hz) (hX T hT).contDiffAt
      (hY T hT).contDiffAt (hU T hT).contDiffAt (hV T hT).contDiffAt).of_le
      (by norm_num)).mul ((contDiff_labelPartialA hφ).comp hpAB).contDiffAt
  have hgFac_c : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      pdA (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialB φ (q.1, q.2.1)) (embed2DT p.2 p.1) -
      pdB (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialA φ (q.1, q.2.1)) (embed2DT p.2 p.1))
      (Set.uIcc t_n t_np1 ×ˢ T.closedInterior) := fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ by
    have h1 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialB φ (q.1, q.2.1)) (embed2DT p.2 p.1) (1, 0, 0)) (t, z) :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0, 0)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fderiv ℝ _) (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            embed2DT p.2 p.1)
          ((hFA_at t ht z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
          (embed2DT_cont_uncurry.continuousAt (x := (t, z))))
    have h2 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialA φ (q.1, q.2.1)) (embed2DT p.2 p.1) (0, 1, 0)) (t, z) :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).continuous.continuousAt.comp
        (ContinuousAt.comp (g := fderiv ℝ _) (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            embed2DT p.2 p.1)
          ((hFB_at t ht z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
          (embed2DT_cont_uncurry.continuousAt (x := (t, z))))
    have h12 : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        fderiv ℝ (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialB φ (q.1, q.2.1)) (embed2DT p.2 p.1) (1, 0, 0) -
        fderiv ℝ (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialA φ (q.1, q.2.1)) (embed2DT p.2 p.1) (0, 1, 0)) (t, z) := h1.sub h2
    simpa only [pdA_def, pdB_def] using h12.continuousWithinAt
  have hi1 := (continuousOn_setIntegral_compact (μ := volume) (g := fun t z ↦
    feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) isCompact_uIcc
    (FiniteElement.isCompact_closedInterior T) hgRes_c).intervalIntegrable (μ := volume)
  have hi2 := (continuousOn_setIntegral_compact (μ := volume) (g := fun t z ↦ pdT M (embed2DT z t))
    isCompact_uIcc (FiniteElement.isCompact_closedInterior T) hM_pdT_cont).intervalIntegrable
    (μ := volume)
  have hi3 := (continuousOn_setIntegral_compact (μ := volume) (g := fun t z ↦
    pdA (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
        labelPartialB φ (q.1, q.2.1)) (embed2DT z t) -
    pdB (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
        labelPartialA φ (q.1, q.2.1)) (embed2DT z t)) isCompact_uIcc
    (FiniteElement.isCompact_closedInterior T) hgFac_c).intervalIntegrable (μ := volume)
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_add (hi1.add hi2) hi3]
  refine (intervalIntegral.integral_congr fun t ht ↦ ?_).trans intervalIntegral.integral_zero
  have hz1 : IntegrableOn (fun z ↦
      feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t))
      T.closedInterior volume :=
    (hgRes_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hz ↦ ⟨ht, hz⟩).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hz2 : IntegrableOn (fun z ↦ pdT M (embed2DT z t)) T.closedInterior volume :=
    (hM_pdT_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hz ↦ ⟨ht, hz⟩).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hz3 : IntegrableOn (fun z ↦
      pdA (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialB φ (q.1, q.2.1)) (embed2DT z t) -
      pdB (fun q ↦ extHamDensity L_ext (X T) (Y T) (U T) (V T) q *
          labelPartialA φ (q.1, q.2.1)) (embed2DT z t)) T.closedInterior volume :=
    (hgFac_c.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ hz ↦ ⟨ht, hz⟩).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hz12 : IntegrableOn (fun z ↦
      feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t) +
      pdT M (embed2DT z t)) T.closedInterior volume := hz1.add hz2
  rw [← integral_add hz1 hz2, ← integral_add hz12 hz3]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦
    relabelling_ext_noether_pointwise (hL T hT t ht z hz) (hX T hT).contDiffAt
      (hY T hT).contDiffAt (hU T hT).contDiffAt (hV T hT).contDiffAt hφ

/-- **Extended 4-Field Semi-Discrete Finite Element Potential Vorticity Identity**
(Section 3, line 546, extending `\label{mainFEPV2}`): dividing
`fe_ext_relabelling_pv_identity` by `t_{n+1} - t_n` and taking `t_{n+1} → t_n⁺` on a compact
tube neighborhood yields the semi-discrete 4-field FE potential vorticity identity at time `t_n`.
-/
theorem fe_ext_relabelling_pv_continuum_limit
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_ext : ExtRedLagSpace → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    {φ : ℝ × ℝ → ℝ} (t_n : ℝ)
    (hL : ∀ T ∈ mesh, ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 2 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t_n)))
    (hX : ∀ T ∈ mesh, ContDiff ℝ 2 (X T)) (hY : ∀ T ∈ mesh, ContDiff ℝ 2 (Y T))
    (hU : ∀ T ∈ mesh, ContDiff ℝ 2 (U T)) (hV : ∀ T ∈ mesh, ContDiff ℝ 2 (V T))
    (hφ : ContDiff ℝ 2 φ) :
    ∑ T ∈ mesh,
      ((∫ z in T.closedInterior,
          feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1])) = 0 := by
  by_cases hne : mesh.Nonempty
  · have hopen_L : IsOpen {q : ExtRedLagSpace | ContDiffAt ℝ 2 L_ext q} :=
      isOpen_iff_mem_nhds.mpr fun q (hq : ContDiffAt ℝ 2 L_ext q) ↦ hq.eventually (by decide)
    have hex_δ : ∀ T, ∃ δ : ℝ, 0 < δ ∧ (T ∈ mesh → ∀ t ∈ Metric.ball t_n δ,
        ∀ z ∈ T.closedInterior,
        ContDiffAt ℝ 2 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t))) := fun T ↦ by
      by_cases hT : T ∈ mesh
      · let jet : ℝ × EuclideanSpace ℝ (Fin 2) → ExtRedLagSpace :=
          fun p ↦ extRedJet (X T) (Y T) (U T) (V T) (embed2DT p.2 p.1)
        have hjet_c : Continuous jet := continuous_iff_continuousAt.mpr fun p ↦
          ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT q.2 q.1)
            (contDiffAt_extRedJet (n := 1) (hX T hT).contDiffAt (hY T hT).contDiffAt
              (hU T hT).contDiffAt (hV T hT).contDiffAt).continuousAt
            (embed2DT_cont_uncurry.continuousAt (x := p))
        have hsub : ({t_n} : Set ℝ) ×ˢ T.closedInterior ⊆
            jet ⁻¹' {q : ExtRedLagSpace | ContDiffAt ℝ 2 L_ext q} := by
          intro ⟨t, z⟩ ⟨ht, hz⟩
          dsimp only at ht hz
          rw [Set.mem_singleton_iff.mp ht]
          exact hL T hT z hz
        obtain ⟨u, v, hu_open, _, ht_u, hTv, huv⟩ := generalized_tube_lemma isCompact_singleton
          (FiniteElement.isCompact_closedInterior T) (hopen_L.preimage hjet_c) hsub
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hu_open t_n (ht_u rfl)
        exact ⟨δ, hδ_pos, fun _ t ht z hz ↦ by
          have hmem : (t, z) ∈ u ×ˢ v := ⟨hball ht, hTv hz⟩
          have h := huv hmem
          dsimp only [jet] at h
          exact h⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hT⟩
    choose δ_fn hδ_pos hδ_spec using hex_δ
    let δ : ℝ := mesh.inf' hne δ_fn
    have hδ0 : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun T _ ↦ hδ_pos T
    have hslab_L : ∀ T ∈ mesh, ∀ t ∈ Set.Icc t_n (t_n + δ / 2), ∀ z ∈ T.closedInterior,
        ContDiffAt ℝ 2 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t)) :=
      fun T hT t ht z hz ↦ by
        refine hδ_spec T hT t ?_ z hz
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2, Finset.inf'_le δ_fn hT]
    let R : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
      fun T t ↦ ∫ z in T.closedInterior,
        feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)
    let M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
      fun T t ↦ ∫ z in T.closedInterior,
        feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)
    let F : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ → ℝ :=
      fun T t ↦ ∑ i : Fin 3, ∫ z in FiniteElement.simplexFace T i,
        orientedFacetJump hmesh
            (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t *
          ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]
    have hR_cont : ∀ T ∈ mesh, ContinuousOn (R T) (Set.Icc t_n (t_n + δ / 2)) := fun T hT ↦ by
      have : IsFiniteMeasure (volume.restrict T.closedInterior) :=
        ⟨by simp [(FiniteElement.isCompact_closedInterior T).measure_lt_top]⟩
      refine continuousOn_setIntegral_compact (g := fun t z ↦
        feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t))
        isCompact_Icc (FiniteElement.isCompact_closedInterior T) fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ ?_
      exact (ContinuousAt.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT p.2 p.1)
        (continuousAt_feExtPVResidualIntegrand (hslab_L T hT t ht z hz) (hX T hT)
          (hY T hT) (hU T hT) (hV T hT) hφ)
        (embed2DT_cont_uncurry.continuousAt (x := (t, z)))).continuousWithinAt
    have hF_cont : ∀ T ∈ mesh, ContinuousOn (F T) (Set.Icc t_n (t_n + δ / 2)) :=
      fun T hT ↦ contOn_facetJump_sum hmesh isCompact_Icc hslab_L hX hY hU hV hφ hT
    have hlim_M : ∀ T ∈ mesh,
        Tendsto (fun t ↦ (t - t_n)⁻¹ * (M T t - M T t_n)) (𝓝[>] t_n) (𝓝 (deriv (M T) t_n)) :=
      fun T hT ↦ by
        have hM_at : ∀ z ∈ T.closedInterior,
            ContDiffAt ℝ 1 (feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ)
              (embed2DT z t_n) := fun z hz ↦ by
          simpa only [Nat.cast_one] using contDiffAt_feExtPVMomentumIntegrand (n := 1)
            (hL T hT z hz) (hX T hT).contDiffAt (hY T hT).contDiffAt (hU T hT).contDiffAt
            (hV T hT).contDiffAt hφ.contDiffAt
        have hd := (hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt
          (FiniteElement.isCompact_closedInterior T) hM_at).differentiableAt
        refine ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
          (nhdsWithin_mono t_n (fun _ hx ↦ ne_of_gt hx))).congr fun t ↦ ?_
        rw [slope_def_field, div_eq_inv_mul]
    have hlim_sum := tendsto_finset_sum_nhds mesh fun T hT ↦
      ((tendsto_inv_mul_intervalIntegral_of_continuousOn (half_pos hδ0) (hR_cont T hT)).add
        (hlim_M T hT)).add
        (tendsto_inv_mul_intervalIntegral_of_continuousOn (half_pos hδ0) (hF_cont T hT))
    have hev_zero : (fun t ↦ ∑ T ∈ mesh,
        (((t - t_n)⁻¹ * ∫ s in t_n..t, R T s) +
         (t - t_n)⁻¹ * (M T t - M T t_n) +
         ((t - t_n)⁻¹ * ∫ s in t_n..t, F T s))) =ᶠ[𝓝[>] t_n] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right t_n (half_pos hδ0))] with t ht
      have huIcc_sub : Set.uIcc t_n t ⊆ Set.Icc t_n (t_n + δ / 2) := by
        rw [Set.uIcc_of_le ht.1.le]
        exact Set.Icc_subset_Icc_right ht.2.le
      have hmul : (t - t_n)⁻¹ * ∑ T ∈ mesh,
          ((∫ s in t_n..t, R T s) + (M T t - M T t_n) + (∫ s in t_n..t, F T s)) = 0 := by
        rw [fe_ext_relabelling_pv_identity hmesh (t_n := t_n) (t_np1 := t)
          (fun T hT s hs z hz ↦ hslab_L T hT s (huIcc_sub hs) z hz) hX hY hU hV hφ, mul_zero]
      simp only [Finset.mul_sum, mul_add] at hmul; exact hmul
    exact tendsto_nhds_unique (hlim_sum.congr' hev_zero) tendsto_const_nhds
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private lemma setIntegral_simplex_ext_momentum_ibp
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {L_ext : ExtRedLagSpace → ℝ} {x y u v : ℝ × ℝ × ℝ → ℝ} {φ : ℝ × ℝ → ℝ} (t : ℝ)
    (hL : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 2 L_ext (extRedJet x y u v (embed2DT z t)))
    (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hφ : ContDiff ℝ 2 φ)
    (hsupp : tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆
      interior T.closedInterior) :
    ∫ z in T.closedInterior, feExtPVMomentumIntegrand L_ext x y u v φ (embed2DT z t) =
      ∫ z in T.closedInterior,
        φ (z 0, z 1) *
          (pdB (fun r ↦ pdA x r * extRedPartialXt L_ext (extRedJet x y u v r) +
            pdA y r * extRedPartialYt L_ext (extRedJet x y u v r) +
            pdA u r * extRedPartialUt L_ext (extRedJet x y u v r) +
            pdA v r * extRedPartialVt L_ext (extRedJet x y u v r)) (embed2DT z t) -
           pdA (fun r ↦ pdB x r * extRedPartialXt L_ext (extRedJet x y u v r) +
            pdB y r * extRedPartialYt L_ext (extRedJet x y u v r) +
            pdB u r * extRedPartialUt L_ext (extRedJet x y u v r) +
            pdB v r * extRedPartialVt L_ext (extRedJet x y u v r)) (embed2DT z t)) := by
  let Ma : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdA x r * extRedPartialXt L_ext (extRedJet x y u v r) +
      pdA y r * extRedPartialYt L_ext (extRedJet x y u v r) +
      pdA u r * extRedPartialUt L_ext (extRedJet x y u v r) +
      pdA v r * extRedPartialVt L_ext (extRedJet x y u v r)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdB x r * extRedPartialXt L_ext (extRedJet x y u v r) +
      pdB y r * extRedPartialYt L_ext (extRedJet x y u v r) +
      pdB u r * extRedPartialUt L_ext (extRedJet x y u v r) +
      pdB v r * extRedPartialVt L_ext (extRedJet x y u v r)
  have hMa_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 Ma (embed2DT z t) := fun z hz ↦ by
    have hx2 := hx.contDiffAt (x := embed2DT z t)
    have hy2 := hy.contDiffAt (x := embed2DT z t)
    have hu2 := hu.contDiffAt (x := embed2DT z t)
    have hv2 := hv.contDiffAt (x := embed2DT z t)
    have hxt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialXt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialXt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 1, 0, 0, 0, 0, 0)
    have hyt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialYt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialYt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 1, 0, 0, 0, 0)
    have hut : ContDiffAt ℝ 1 (fun r ↦ extRedPartialUt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialUt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 1, 0)
    have hvt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialVt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialVt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 0, 1)
    exact ((((contDiff_pdA hx).contDiffAt.mul hxt).add ((contDiff_pdA hy).contDiffAt.mul hyt)).add
      ((contDiff_pdA hu).contDiffAt.mul hut)).add ((contDiff_pdA hv).contDiffAt.mul hvt)
  have hMb_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 Mb (embed2DT z t) := fun z hz ↦ by
    have hx2 := hx.contDiffAt (x := embed2DT z t)
    have hy2 := hy.contDiffAt (x := embed2DT z t)
    have hu2 := hu.contDiffAt (x := embed2DT z t)
    have hv2 := hv.contDiffAt (x := embed2DT z t)
    have hxt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialXt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialXt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 1, 0, 0, 0, 0, 0)
    have hyt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialYt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialYt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 1, 0, 0, 0, 0)
    have hut : ContDiffAt ℝ 1 (fun r ↦ extRedPartialUt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialUt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 1, 0)
    have hvt : ContDiffAt ℝ 1 (fun r ↦ extRedPartialVt L_ext (extRedJet x y u v r))
        (embed2DT z t) := by
      simpa only [extRedPartialVt_def, Nat.cast_one] using
        contDiffAt_extRedPartial_jet (hL z hz) hx2 hy2 hu2 hv2 (0, 0, 0, 0, 0, 0, 0, 0, 1)
    exact ((((contDiff_pdB hx).contDiffAt.mul hxt).add ((contDiff_pdB hy).contDiffAt.mul hyt)).add
      ((contDiff_pdB hu).contDiffAt.mul hut)).add ((contDiff_pdB hv).contDiffAt.mul hvt)
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ (z 0, z 1) * Mb (embed2DT z t)
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ φ (z 0, z 1) * Ma (embed2DT z t)
  have hφ_z_c1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) :=
    (hφ.of_le (by norm_cast)).comp
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff)
  have hemb_c : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ embed2DT z t) := by
    simp_rw [embed2DT_def]
    exact (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk
        contDiff_const)
  have hg₁_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g₁ z := fun z hz ↦ by
    have hcomp : ContDiffAt ℝ 1 (Mb ∘ fun w ↦ embed2DT w t) z :=
      (hMb_at z hz).comp z hemb_c.contDiffAt
    exact hφ_z_c1.contDiffAt.mul hcomp
  have hg₂_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g₂ z := fun z hz ↦ by
    have hcomp : ContDiffAt ℝ 1 (Ma ∘ fun w ↦ embed2DT w t) z :=
      (hMa_at z hz).comp z hemb_c.contDiffAt
    exact hφ_z_c1.contDiffAt.mul hcomp
  have hgg₁ := setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt T hg₁_at
    (EuclideanSpace.single 0 1)
  have hgg₂ := setIntegral_simplex_closedInterior_fderiv_apply_of_contDiffAt T hg₂_at
    (EuclideanSpace.single 1 1)
  have hface_zero : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℝ} {w : EuclideanSpace ℝ (Fin 2)},
      (∀ i : Fin 3, ∀ z ∈ FiniteElement.simplexFace T i, h z = 0) →
      ∑ i : Fin 3, ⟪w, FiniteElement.simplexOutwardNormal T i⟫ *
        ∫ z in FiniteElement.simplexFace T i, h z ∂μHE[1] = 0 := fun hz ↦
    Finset.sum_eq_zero fun i _ ↦ by
      rw [setIntegral_eq_zero_of_forall_eq_zero (hz i), mul_zero]
  rw [hface_zero (fun i z hz ↦ by simp [g₁, compactlySupported_zero_on_simplexFace T hsupp i hz])]
    at hgg₁
  rw [hface_zero (fun i z hz ↦ by simp [g₂, compactlySupported_zero_on_simplexFace T hsupp i hz])]
    at hgg₂
  have hprod₁ : ∀ z ∈ T.closedInterior,
      fderiv ℝ g₁ z (EuclideanSpace.single 0 1) =
        labelPartialA φ (z 0, z 1) * Mb (embed2DT z t) +
          φ (z 0, z 1) * pdA Mb (embed2DT z t) := fun z hz ↦ by
    have hcomp : ContDiffAt ℝ 1 (Mb ∘ fun w ↦ embed2DT w t) z :=
      (hMb_at z hz).comp z hemb_c.contDiffAt
    have hmb : HasFDerivAt (Mb ∘ fun w ↦ embed2DT w t)
        (fderiv ℝ (Mb ∘ fun w ↦ embed2DT w t) z) z :=
      (hcomp.differentiableAt one_ne_zero).hasFDerivAt
    have hm := (hφ_z_c1.differentiable one_ne_zero z).hasFDerivAt.mul hmb
    have h0 : ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0,
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = (1, 0) := by simp
    change (fderiv ℝ ((fun w ↦ φ (w 0, w 1)) * (Mb ∘ fun w ↦ embed2DT w t)) z)
      (EuclideanSpace.single 0 1) = _
    have hfd_mb : fderiv ℝ (Mb ∘ fun w ↦ embed2DT w t) z (EuclideanSpace.single 0 1) =
        pdA Mb (embed2DT z t) := by
      simpa [Function.comp_def] using
        fderiv_comp_embed2DT_single ((hMb_at z hz).differentiableAt one_ne_zero) 0
    rw [hm.fderiv, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      fderiv_comp_projAB_single (hφ.differentiable (by decide) _) (1, 0) _ h0, hfd_mb]
    simp [labelPartialA_def]; ring
  have hprod₂ : ∀ z ∈ T.closedInterior,
      fderiv ℝ g₂ z (EuclideanSpace.single 1 1) =
        labelPartialB φ (z 0, z 1) * Ma (embed2DT z t) +
          φ (z 0, z 1) * pdB Ma (embed2DT z t) := fun z hz ↦ by
    have hcomp : ContDiffAt ℝ 1 (Ma ∘ fun w ↦ embed2DT w t) z :=
      (hMa_at z hz).comp z hemb_c.contDiffAt
    have hma : HasFDerivAt (Ma ∘ fun w ↦ embed2DT w t)
        (fderiv ℝ (Ma ∘ fun w ↦ embed2DT w t) z) z :=
      (hcomp.differentiableAt one_ne_zero).hasFDerivAt
    have hm := (hφ_z_c1.differentiable one_ne_zero z).hasFDerivAt.mul hma
    have h1 : ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0,
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1) = (0, 1) := by simp
    change (fderiv ℝ ((fun w ↦ φ (w 0, w 1)) * (Ma ∘ fun w ↦ embed2DT w t)) z)
      (EuclideanSpace.single 1 1) = _
    have hfd_ma : fderiv ℝ (Ma ∘ fun w ↦ embed2DT w t) z (EuclideanSpace.single 1 1) =
        pdB Ma (embed2DT z t) := by
      simpa [Function.comp_def] using
        fderiv_comp_embed2DT_single ((hMa_at z hz).differentiableAt one_ne_zero) 1
    rw [hm.fderiv, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul,
      fderiv_comp_projAB_single (hφ.differentiable (by decide) _) (0, 1) _ h1, hfd_ma]
    simp [labelPartialB_def]; ring
  have hcont_fd : ∀ {G : EuclideanSpace ℝ (Fin 2) → ℝ} (w : EuclideanSpace ℝ (Fin 2)),
      (∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 G z) →
      ContinuousOn (fun z ↦ fderiv ℝ G z w) T.closedInterior := fun {G} w hG z hz ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
      ((hG z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt).continuousWithinAt
  have hint_g₁ : IntegrableOn (fun z ↦ fderiv ℝ g₁ z (EuclideanSpace.single 0 1))
      T.closedInterior volume :=
    (hcont_fd _ hg₁_at).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hint_g₂ : IntegrableOn (fun z ↦ fderiv ℝ g₂ z (EuclideanSpace.single 1 1))
      T.closedInterior volume :=
    (hcont_fd _ hg₂_at).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
  have hsub0 : (∫ z in T.closedInterior,
      (fderiv ℝ g₁ z (EuclideanSpace.single 0 1) -
       fderiv ℝ g₂ z (EuclideanSpace.single 1 1))) = 0 := by
    rw [integral_sub hint_g₁ hint_g₂, hgg₁, hgg₂, sub_zero]
  have hint_mom : IntegrableOn (fun z ↦
      feExtPVMomentumIntegrand L_ext x y u v φ (embed2DT z t)) T.closedInterior volume :=
    ContinuousOn.integrableOn_compact (FiniteElement.isCompact_closedInterior T) fun z hz ↦ by
      have hm := contDiffAt_feExtPVMomentumIntegrand (n := 1) (hL z hz)
        (hx.contDiffAt (x := embed2DT z t)) (hy.contDiffAt (x := embed2DT z t))
        (hu.contDiffAt (x := embed2DT z t)) (hv.contDiffAt (x := embed2DT z t))
        (hφ.contDiffAt (x := ((embed2DT z t).1, (embed2DT z t).2.1)))
      exact (ContinuousAt.comp (f := fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t)
        hm.continuousAt ((embed2DT_cont_space t).continuousAt (x := z))).continuousWithinAt
  have hcont_pd : ∀ {F : ℝ × ℝ × ℝ → ℝ} (w : ℝ × ℝ × ℝ),
      (∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 F (embed2DT z t)) →
      ContinuousOn (fun z ↦ fderiv ℝ F (embed2DT z t) w) T.closedInterior := fun {F} w hF z hz ↦
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt.comp
      (ContinuousAt.comp (g := fderiv ℝ F) (f := fun s ↦ embed2DT s t)
        ((hF z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
        hemb_c.continuous.continuousAt)).continuousWithinAt
  have hint_rhs : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
      φ (z 0, z 1) * (pdB Ma (embed2DT z t) - pdA Mb (embed2DT z t))) T.closedInterior volume := by
    refine (hφ_z_c1.continuous.continuousOn.mul ?_).integrableOn_compact
      (FiniteElement.isCompact_closedInterior T)
    have hsub_c : ContinuousOn (fun z ↦ fderiv ℝ Ma (embed2DT z t) (0, 1, 0) -
        fderiv ℝ Mb (embed2DT z t) (1, 0, 0)) T.closedInterior :=
      (hcont_pd (0, 1, 0) hMa_at).sub (hcont_pd (1, 0, 0) hMb_at)
    simpa only [pdB_def, pdA_def] using hsub_c
  rw [← sub_eq_zero, ← integral_sub hint_mom hint_rhs, ← hsub0]
  refine setIntegral_congr_fun (FiniteElement.isCompact_closedInterior T).measurableSet fun z hz ↦
    ?_
  rw [hprod₁ z hz, hprod₂ z hz]; simp only [feExtPVMomentumIntegrand_def, embed2DT_def, Ma, Mb]
  ring

/-- **4-Field Weak-Form Equivalence with Extended Strong Potential Vorticity Conservation**
(Section 3, lines 543–546): on strong 4-field Euler–Lagrange solutions on
`interior T.closedInterior` with zero facet jumps, testing the semi-discrete FE identity against
compactly supported smooth `φ` on `interior T.closedInterior` is equivalent to
`potvortsmoothoneSGPOT` holding on `interior T.closedInterior`. -/
theorem fe_ext_relabelling_pv_weak_iff_strong
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {mesh : Finset (Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {L_ext : ExtRedLagSpace → ℝ}
    {X Y U V : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 → ℝ × ℝ × ℝ → ℝ}
    (T : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2) (t_n : ℝ)
    (hL : ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 3 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t_n)))
    (hX : ContDiff ℝ 3 (X T)) (hY : ContDiff ℝ 3 (Y T))
    (hU : ContDiff ℝ 3 (U T)) (hV : ContDiff ℝ 3 (V T))
    (hELx : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4X (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T)
        (embed2DT z t_n) = 0)
    (hELy : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4Y (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T)
        (embed2DT z t_n) = 0)
    (hELu : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4U (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T)
        (embed2DT z t_n) = 0)
    (hELv : ∀ z ∈ interior T.closedInterior,
      eulerLagrange3D4V (extRedLagrangianLift L_ext) (X T) (Y T) (U T) (V T)
        (embed2DT z t_n) = 0)
    (hjump : ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)),
      z ∈ FiniteElement.simplexFace T i →
      orientedFacetJump hmesh (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S))
        T i z t_n = 0) :
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) = 0) ↔
    (∀ z ∈ interior T.closedInterior,
      pdT (fun q ↦
        pdB (fun r ↦ pdA (X T) r * extRedPartialXt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdA (Y T) r * extRedPartialYt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdA (U T) r * extRedPartialUt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdA (V T) r * extRedPartialVt L_ext (extRedJet (X T) (Y T) (U T) (V T) r)) q -
        pdA (fun r ↦ pdB (X T) r * extRedPartialXt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdB (Y T) r * extRedPartialYt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdB (U T) r * extRedPartialUt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
          pdB (V T) r * extRedPartialVt L_ext (extRedJet (X T) (Y T) (U T) (V T) r)) q)
        (embed2DT z t_n) = 0) := by
  let Ma : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdA (X T) r * extRedPartialXt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (Y T) r * extRedPartialYt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (U T) r * extRedPartialUt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdA (V T) r * extRedPartialVt L_ext (extRedJet (X T) (Y T) (U T) (V T) r)
  let Mb : ℝ × ℝ × ℝ → ℝ := fun r ↦
    pdB (X T) r * extRedPartialXt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (Y T) r * extRedPartialYt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (U T) r * extRedPartialUt L_ext (extRedJet (X T) (Y T) (U T) (V T) r) +
      pdB (V T) r * extRedPartialVt L_ext (extRedJet (X T) (Y T) (U T) (V T) r)
  let ω_t : ℝ × ℝ × ℝ → ℝ := pdT (fun q ↦ pdB Ma q - pdA Mb q)
  have hX2 : ContDiff ℝ 2 (X T) := hX.of_le (by decide)
  have hY2 : ContDiff ℝ 2 (Y T) := hY.of_le (by decide)
  have hU2 : ContDiff ℝ 2 (U T) := hU.of_le (by decide)
  have hV2 : ContDiff ℝ 2 (V T) := hV.of_le (by decide)
  have hcurl_c1 : ∀ z ∈ T.closedInterior,
      ContDiffAt ℝ 1 (fun q ↦ pdB Ma q - pdA Mb q) (embed2DT z t_n) := fun z hz ↦ by
    let hp := embed2DT z t_n
    have hx3 : ContDiffAt ℝ ((2 + 1 : ℕ) : ℕ) (X T) hp := hX.contDiffAt
    have hy3 : ContDiffAt ℝ ((2 + 1 : ℕ) : ℕ) (Y T) hp := hY.contDiffAt
    have hu3 : ContDiffAt ℝ ((2 + 1 : ℕ) : ℕ) (U T) hp := hU.contDiffAt
    have hv3 : ContDiffAt ℝ ((2 + 1 : ℕ) : ℕ) (V T) hp := hV.contDiffAt
    have hL3 : ContDiffAt ℝ ((2 + 1 : ℕ) : ℕ) L_ext (extRedJet (X T) (Y T) (U T) (V T) hp) :=
      hL z hz
    have hxt : ContDiffAt ℝ 2 (fun r ↦ extRedPartialXt L_ext (extRedJet (X T) (Y T) (U T) (V T) r))
        hp := by
      simpa only [extRedPartialXt_def, Nat.cast_ofNat] using
        contDiffAt_extRedPartial_jet hL3 hx3 hy3 hu3 hv3 (0, 0, 0, 1, 0, 0, 0, 0, 0)
    have hyt : ContDiffAt ℝ 2 (fun r ↦ extRedPartialYt L_ext (extRedJet (X T) (Y T) (U T) (V T) r))
        hp := by
      simpa only [extRedPartialYt_def, Nat.cast_ofNat] using
        contDiffAt_extRedPartial_jet hL3 hx3 hy3 hu3 hv3 (0, 0, 0, 0, 1, 0, 0, 0, 0)
    have hut : ContDiffAt ℝ 2 (fun r ↦ extRedPartialUt L_ext (extRedJet (X T) (Y T) (U T) (V T) r))
        hp := by
      simpa only [extRedPartialUt_def, Nat.cast_ofNat] using
        contDiffAt_extRedPartial_jet hL3 hx3 hy3 hu3 hv3 (0, 0, 0, 0, 0, 0, 0, 1, 0)
    have hvt : ContDiffAt ℝ 2 (fun r ↦ extRedPartialVt L_ext (extRedJet (X T) (Y T) (U T) (V T) r))
        hp := by
      simpa only [extRedPartialVt_def, Nat.cast_ofNat] using
        contDiffAt_extRedPartial_jet hL3 hx3 hy3 hu3 hv3 (0, 0, 0, 0, 0, 0, 0, 0, 1)
    have hMa2 : ContDiffAt ℝ 2 Ma hp :=
      (((((contDiff_pdA hX (n := 2)).contDiffAt.mul hxt).add
        ((contDiff_pdA hY (n := 2)).contDiffAt.mul hyt)).add
        ((contDiff_pdA hU (n := 2)).contDiffAt.mul hut)).add
        ((contDiff_pdA hV (n := 2)).contDiffAt.mul hvt))
    have hMb2 : ContDiffAt ℝ 2 Mb hp :=
      (((((contDiff_pdB hX (n := 2)).contDiffAt.mul hxt).add
        ((contDiff_pdB hY (n := 2)).contDiffAt.mul hyt)).add
        ((contDiff_pdB hU (n := 2)).contDiffAt.mul hut)).add
        ((contDiff_pdB hV (n := 2)).contDiffAt.mul hvt))
    have hB : ContDiffAt ℝ 1 (pdB Ma) hp := by
      rw [show pdB Ma = dirDeriv3D Ma (0, 1, 0) from
        funext fun q ↦ by simp only [pdB_def, dirDeriv3D_def]]
      simpa only [Nat.cast_one] using contDiffAt_dirDeriv3D (n := 1) (0, 1, 0) hMa2
    have hA : ContDiffAt ℝ 1 (pdA Mb) hp := by
      rw [show pdA Mb = dirDeriv3D Mb (1, 0, 0) from
        funext fun q ↦ by simp only [pdA_def, dirDeriv3D_def]]
      simpa only [Nat.cast_one] using contDiffAt_dirDeriv3D (n := 1) (1, 0, 0) hMb2
    exact hB.sub hA
  have hcont_T : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) ↦ ω_t (embed2DT w t_n))
      T.closedInterior := fun z hz ↦ by
    have hemb : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ embed2DT w t_n) :=
      embed2DT_cont_uncurry.comp (continuous_const.prodMk continuous_id)
    have hfd : ContinuousAt (fun q ↦ pdT (fun r ↦ pdB Ma r - pdA Mb r) q) (embed2DT z t_n) := by
      rw [show pdT (fun r ↦ pdB Ma r - pdA Mb r) =
          fun q ↦ fderiv ℝ (fun r ↦ pdB Ma r - pdA Mb r) q (0, 0, 1) from funext (pdT_def _)]
      exact (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
        ((hcurl_c1 z hz).fderiv_right (m := (0 : WithTop ℕ∞)) le_rfl).continuousAt
    exact (ContinuousAt.comp (g := ω_t) (f := fun w ↦ embed2DT w t_n)
      hfd hemb.continuousAt).continuousWithinAt
  have hcont_at : ∀ z ∈ interior T.closedInterior,
      ContinuousAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ ω_t (embed2DT w t_n)) z := fun z hz ↦
    hcont_T.continuousAt (mem_interior_iff_mem_nhds.mp hz)
  have hopen_L3 : IsOpen {q : ExtRedLagSpace | ContDiffAt ℝ 3 L_ext q} :=
    isOpen_iff_mem_nhds.mpr fun q (hq : ContDiffAt ℝ 3 L_ext q) ↦ hq.eventually (by decide)
  let jet : ℝ × EuclideanSpace ℝ (Fin 2) → ExtRedLagSpace :=
    fun p ↦ extRedJet (X T) (Y T) (U T) (V T) (embed2DT p.2 p.1)
  have hjet_c : Continuous jet := continuous_iff_continuousAt.mpr fun p ↦
    ContinuousAt.comp (f := fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ embed2DT q.2 q.1)
      (contDiffAt_extRedJet (n := 2) (hX.contDiffAt (x := embed2DT p.2 p.1))
        (hY.contDiffAt (x := embed2DT p.2 p.1)) (hU.contDiffAt (x := embed2DT p.2 p.1))
        (hV.contDiffAt (x := embed2DT p.2 p.1))).continuousAt
      (embed2DT_cont_uncurry.continuousAt (x := p))
  have hsub : ({t_n} : Set ℝ) ×ˢ T.closedInterior ⊆
      jet ⁻¹' {q : ExtRedLagSpace | ContDiffAt ℝ 3 L_ext q} := by
    intro ⟨t, z⟩ ⟨ht, hz⟩
    dsimp only at ht hz
    rw [Set.mem_singleton_iff.mp ht]
    exact hL z hz
  obtain ⟨u, v, hu_open, _, ht_u, hTv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (FiniteElement.isCompact_closedInterior T) (hopen_L3.preimage hjet_c) hsub
  have hu_nhds : u ∈ 𝓝 t_n := hu_open.mem_nhds (ht_u rfl)
  have hterm_eq : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ →
      tsupport (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) ⊆ interior T.closedInterior →
      (∫ z in T.closedInterior,
          feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_n)) +
       deriv (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) t_n +
       (∑ i : Fin 3,
         ∫ z in FiniteElement.simplexFace T i,
           orientedFacetJump hmesh
               (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t_n *
             ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫
             ∂μHE[1]) =
      ∫ z in interior T.closedInterior, φ (z 0, z 1) • ω_t (embed2DT z t_n) := by
    intro φ hφ hsupp
    have hres0 : (∫ z in T.closedInterior,
        feExtPVResidualIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t_n)) = 0 := by
      rw [← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        simp [feExtPVResidualIntegrand_def, hELx z hz, hELy z hz, hELu z hz, hELv z hz]
    have hfacet0 : (∑ i : Fin 3,
        ∫ z in FiniteElement.simplexFace T i,
          orientedFacetJump hmesh
              (fun S ↦ extHamDensity L_ext (X S) (Y S) (U S) (V S)) T i z t_n *
            ⟪relabellingTangent2D φ z, FiniteElement.simplexOutwardNormal T i⟫ ∂μHE[1]) = 0 :=
      Finset.sum_eq_zero fun i _ ↦
        setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by simp [hjump i z hz]
    have hmom_ev : (fun t ↦ ∫ z in T.closedInterior,
          feExtPVMomentumIntegrand L_ext (X T) (Y T) (U T) (V T) φ (embed2DT z t)) =ᶠ[𝓝 t_n]
        fun t ↦ ∫ z in T.closedInterior,
          (fun q ↦ φ (q.1, q.2.1) * (pdB Ma q - pdA Mb q)) (embed2DT z t) := by
      filter_upwards [hu_nhds] with t ht
      have hL2 : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 2 L_ext
          (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t)) := fun z hz ↦ by
        have hmem : (t, z) ∈ u ×ˢ v := ⟨ht, hTv hz⟩
        have h : ContDiffAt ℝ 3 L_ext (extRedJet (X T) (Y T) (U T) (V T) (embed2DT z t)) :=
          huv hmem
        exact h.of_le (by decide)
      simpa [embed2DT_def] using setIntegral_simplex_ext_momentum_ibp T t hL2 hX2 hY2 hU2 hV2
        (hφ.of_le (by decide)) hsupp
    have hφ_c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) :=
      (hφ.of_le (by decide)).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    let g : ℝ × ℝ × ℝ → ℝ := fun q ↦ φ (q.1, q.2.1) * (pdB Ma q - pdA Mb q)
    have hg_at : ∀ z ∈ T.closedInterior, ContDiffAt ℝ 1 g (embed2DT z t_n) := fun z hz ↦
      hφ_c1.contDiffAt.mul (hcurl_c1 z hz)
    have hderiv_g := (hasDerivAt_setIntegral_compact_embed2DT_of_contDiffAt
      (FiniteElement.isCompact_closedInterior T) hg_at).deriv
    rw [hres0, hfacet0, zero_add, add_zero, hmom_ev.deriv_eq, hderiv_g,
      ← setIntegral_congr_set (FiniteElement.ae_eq_volume_interior_closedInterior T)]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun z hz ↦ ?_
    have hzT : z ∈ T.closedInterior := interior_subset hz
    have hm := (hφ_c1.differentiable one_ne_zero (embed2DT z t_n)).hasFDerivAt.mul
      ((hcurl_c1 z hzT).differentiableAt one_ne_zero).hasFDerivAt
    have hleib : pdT g (embed2DT z t_n) =
        pdT (fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) (embed2DT z t_n) *
          (pdB Ma (embed2DT z t_n) - pdA Mb (embed2DT z t_n)) +
        φ (z 0, z 1) * ω_t (embed2DT z t_n) := by
      rw [pdT_def]
      change (fderiv ℝ ((fun q : ℝ × ℝ × ℝ ↦ φ (q.1, q.2.1)) * (fun q ↦ pdB Ma q - pdA Mb q))
        (embed2DT z t_n)) (0, 0, 1) = _
      rw [hm.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, pdT_def, embed2DT_def, ω_t]; ring
    rw [hleib,
      pdT_of_indep ((hφ.of_le (by decide) : ContDiff ℝ 1 φ).differentiable one_ne_zero) _,
      zero_mul, zero_add, smul_eq_mul]
  constructor
  · intro hweak
    have hint_loc : LocallyIntegrableOn (fun w ↦ ω_t (embed2DT w t_n))
        (interior T.closedInterior) volume :=
      (hcont_T.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)).mono_set interior_subset |>.locallyIntegrableOn
    have hae : ∀ᵐ z ∂volume.restrict (interior T.closedInterior), ω_t (embed2DT z t_n) = 0 := by
      rw [ae_restrict_iff' isOpen_interior.measurableSet]
      refine isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero hint_loc
        fun g hg _ hgsupp ↦ ?_
      let φ : ℝ × ℝ → ℝ := fun p ↦ g (WithLp.toLp 2 ![p.1, p.2])
      have hφ_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ φ (z 0, z 1)) = g := by
        ext z; dsimp only [φ]; congr 1; ext i; fin_cases i <;> rfl
      have hφ_inf : ContDiff ℝ ∞ φ := hg.comp (by
        rw [show (fun p : ℝ × ℝ ↦ WithLp.toLp 2 ![p.1, p.2]) =
          fun p ↦ p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 by
            ext p i; fin_cases i <;> simp]
        exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const))
      have h0 := hweak φ hφ_inf (hφ_eq ▸ hgsupp)
      rw [hterm_eq φ hφ_inf (hφ_eq ▸ hgsupp)] at h0
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := interior T.closedInterior)
        fun z hz ↦ by rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hgsupp h), zero_smul]]
      simpa [congrFun hφ_eq] using h0
    intro z hz; by_contra hne
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp
      ((hcont_at z hz).eventually_ne hne |>.and (isOpen_interior.mem_nhds hz))
    have hpos := hU_open.measure_pos volume ⟨z, hzU⟩
    rw [ae_iff, Measure.restrict_apply' isOpen_interior.measurableSet] at hae
    exact hpos.ne' (measure_mono_null hU_sub hae)
  · intro hstrong φ hφ hsupp
    rw [hterm_eq φ hφ hsupp]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
      have hω0 : ω_t (embed2DT z t_n) = 0 := hstrong z hz
      rw [hω0, smul_zero]

end ExtendedFEPVTheorems

end Papers.arxiv_2304_10913
