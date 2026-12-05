module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04758.ConformityPropositions
public import Papers.arxiv_2301_04758.CurvedMeshLocalization

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Curved-Mesh Conformity Propositions and Non-Affine Separation Witness

This module generalizes Propositions 1 and 2 from Samuel Olivier and Terry S. Haut, *High-Order
Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`, Section 3.3
 and Section 5.1 ) to arbitrary conforming piecewise-$C^2$
curved quadrilateral meshes (`CurvedQuadMesh`), proves the curved-mesh row-wise $H(\mathrm{div})$
characterization and global continuity sufficiency, and constructs a genuinely non-affine two-cell
curved quadrilateral mesh (`curvedTwoCellMesh`) with a parabolic interior interface separating
$H(\mathrm{div}; \Omega)$ from $\nabla v : E \in L^2(\Omega)$.

## Main declarations

* **Curved-mesh Proposition 2**:
  `Papers.arxiv_2301_04758.curved_hasWeakGradContractOn_of_zero_tensor_jump`,
  `Papers.arxiv_2301_04758.curved_zero_tensor_jump_of_hasWeakGradContractOn`,
  `Papers.arxiv_2301_04758.curved_memHGradContract_iff_zero_tensor_jump`
* **Curved-mesh Proposition 1**:
  `Papers.arxiv_2301_04758.curved_hasWeakDivOn_of_zero_normal_jump`,
  `Papers.arxiv_2301_04758.curved_zero_normal_jump_of_hasWeakDivOn`,
  `Papers.arxiv_2301_04758.curved_memHDiv_iff_zero_normal_jump`
* **Row-wise $H(\mathrm{div})$ and continuity sufficiency on curved meshes**:
  `Papers.arxiv_2301_04758.curved_hasZeroRowNormalJump_iff_rows_memHDiv`,
  `Papers.arxiv_2301_04758.curved_continuous_memHGradContract`
* **Non-affine curved two-cell witness**:
  `Papers.arxiv_2301_04758.curvedTwoCellMesh`,
  `Papers.arxiv_2301_04758.curvedTwoCellMesh_nonAffine`,
  `Papers.arxiv_2301_04758.curvedNormalContField`,
  `Papers.arxiv_2301_04758.curvedNormalContField_memHDiv`,
  `Papers.arxiv_2301_04758.curvedNormalContField_not_memHGradContract`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 3.1 (lines 100–139, Fig. 1 ): conforming curved quadrilateral
    meshes with shared curved interior interfaces.
  * Section 3.3 (Proposition 1, , lines 347–397) and Section 5.1 (Proposition 2,
    , , lines 549–605): exact $H(\mathrm{div})$ and
    $\nabla v : S \in L^2(\Omega)$ conformity characterizations on general curved quadrilateral
    meshes, plus non-affine separation of normal continuity from Eddington-rotated normal
    continuity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix

/-! ### Curved-mesh Propositions 1 and 2 -/

section CurvedMainPropositions

private lemma closedUnitSquare2D_subset_closure_openUnitSquare2D :
    closedUnitSquare2D ⊆ closure openUnitSquare2D := by
  intro ξ hξ
  rw [mem_closedUnitSquare2D_iff] at hξ
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (ε / 2) (1 / 2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let η : Fin 2 → ℝ := fun i ↦ (1 - δ) * ξ i + δ * (1 / 2)
  refine ⟨η, ?_, ?_⟩
  · rw [mem_openUnitSquare2D_iff]
    dsimp only [η]
    exact ⟨⟨by nlinarith [hξ.1.1], by nlinarith [hξ.1.2]⟩,
      ⟨by nlinarith [hξ.2.1], by nlinarith [hξ.2.2]⟩⟩
  · rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    have hhi : ξ i ∈ Icc (0 : ℝ) 1 := by
      fin_cases i
      · exact hξ.1
      · exact hξ.2
    have hdiff : ξ i - η i = δ * (ξ i - 1 / 2) := by simp only [η]; ring
    rw [hdiff, abs_mul, abs_of_pos hδ_pos]
    have habs : |ξ i - 1 / 2| ≤ 1 / 2 :=
      abs_sub_le_iff.mpr ⟨by linarith [hhi.2], by linarith [hhi.1]⟩
    nlinarith

private lemma facePoint_not_mem_openCell (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (k : Fin ℳ.numCells) :
    ℳ.facePoint f t ∉ ℳ.openCell k := by
  intro hmem
  by_cases hk : k = ℳ.leftCell f
  · subst hk
    rw [CurvedQuadMesh.facePoint_def, CurvedQuadMesh.openCell_def] at hmem
    rcases hmem with ⟨_, ⟨ξ, hξ_open, rfl⟩, hEq⟩
    have hEq' : ℳ.cellMap (ℳ.leftCell f) ξ =
        ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t) := by
      simpa [toFin2_ofFin2] using congrArg toFin2 hEq
    have hξ_eq : ξ = edgeParam (ℳ.leftEdge f) t := by
      have hL1 := ℳ.left_inv (ℳ.leftCell f) ξ
        (ℳ.closedUnitSquare_subset_refOpen _ (openUnitSquare2D_subset_closedUnitSquare2D hξ_open))
      have hL2 := ℳ.left_inv (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t)
        (ℳ.closedUnitSquare_subset_refOpen _ (edgeParam_mem_closedUnitSquare2D _ ht))
      rw [← hL1, hEq', hL2]
    rw [hξ_eq, mem_openUnitSquare2D_iff] at hξ_open
    revert hξ_open
    generalize ℳ.leftEdge f = e
    fin_cases e <;> simp [edgeParam_zero, edgeParam_one, edgeParam_two, edgeParam_three]
  · have hcl : ℳ.facePoint f t ∈ closure (ℳ.openCell (ℳ.leftCell f)) := by
      have hcont : ContinuousOn (fun ξ ↦ ofFin2 (ℳ.cellMap (ℳ.leftCell f) ξ))
          closedUnitSquare2D :=
        continuous_ofFin2.comp_continuousOn
          ((ℳ.contDiffOn_cellMap _).continuousOn.mono (ℳ.closedUnitSquare_subset_refOpen _))
      have hsub : closure openUnitSquare2D ⊆ closedUnitSquare2D :=
        isClosed_closedUnitSquare2D.closure_subset_iff.mpr
          openUnitSquare2D_subset_closedUnitSquare2D
      have hpt_cl : edgeParam (ℳ.leftEdge f) t ∈ closure openUnitSquare2D :=
        closedUnitSquare2D_subset_closure_openUnitSquare2D (edgeParam_mem_closedUnitSquare2D _ ht)
      have hcomp_im : (fun ξ ↦ ofFin2 (ℳ.cellMap (ℳ.leftCell f) ξ)) '' openUnitSquare2D =
          ℳ.openCell (ℳ.leftCell f) := by
        rw [CurvedQuadMesh.openCell_def, image_image]
      rw [CurvedQuadMesh.facePoint_def, ← hcomp_im]
      exact ContinuousOn.image_closure (hcont.mono hsub) (mem_image_of_mem _ hpt_cl)
    obtain ⟨q, hq_k, hq_L⟩ := mem_closure_iff.mp hcl (ℳ.openCell k) (ℳ.isOpen_openCell k) hmem
    have hdisj := ℳ.openCell_disjoint hk
    rw [← CurvedQuadMesh.openCell_def, ← CurvedQuadMesh.openCell_def] at hdisj
    exact Set.disjoint_left.mp hdisj hq_k hq_L

/-- **Curved-mesh Proposition 2 (forward direction, )**: on any conforming
curved quadrilateral mesh `ℳ`, if `S` and `v` are cellwise-`C¹` and `[[v · S n]] = 0` on every
interior face, then `v` admits a square-integrable weak tensor-gradient contraction equal to
`∇_h v : S`. -/
theorem curved_hasWeakGradContractOn_of_zero_tensor_jump (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v)
    (hjump : ℳ.HasZeroTensorJump hS hv) :
    HasWeakGradContractOn ℳ.domain S (classicalTensorDiv S) v (ℳ.brokenGradContract S v) := by
  refine ⟨hv.memLp_two, ℳ.memLp_two_brokenGradContract hS hv, fun u ↦ ?_⟩
  have hibp := ℳ.mesh_tensor_ibp hS hv u
  have hJ : ℳ.interiorFaceJumpIntegral hS hv u = 0 := by
    rw [CurvedQuadMesh.interiorFaceJumpIntegral_def]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      simp [(ℳ.hasZeroTensorJump_iff hS hv).mp hjump f t ht]
  have hcompl1 : ∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x =
      ∫ x in (ℳ.domain : Set Plane), ℳ.brokenGradContract S v x * (u : Plane → ℝ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ℳ.domain : Set Plane))
      fun x hx ↦ by simp [u.zero_on_compl hx]]
    exact setIntegral_congr_fun ℳ.domain.isOpen.measurableSet fun _ _ ↦ mul_comm _ _
  have hcompl2 : ∫ x, ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ =
      ∫ x in (ℳ.domain : Set Plane), ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ℳ.domain : Set Plane)) fun x hx ↦ by
      have hu0 : u x = 0 := u.zero_on_compl hx
      have hgrad0 : ∇ (u : Plane → ℝ) x = 0 := by
        have hts : x ∉ tsupport (u : Plane → ℝ) := fun h ↦ hx (u.tsupport_subset h)
        have hev : (u : Plane → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
        simp [gradient, hev.fderiv_eq]
      simp [hu0, hgrad0]).symm
  rw [hcompl1, hcompl2]; linarith

/-- **Curved-mesh Proposition 2 (converse direction, )**: on any conforming
curved quadrilateral mesh `ℳ`, if `v` is cellwise-`C¹` and admits a square-integrable weak
tensor-gradient contraction `w ∈ L²(Ω)` against a cellwise-`C¹` tensor `S`, then
`w =ᵐ ∇_h v : S` on `Ω` and `[[v · S n]] = 0` on every interior face. -/
theorem curved_zero_tensor_jump_of_hasWeakGradContractOn (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) {w : Plane → ℝ}
    (hw : HasWeakGradContractOn ℳ.domain S (classicalTensorDiv S) v w) :
    w =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenGradContract S v ∧
      ℳ.HasZeroTensorJump hS hv := by
  have hae_cell : ∀ k, w =ᵐ[volume.restrict (ℳ.openCell k)] ℳ.brokenGradContract S v := fun k ↦ by
    let O : Opens Plane := ⟨ℳ.openCell k, ℳ.isOpen_openCell k⟩
    have hsub : (O : Set Plane) ⊆ (ℳ.domain : Set Plane) := by
      change ℳ.openCell k ⊆ _; rw [CurvedQuadMesh.openCell_def]; exact ℳ.openCell_subset_domain k
    have hw_O : HasWeakGradContractOn O S (classicalTensorDiv S) v w :=
      ⟨hw.1.mono_measure (Measure.restrict_mono hsub le_rfl),
       hw.2.1.mono_measure (Measure.restrict_mono hsub le_rfl),
       fun u ↦ hw.2.2 ⟨u, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans hsub⟩⟩
    have hbr_O :
        HasWeakGradContractOn O S (classicalTensorDiv S) v (ℳ.brokenGradContract S v) := by
      refine ⟨hv.memLp_two.mono_measure (Measure.restrict_mono hsub le_rfl),
        (ℳ.memLp_two_brokenGradContract hS hv).mono_measure (Measure.restrict_mono hsub le_rfl),
        fun u ↦ ?_⟩
      let u' : 𝓓(ℳ.domain, ℝ) := ⟨u, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans hsub⟩
      have hu'_eq : (u' : Plane → ℝ) = (u : Plane → ℝ) := rfl
      have hibp := ℳ.mesh_tensor_ibp hS hv u'
      have hJ : ℳ.interiorFaceJumpIntegral hS hv u' = 0 := by
        rw [CurvedQuadMesh.interiorFaceJumpIntegral_def]
        refine Finset.sum_eq_zero fun f _ ↦
          intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hnot : ℳ.facePoint f t ∉ (O : Set Plane) :=
          facePoint_not_mem_openCell ℳ f (Ioc_subset_Icc_self ht) k
        have hu0 : (u' : Plane → ℝ) (ℳ.facePoint f t) = 0 := u.zero_on_compl hnot
        simp [hu0]
      have hcompl1 : ∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x =
          ∫ x in (ℳ.domain : Set Plane), ℳ.brokenGradContract S v x * (u' : Plane → ℝ) x := by
        rw [← hu'_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := (ℳ.domain : Set Plane)) fun x hx ↦ by simp [u'.zero_on_compl hx]]
        exact setIntegral_congr_fun ℳ.domain.isOpen.measurableSet fun _ _ ↦ mul_comm _ _
      have hcompl2 : ∫ x, ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
            matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ =
          ∫ x in (ℳ.domain : Set Plane), ⟪v x, (u' : Plane → ℝ) x • classicalTensorDiv S x +
            matMulVec (S x) (∇ (u' : Plane → ℝ) x)⟫_ℝ := by
        rw [← hu'_eq]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ℳ.domain : Set Plane))
          fun x hx ↦ by
            have hu0 : (u' : Plane → ℝ) x = 0 := u'.zero_on_compl hx
            have hgrad0 : ∇ (u' : Plane → ℝ) x = 0 := by
              have hts : x ∉ tsupport (u' : Plane → ℝ) := fun h ↦ hx (u'.tsupport_subset h)
              have hev : (u' : Plane → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
              simp [gradient, hev.fderiv_eq]
            simp [hu0, hgrad0]).symm
      rw [hcompl1, hcompl2]
      rw [hJ] at hibp
      linarith
    exact hw_O.ae_eq hbr_O
  have hae : w =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenGradContract S v := by
    have hae_dom : (⋃ k : Fin ℳ.numCells, ℳ.openCell k) =ᵐ[volume] (ℳ.domain : Set Plane) := by
      simp_rw [CurvedQuadMesh.openCell_def]; exact ℳ.iUnion_openCell_ae_eq_domain
    rw [← Measure.restrict_congr_set hae_dom, EventuallyEq, ae_restrict_iUnion_iff]
    exact hae_cell
  refine ⟨hae, ℳ.hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero hS hv fun u ↦ ?_⟩
  have hibp := ℳ.mesh_tensor_ibp hS hv u
  have hweak := hw.2.2 u
  have hcompl1 : ∫ x, (u : Plane → ℝ) x * w x =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ℳ.domain : Set Plane)) fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  have hcompl3 : ∫ x, ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ =
      ∫ x in (ℳ.domain : Set Plane), ⟪v x, (u : Plane → ℝ) x • classicalTensorDiv S x +
        matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (ℳ.domain : Set Plane)) fun x hx ↦ by
      have hu0 : u x = 0 := u.zero_on_compl hx
      have hgrad0 : ∇ (u : Plane → ℝ) x = 0 := by
        have hts : x ∉ tsupport (u : Plane → ℝ) := fun h ↦ hx (u.tsupport_subset h)
        have hev : (u : Plane → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hts
        simp [gradient, hev.fderiv_eq]
      simp [hu0, hgrad0]).symm
  have hae_mul : (fun x ↦ (u : Plane → ℝ) x * w x) =ᵐ[volume.restrict (ℳ.domain : Set Plane)]
      fun x ↦ ℳ.brokenGradContract S v x * (u : Plane → ℝ) x :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx, mul_comm]
  have hint_eq : (∫ x, (u : Plane → ℝ) x * w x) =
      ∫ x in (ℳ.domain : Set Plane), ℳ.brokenGradContract S v x * (u : Plane → ℝ) x := by
    rw [hcompl1]
    exact setIntegral_congr_ae ℳ.domain.isOpen.measurableSet
      ((ae_restrict_iff' ℳ.domain.isOpen.measurableSet).mp hae_mul)
  rw [hcompl3] at hweak
  linarith

/-- **Curved-mesh Proposition 2**: on any conforming curved quadrilateral mesh
`ℳ`, for cellwise-`C¹` `S` and `v`, `∇v : S ∈ L²(Ω)` holds if and only if `[[v · S n]] = 0` on
every interior face. -/
theorem curved_memHGradContract_iff_zero_tensor_jump (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) :
    MemHGradContract ℳ.domain S (classicalTensorDiv S) v ↔ ℳ.HasZeroTensorJump hS hv :=
  ⟨fun ⟨_, hw⟩ ↦ (curved_zero_tensor_jump_of_hasWeakGradContractOn ℳ hS hv hw).2,
   fun hj ↦ ⟨ℳ.brokenGradContract S v, curved_hasWeakGradContractOn_of_zero_tensor_jump ℳ hS hv hj⟩⟩

/-- **Curved-mesh Proposition 1 (forward direction, )**: if `v` is cellwise-`C¹`
on `ℳ` and `[[v · n]] = 0` on every interior face, then `v ∈ H(div; Ω)` with weak divergence
`∇_h · v`. -/
theorem curved_hasWeakDivOn_of_zero_normal_jump (ℳ : CurvedQuadMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) (hjump : ℳ.HasZeroNormalJump hv) :
    HasWeakDivOn ℳ.domain v (ℳ.brokenDiv v) := by
  rw [hasWeakDivOn_iff_hasWeakGradContractOn_one]
  have h := curved_hasWeakGradContractOn_of_zero_tensor_jump ℳ ℳ.cellwiseC1Tensor_one hv
    ((ℳ.hasZeroTensorJump_iff _ _).mpr ((ℳ.hasZeroNormalJump_iff hv).mp hjump))
  have hdiv0 : classicalTensorDiv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 0 := by
    ext x i; simp
  have hbr : ℳ.brokenDiv v = ℳ.brokenGradContract (fun _ ↦ 1) v := by
    ext x; exact ℳ.brokenDiv_eq_brokenGradContract_one v x
  rw [hdiv0] at h; rwa [hbr]

/-- **Curved-mesh Proposition 1 (converse direction, )**: if `v` is cellwise-`C¹`
on `ℳ` and admits a weak divergence `g ∈ L²(Ω)`, then `g =ᵐ ∇_h · v` on `Ω` and `[[v · n]] = 0` on
every interior face. -/
theorem curved_zero_normal_jump_of_hasWeakDivOn (ℳ : CurvedQuadMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) {g : Plane → ℝ}
    (hg : HasWeakDivOn ℳ.domain v g) :
    g =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenDiv v ∧
      ℳ.HasZeroNormalJump hv := by
  rw [hasWeakDivOn_iff_hasWeakGradContractOn_one] at hg
  have hdiv0 : classicalTensorDiv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 0 := by
    ext x i; simp
  rw [← hdiv0] at hg
  obtain ⟨hae, hj⟩ :=
    curved_zero_tensor_jump_of_hasWeakGradContractOn ℳ ℳ.cellwiseC1Tensor_one hv hg
  have hbr : ℳ.brokenDiv v = ℳ.brokenGradContract (fun _ ↦ 1) v := by
    ext x; exact ℳ.brokenDiv_eq_brokenGradContract_one v x
  exact ⟨hbr ▸ hae, (ℳ.hasZeroNormalJump_iff hv).mpr ((ℳ.hasZeroTensorJump_iff _ _).mp hj)⟩

/-- **Curved-mesh Proposition 1**: a cellwise-`C¹` vector field `v` on any
conforming curved quadrilateral mesh `ℳ` belongs to `H(div; Ω)` if and only if `[[v · n]] = 0` on
every interior face. -/
theorem curved_memHDiv_iff_zero_normal_jump (ℳ : CurvedQuadMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) :
    MemHDiv ℳ.domain v ↔ ℳ.HasZeroNormalJump hv :=
  ⟨fun ⟨_, hg⟩ ↦ (curved_zero_normal_jump_of_hasWeakDivOn ℳ hv hg).2,
   fun hj ↦ ⟨ℳ.brokenDiv v, curved_hasWeakDivOn_of_zero_normal_jump ℳ hv hj⟩⟩

/-- On any conforming curved quadrilateral mesh `ℳ`, a cellwise-`C¹` tensor `S` has zero
row-normal jumps across interior faces if and only if each row belongs to `H(div; Ω)`. -/
theorem curved_hasZeroRowNormalJump_iff_rows_memHDiv (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S) :
    ℳ.HasZeroRowNormalJump hS ↔ ∀ a : Fin 2, MemHDiv ℳ.domain (tensorRow S a) := by
  simp_rw [fun a ↦ curved_memHDiv_iff_zero_normal_jump ℳ (hS.row a),
    CurvedQuadMesh.hasZeroRowNormalJump_iff, CurvedQuadMesh.hasZeroNormalJump_iff,
    CurvedQuadMesh.faceTensorJump_def, CurvedQuadMesh.CellwiseC1Tensor.row_cellVal,
    CurvedQuadMesh.cellwiseC1Tensor_one_cellVal, matMulVec_one,
    inner_tensorRow_eq_matMulVec_apply, sub_eq_zero]
  constructor
  · intro h a f t ht; exact congrArg (fun z : Plane ↦ z a) (h f t ht)
  · intro h f t ht; ext a; exact h a f t ht

/-- On any conforming curved quadrilateral mesh `ℳ`, if `v` is continuous on `ℳ.domain` and `S`
is row-wise `H(div)` (`HasZeroRowNormalJump`), then `∇v : S ∈ L²(Ω)`. -/
theorem curved_continuous_memHGradContract (ℳ : CurvedQuadMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    (hS_row : ℳ.HasZeroRowNormalJump hS)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) (hv_cont : ContinuousOn v (ℳ.domain : Set Plane)) :
    MemHGradContract ℳ.domain S (classicalTensorDiv S) v := by
  rw [curved_memHGradContract_iff_zero_tensor_jump ℳ hS hv, CurvedQuadMesh.hasZeroTensorJump_iff]
  intro f t ht
  rw [CurvedQuadMesh.faceTensorJump_def]
  have hcell_eq : ∀ k, ℳ.facePoint f t ∈ ℳ.closedCell k → hv.cellVal k (ℳ.facePoint f t) =
      v (ℳ.facePoint f t) := fun k hmem ↦ by
    have hpt_dom : ℳ.facePoint f t ∈ (ℳ.domain : Set Plane) := by
      simpa only [CurvedQuadMesh.facePoint_def] using ℳ.intFace_mem_domain f t ht
    have hcont_cell : ContinuousAt (hv.cellVal k) (ℳ.facePoint f t) :=
      ((hv.contDiffOn k).continuousOn.continuousAt
        ((hv.isOpen_cellOpen k).mem_nhds (hv.closedCell_subset k hmem)))
    have hcont_v : ContinuousAt v (ℳ.facePoint f t) :=
      hv_cont.continuousAt (ℳ.domain.isOpen.mem_nhds hpt_dom)
    have hcl : ℳ.facePoint f t ∈ closure (ℳ.openCell k) := by
      rw [CurvedQuadMesh.closedCell_def] at hmem
      rcases hmem with ⟨_, ⟨ξ, hξ, rfl⟩, hEq⟩
      have hcont : ContinuousOn (fun η ↦ ofFin2 (ℳ.cellMap k η)) closedUnitSquare2D :=
        continuous_ofFin2.comp_continuousOn
          ((ℳ.contDiffOn_cellMap k).continuousOn.mono (ℳ.closedUnitSquare_subset_refOpen k))
      have hsub : closure openUnitSquare2D ⊆ closedUnitSquare2D :=
        isClosed_closedUnitSquare2D.closure_subset_iff.mpr
          openUnitSquare2D_subset_closedUnitSquare2D
      have hcomp_im : (fun η ↦ ofFin2 (ℳ.cellMap k η)) '' openUnitSquare2D = ℳ.openCell k := by
        rw [CurvedQuadMesh.openCell_def, image_image]
      rw [← hEq, ← hcomp_im]
      exact ContinuousOn.image_closure (hcont.mono hsub)
        (mem_image_of_mem _ (closedUnitSquare2D_subset_closure_openUnitSquare2D hξ))
    have hne_bot : (𝓝[ℳ.openCell k] (ℳ.facePoint f t)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have ht1 : Tendsto (hv.cellVal k) (𝓝[ℳ.openCell k] (ℳ.facePoint f t))
        (𝓝 (hv.cellVal k (ℳ.facePoint f t))) := hcont_cell.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto v (𝓝[ℳ.openCell k] (ℳ.facePoint f t)) (𝓝 (v (ℳ.facePoint f t))) :=
      hcont_v.tendsto.mono_left nhdsWithin_le_nhds
    have ht2' : Tendsto (hv.cellVal k) (𝓝[ℳ.openCell k] (ℳ.facePoint f t))
        (𝓝 (v (ℳ.facePoint f t))) :=
      ht2.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (hv.eqOn_openCell k hx).symm)
    exact tendsto_nhds_unique ht1 ht2'
  have hvL := hcell_eq (ℳ.leftCell f) (ℳ.facePoint_mem_closedCell_left f (Ioo_subset_Icc_self ht))
  have hvR := hcell_eq (ℳ.rightCell f) (ℳ.facePoint_mem_closedCell_right f (Ioo_subset_Icc_self ht))
  have hSn := (ℳ.hasZeroRowNormalJump_iff hS).mp hS_row f t ht
  rw [hvL, hvR, hSn, sub_self]

end CurvedMainPropositions

/-! ### Non-affine curved two-cell mesh and separation witness -/

section CurvedTwoCellWitness

/-- Non-affine curved left cell map $T_0(\xi, \eta) = (\xi(1 + \frac{1}{2}\eta(1-\eta)), \eta)$. -/
def curvedLeftMap (ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![ξ 0 * (1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1)), ξ 1]

/-- Inverse of `curvedLeftMap` on the horizontal strip $-1/2 < y < 3/2$. -/
def curvedLeftInv (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 / (1 + (1 / 2 : ℝ) * x 1 * (1 - x 1)), x 1]

/-- Non-affine curved right cell map
$T_1(\xi, \eta) = (1 + \frac{1}{2}\eta(1-\eta) + \xi(1 - \frac{1}{2}\eta(1-\eta)), \eta)$. -/
def curvedRightMap (ξ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1) + ξ 0 * (1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1)), ξ 1]

/-- Inverse of `curvedRightMap` on the horizontal strip $-1/2 < y < 3/2$. -/
def curvedRightInv (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(x 0 - (1 + (1 / 2 : ℝ) * x 1 * (1 - x 1))) / (1 - (1 / 2 : ℝ) * x 1 * (1 - x 1)), x 1]

private def stripOpen : Set (Fin 2 → ℝ) := {p | (-1 / 2 : ℝ) < p 1 ∧ p 1 < 3 / 2}

private lemma isOpen_stripOpen : IsOpen stripOpen :=
  (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt (continuous_apply 1) continuous_const)

private lemma closedUnitSquare2D_subset_stripOpen : closedUnitSquare2D ⊆ stripOpen := fun ξ hξ ↦ by
  rw [mem_closedUnitSquare2D_iff] at hξ
  exact ⟨by linarith [hξ.2.1], by linarith [hξ.2.2]⟩

private lemma leftFactor_pos {y : ℝ} (hy : (-1 / 2 : ℝ) < y ∧ y < 3 / 2) :
    0 < 1 + (1 / 2 : ℝ) * y * (1 - y) := by nlinarith

private lemma rightFactor_pos {y : ℝ} (hy : (-1 / 2 : ℝ) < y ∧ y < 3 / 2) :
    0 < 1 - (1 / 2 : ℝ) * y * (1 - y) := by nlinarith

private lemma contDiff_curvedLeftMap : ContDiff ℝ 2 curvedLeftMap := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ 2 fun ξ : Fin 2 → ℝ ↦ ξ 0 * (1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1))
    fun_prop
  · change ContDiff ℝ 2 fun ξ : Fin 2 → ℝ ↦ ξ 1
    fun_prop

private lemma contDiff_curvedRightMap : ContDiff ℝ 2 curvedRightMap := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiff ℝ 2 fun ξ : Fin 2 → ℝ ↦
      1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1) + ξ 0 * (1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1))
    fun_prop
  · change ContDiff ℝ 2 fun ξ : Fin 2 → ℝ ↦ ξ 1
    fun_prop

private lemma contDiffOn_curvedLeftInv : ContDiffOn ℝ 1 curvedLeftInv stripOpen := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0 / (1 + (1 / 2 : ℝ) * x 1 * (1 - x 1)))
      stripOpen
    have hnum : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) := by fun_prop
    have hden : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1)) := by fun_prop
    exact hnum.contDiffOn.div hden.contDiffOn fun x hx ↦ (leftFactor_pos hx).ne'
  · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) stripOpen
    have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) := by fun_prop
    exact h1.contDiffOn

private lemma contDiffOn_curvedRightInv : ContDiffOn ℝ 1 curvedRightInv stripOpen := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦
      (x 0 - (1 + (1 / 2 : ℝ) * x 1 * (1 - x 1))) / (1 - (1 / 2 : ℝ) * x 1 * (1 - x 1))) stripOpen
    have hnum : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦
        x 0 - (1 + (1 / 2 : ℝ) * x 1 * (1 - x 1))) := by fun_prop
    have hden : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ 1 - (1 / 2 : ℝ) * x 1 * (1 - x 1)) := by fun_prop
    exact hnum.contDiffOn.div hden.contDiffOn fun x hx ↦ (rightFactor_pos hx).ne'
  · change ContDiffOn ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) stripOpen
    have h1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) := by fun_prop
    exact h1.contDiffOn

private lemma hasFDerivAt_curvedLeftMap (ξ : Fin 2 → ℝ) :
    HasFDerivAt curvedLeftMap
      (Matrix.toLin' !![1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1),
          (1 / 2 : ℝ) * ξ 0 * (1 - 2 * ξ 1); 0, 1]).toContinuousLinearMap ξ := by
  have h0 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ η 0) (ContinuousLinearMap.proj 0) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ η 1) (ContinuousLinearMap.proj 1) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hpoly : HasFDerivAt (fun η : Fin 2 → ℝ ↦ 1 + (1 / 2 : ℝ) * η 1 * (1 - η 1))
      (((1 / 2 : ℝ) * (1 - 2 * ξ 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) ξ := by
    have ha := (((hasFDerivAt_const (1 / 2 : ℝ) ξ).mul h1).mul
      ((hasFDerivAt_const (1 : ℝ) ξ).sub h1)).const_add (1 : ℝ)
    convert ha using 1
    ext v; simp; ring
  have hcoord : ∀ i : Fin 2, HasFDerivAt (fun η ↦ curvedLeftMap η i)
      (ContinuousLinearMap.proj i ∘L
        (Matrix.toLin' !![1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1),
          (1 / 2 : ℝ) * ξ 0 * (1 - 2 * ξ 1); 0, 1]).toContinuousLinearMap) ξ := fun i ↦ by
    fin_cases i
    · have hfull := h0.mul hpoly
      convert hfull using 1
      · ext v; simp [curvedLeftMap]
      · ext v; simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]; ring
    · convert h1 using 1
      · ext v; simp [curvedLeftMap]
      · ext v; simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  convert hasFDerivAt_pi.mpr hcoord using 1
  ext v i; simp

private lemma jacobianMatrix_curvedLeftMap (ξ : Fin 2 → ℝ) :
    jacobianMatrix curvedLeftMap ξ =
      !![1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1), (1 / 2 : ℝ) * ξ 0 * (1 - 2 * ξ 1); 0, 1] := by
  ext i j
  rw [jacobianMatrix_apply, (hasFDerivAt_curvedLeftMap ξ).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma hasFDerivAt_curvedRightMap (ξ : Fin 2 → ℝ) :
    HasFDerivAt curvedRightMap
      (Matrix.toLin' !![1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1),
          (1 / 2 : ℝ) * (1 - ξ 0) * (1 - 2 * ξ 1); 0, 1]).toContinuousLinearMap ξ := by
  have h0 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ η 0) (ContinuousLinearMap.proj 0) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ η 1) (ContinuousLinearMap.proj 1) ξ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).hasFDerivAt
  have hq : HasFDerivAt (fun η : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * η 1 * (1 - η 1))
      (((1 / 2 : ℝ) * (1 - 2 * ξ 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)) ξ := by
    have ha := ((hasFDerivAt_const (1 / 2 : ℝ) ξ).mul h1).mul
      ((hasFDerivAt_const (1 : ℝ) ξ).sub h1)
    convert ha using 1
    ext v; simp; ring
  have hcoord : ∀ i : Fin 2, HasFDerivAt (fun η ↦ curvedRightMap η i)
      (ContinuousLinearMap.proj i ∘L
        (Matrix.toLin' !![1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1),
          (1 / 2 : ℝ) * (1 - ξ 0) * (1 - 2 * ξ 1); 0, 1]).toContinuousLinearMap) ξ := fun i ↦ by
    fin_cases i
    · have hfull := ((hasFDerivAt_const (1 : ℝ) ξ).add hq).add
        (h0.mul ((hasFDerivAt_const (1 : ℝ) ξ).sub hq))
      convert hfull using 1
      · ext v; simp [curvedRightMap]
      · ext v; simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]; ring
    · convert h1 using 1
      · ext v; simp [curvedRightMap]
      · ext v; simp [Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  convert hasFDerivAt_pi.mpr hcoord using 1
  ext v i; simp

private lemma jacobianMatrix_curvedRightMap (ξ : Fin 2 → ℝ) :
    jacobianMatrix curvedRightMap ξ =
      !![1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1), (1 / 2 : ℝ) * (1 - ξ 0) * (1 - 2 * ξ 1); 0, 1] := by
  ext i j
  rw [jacobianMatrix_apply, (hasFDerivAt_curvedRightMap ξ).fderiv]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma curved_openCell_zero_eq :
    ofFin2 '' (curvedLeftMap '' openUnitSquare2D) =
      {x : Plane | x 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < x 0 ∧ x 0 < 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1)} := by
  ext x; constructor
  · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    rw [mem_openUnitSquare2D_iff] at hξ
    have hf : 0 < 1 + (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1) := by nlinarith [hξ.2.1, hξ.2.2]
    refine ⟨by simpa [curvedLeftMap] using hξ.2, ?_, ?_⟩
    · simp only [ofFin2_apply, curvedLeftMap, Matrix.cons_val_zero]; nlinarith [hξ.1.1]
    · simp only [ofFin2_apply, curvedLeftMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hξ.1.2]
  · rintro ⟨hy, hx0, hx1⟩
    have hf : 0 < 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1) := by nlinarith [hy.1, hy.2]
    refine ⟨toFin2 x, ⟨curvedLeftInv (toFin2 x), ?_, ?_⟩, ofFin2_toFin2 x⟩
    · rw [mem_openUnitSquare2D_iff]
      refine ⟨⟨?_, ?_⟩, by simpa [curvedLeftInv] using hy⟩
      · simp only [curvedLeftInv, Matrix.cons_val_zero, toFin2_apply]
        exact div_pos hx0 hf
      · simp only [curvedLeftInv, Matrix.cons_val_zero, toFin2_apply]
        exact (div_lt_one hf).mpr hx1
    · ext i; fin_cases i
      · simp only [curvedLeftMap, curvedLeftInv, Matrix.cons_val_zero, Matrix.cons_val_one,
          toFin2_apply]
        exact div_mul_cancel₀ _ hf.ne'
      · simp [curvedLeftMap, curvedLeftInv]

private lemma curved_openCell_one_eq :
    ofFin2 '' (curvedRightMap '' openUnitSquare2D) =
      {x : Plane | x 1 ∈ Ioo (0 : ℝ) 1 ∧
        1 + (1 / 2 : ℝ) * x 1 * (1 - x 1) < x 0 ∧ x 0 < 2} := by
  ext x; constructor
  · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    rw [mem_openUnitSquare2D_iff] at hξ
    have hf : 0 < 1 - (1 / 2 : ℝ) * ξ 1 * (1 - ξ 1) := by nlinarith [hξ.2.1, hξ.2.2]
    refine ⟨by simpa [curvedRightMap] using hξ.2, ?_, ?_⟩
    · simp only [ofFin2_apply, curvedRightMap, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hξ.1.1]
    · simp only [ofFin2_apply, curvedRightMap, Matrix.cons_val_zero]
      nlinarith [hξ.1.2]
  · rintro ⟨hy, hx0, hx1⟩
    have hf : 0 < 1 - (1 / 2 : ℝ) * x 1 * (1 - x 1) := by nlinarith [hy.1, hy.2]
    refine ⟨toFin2 x, ⟨curvedRightInv (toFin2 x), ?_, ?_⟩, ofFin2_toFin2 x⟩
    · rw [mem_openUnitSquare2D_iff]
      refine ⟨⟨?_, ?_⟩, by simpa [curvedRightInv] using hy⟩
      · simp only [curvedRightInv, Matrix.cons_val_zero, toFin2_apply]
        exact div_pos (by linarith) hf
      · simp only [curvedRightInv, Matrix.cons_val_zero, toFin2_apply]
        exact (div_lt_one hf).mpr (by linarith)
    · ext i; fin_cases i
      · simp only [Fin.zero_eta, curvedRightMap, curvedRightInv, Matrix.cons_val_zero,
          Matrix.cons_val_one, toFin2_apply, div_mul_cancel₀ _ hf.ne']
        ring
      · simp [curvedRightMap, curvedRightInv]

private def twoCellMap : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | ⟨0, _⟩ => curvedLeftMap
  | ⟨1, _⟩ => curvedRightMap

private def twoCellInv : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | ⟨0, _⟩ => curvedLeftInv
  | ⟨1, _⟩ => curvedRightInv

/-- A genuinely non-affine conforming two-cell curved quadrilateral mesh partitioning
`(0, 2) × (0, 1)` along the parabolic interior interface `x = 1 + (1/2) y (1 - y)`. -/
def curvedTwoCellMesh : CurvedQuadMesh where
  domain := ⟨openRect 0 2 0 1, isOpen_openRect 0 2 0 1⟩
  numCells := 2
  cellMap := twoCellMap
  cellInv := twoCellInv
  refOpen _ := stripOpen
  physOpen _ := stripOpen
  isOpen_refOpen _ := isOpen_stripOpen
  closedUnitSquare_subset_refOpen _ := closedUnitSquare2D_subset_stripOpen
  contDiffOn_cellMap k := by
    match k with
    | ⟨0, _⟩ => exact contDiff_curvedLeftMap.contDiffOn
    | ⟨1, _⟩ => exact contDiff_curvedRightMap.contDiffOn
  isOpen_physOpen _ := isOpen_stripOpen
  image_closedUnitSquare_subset_physOpen k := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [mem_closedUnitSquare2D_iff] at hξ
    match k with
    | ⟨0, _⟩ =>
      change (-1 / 2 : ℝ) < curvedLeftMap ξ 1 ∧ curvedLeftMap ξ 1 < 3 / 2
      simp only [curvedLeftMap, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by linarith [hξ.2.1], by linarith [hξ.2.2]⟩
    | ⟨1, _⟩ =>
      change (-1 / 2 : ℝ) < curvedRightMap ξ 1 ∧ curvedRightMap ξ 1 < 3 / 2
      simp only [curvedRightMap, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact ⟨by linarith [hξ.2.1], by linarith [hξ.2.2]⟩
  contDiffOn_cellInv k := by
    match k with
    | ⟨0, _⟩ => exact contDiffOn_curvedLeftInv
    | ⟨1, _⟩ => exact contDiffOn_curvedRightInv
  left_inv k ξ hξ := by
    match k with
    | ⟨0, _⟩ =>
      change curvedLeftInv (curvedLeftMap ξ) = ξ
      ext i; fin_cases i
      · simp only [Fin.zero_eta, curvedLeftInv, curvedLeftMap, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact mul_div_cancel_right₀ _ (leftFactor_pos hξ).ne'
      · simp [curvedLeftInv, curvedLeftMap]
    | ⟨1, _⟩ =>
      change curvedRightInv (curvedRightMap ξ) = ξ
      ext i; fin_cases i
      · simp only [Fin.zero_eta, curvedRightInv, curvedRightMap, Matrix.cons_val_zero,
          Matrix.cons_val_one, add_sub_cancel_left]
        exact mul_div_cancel_right₀ _ (rightFactor_pos hξ).ne'
      · simp [curvedRightInv, curvedRightMap]
  right_inv k x hx := by
    match k with
    | ⟨0, _⟩ =>
      change curvedLeftMap (curvedLeftInv x) = x
      ext i; fin_cases i
      · simp only [Fin.zero_eta, curvedLeftMap, curvedLeftInv, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact div_mul_cancel₀ _ (leftFactor_pos hx).ne'
      · simp [curvedLeftMap, curvedLeftInv]
    | ⟨1, _⟩ =>
      change curvedRightMap (curvedRightInv x) = x
      ext i; fin_cases i
      · simp only [Fin.zero_eta, curvedRightMap, curvedRightInv, Matrix.cons_val_zero,
          Matrix.cons_val_one, div_mul_cancel₀ _ (rightFactor_pos hx).ne']
        ring
      · simp [curvedRightMap, curvedRightInv]
  jacobianDet_pos k ξ hξ := by
    match k with
    | ⟨0, _⟩ =>
      change 0 < jacobianDet curvedLeftMap ξ
      rw [jacobianDet_def, jacobianMatrix_curvedLeftMap, Matrix.det_fin_two_of]
      linarith [leftFactor_pos hξ]
    | ⟨1, _⟩ =>
      change 0 < jacobianDet curvedRightMap ξ
      rw [jacobianDet_def, jacobianMatrix_curvedRightMap, Matrix.det_fin_two_of]
      linarith [rightFactor_pos hξ]
  openCell_subset_domain k := by
    match k with
    | ⟨0, _⟩ =>
      change ofFin2 '' (curvedLeftMap '' openUnitSquare2D) ⊆ openRect 0 2 0 1
      rw [curved_openCell_zero_eq, openRect_def]
      rintro x ⟨hy, hx0, hx1⟩; exact ⟨⟨hx0, by nlinarith [hy.1, hy.2]⟩, hy⟩
    | ⟨1, _⟩ =>
      change ofFin2 '' (curvedRightMap '' openUnitSquare2D) ⊆ openRect 0 2 0 1
      rw [curved_openCell_one_eq, openRect_def]
      rintro x ⟨hy, hx0, hx1⟩; exact ⟨⟨by nlinarith [hy.1, hy.2], hx1⟩, hy⟩
  openCell_disjoint := by
    intro k₁ k₂ hne
    match k₁, k₂ with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hne
    | ⟨0, _⟩, ⟨1, _⟩ =>
      change Disjoint (ofFin2 '' (curvedLeftMap '' openUnitSquare2D))
        (ofFin2 '' (curvedRightMap '' openUnitSquare2D))
      rw [curved_openCell_zero_eq, curved_openCell_one_eq]
      exact Set.disjoint_left.mpr fun x h0 h1 ↦ by linarith [h0.2.2, h1.2.1]
    | ⟨1, _⟩, ⟨0, _⟩ =>
      change Disjoint (ofFin2 '' (curvedRightMap '' openUnitSquare2D))
        (ofFin2 '' (curvedLeftMap '' openUnitSquare2D))
      rw [curved_openCell_zero_eq, curved_openCell_one_eq]
      exact Set.disjoint_left.mpr fun x h1 h0 ↦ by linarith [h0.2.2, h1.2.1]
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hne
  iUnion_openCell_ae_eq_domain := by
    change (⋃ k : Fin 2, ofFin2 '' (twoCellMap k '' openUnitSquare2D)) =ᵐ[volume] openRect 0 2 0 1
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : (⋃ k : Fin 2, ofFin2 '' (twoCellMap k '' openUnitSquare2D)) ⊆
          openRect 0 2 0 1 := by
        refine iUnion_subset fun k ↦ ?_
        match k with
        | ⟨0, _⟩ =>
          change ofFin2 '' (curvedLeftMap '' openUnitSquare2D) ⊆ openRect 0 2 0 1
          rw [curved_openCell_zero_eq, openRect_def]
          rintro x ⟨hy, hx0, hx1⟩; exact ⟨⟨hx0, by nlinarith [hy.1, hy.2]⟩, hy⟩
        | ⟨1, _⟩ =>
          change ofFin2 '' (curvedRightMap '' openUnitSquare2D) ⊆ openRect 0 2 0 1
          rw [curved_openCell_one_eq, openRect_def]
          rintro x ⟨hy, hx0, hx1⟩; exact ⟨⟨by nlinarith [hy.1, hy.2], hx1⟩, hy⟩
      rw [Set.sdiff_eq_empty.mpr hsub]; simp
    · have hsub : openRect 0 2 0 1 \ (⋃ k : Fin 2, ofFin2 '' (twoCellMap k '' openUnitSquare2D)) ⊆
          ofFin2 '' (curvedLeftMap '' (closedUnitSquare2D \ openUnitSquare2D)) := by
        intro x ⟨hx, hnot⟩
        have hnot0 : x ∉ ofFin2 '' (curvedLeftMap '' openUnitSquare2D) := fun h ↦
          hnot (mem_iUnion.mpr ⟨0, h⟩)
        have hnot1 : x ∉ ofFin2 '' (curvedRightMap '' openUnitSquare2D) := fun h ↦
          hnot (mem_iUnion.mpr ⟨1, h⟩)
        rw [curved_openCell_zero_eq] at hnot0
        rw [curved_openCell_one_eq] at hnot1
        rw [openRect_def] at hx
        have heq : x 0 = 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hnot0 ⟨hx.2, hx.1.1, hlt⟩
          · exact hnot1 ⟨hx.2, hgt, hx.1.2⟩
        refine ⟨toFin2 x, ⟨![1, x 1], ⟨?_, ?_⟩, ?_⟩, ofFin2_toFin2 x⟩
        · rw [mem_closedUnitSquare2D_iff]
          exact ⟨⟨zero_le_one, le_rfl⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩
        · rw [mem_openUnitSquare2D_iff]; simp
        · ext i; fin_cases i
          · simp [curvedLeftMap, heq]
          · simp [curvedLeftMap]
      refine measure_mono_null hsub ?_
      rw [image_ofFin2_eq_preimage_toFin2]
      have hpre : toFin2 ⁻¹' (curvedLeftMap '' (closedUnitSquare2D \ openUnitSquare2D)) =
          WithLp.ofLp ⁻¹' (curvedLeftMap '' (closedUnitSquare2D \ openUnitSquare2D)) := by
        ext x; simp only [mem_preimage, toFin2_def]; rfl
      rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding]
      exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (contDiff_curvedLeftMap.differentiable two_ne_zero).differentiableOn
        (MeasureTheory.ae_eq_set.mp openUnitSquare2D_ae_eq_closedUnitSquare2D).2
  numIntFaces := 1
  leftCell _ := 0
  leftEdge _ := 1
  rightCell _ := 1
  rightEdge _ := 3
  face_match _ t _ := by
    change curvedRightMap (edgeParam 3 (1 - t)) = curvedLeftMap (edgeParam 1 t)
    ext i; fin_cases i <;> simp [curvedRightMap, curvedLeftMap, edgeParam_one, edgeParam_three]
  leftSlot_inj f₁ f₂ _ := Subsingleton.elim f₁ f₂
  rightSlot_inj f₁ f₂ _ := Subsingleton.elim f₁ f₂
  left_right_disjoint _ _ h := by
    have := congrArg Prod.fst h; simp at this
  unpaired_on_boundary k e hL hR t ht := by
    change ofFin2 (twoCellMap k (edgeParam e t)) ∉ openRect 0 2 0 1
    rw [openRect_def]
    match k, e with
    | ⟨0, _⟩, ⟨0, _⟩ =>
      intro h; simp [twoCellMap, curvedLeftMap, edgeParam_zero] at h
    | ⟨0, _⟩, ⟨1, _⟩ => exact absurd rfl (hL 0)
    | ⟨0, _⟩, ⟨2, _⟩ =>
      intro h; simp [twoCellMap, curvedLeftMap, edgeParam_two] at h
    | ⟨0, _⟩, ⟨3, _⟩ =>
      intro h; simp [twoCellMap, curvedLeftMap, edgeParam_three] at h
    | ⟨1, _⟩, ⟨0, _⟩ =>
      intro h; simp [twoCellMap, curvedRightMap, edgeParam_zero] at h
    | ⟨1, _⟩, ⟨1, _⟩ =>
      intro h
      have h0 := h.1.2
      change (ofFin2 (curvedRightMap (edgeParam 1 t))) 0 < 2 at h0
      simp only [ofFin2_apply, curvedRightMap, edgeParam_one, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0
      linarith
    | ⟨1, _⟩, ⟨2, _⟩ =>
      intro h; simp [twoCellMap, curvedRightMap, edgeParam_two] at h
    | ⟨1, _⟩, ⟨3, _⟩ => exact absurd rfl (hR 0)
  intFace_mem_domain _ t ht := by
    change ofFin2 (curvedLeftMap (edgeParam 1 t)) ∈ openRect 0 2 0 1
    rw [openRect_def]
    refine ⟨?_, ?_⟩
    · simp only [mem_Ioo, ofFin2_apply, curvedLeftMap, edgeParam_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul]
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    · simp only [mem_Ioo, ofFin2_apply, curvedLeftMap, edgeParam_one, Matrix.cons_val_one]
      exact ht
  intFace_disjoint hne := absurd (Subsingleton.elim _ _) hne

/-- `curvedTwoCellMesh` is genuinely non-affine: cell `0` has a non-constant Jacobian matrix. -/
theorem curvedTwoCellMesh_nonAffine :
    ∃ k : Fin curvedTwoCellMesh.numCells,
      jacobianMatrix (curvedTwoCellMesh.cellMap k) ![0, 0] ≠
        jacobianMatrix (curvedTwoCellMesh.cellMap k) ![0, 1 / 2] := by
  refine ⟨⟨0, by decide⟩, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun h 0) 0
  change jacobianMatrix curvedLeftMap ![0, 0] 0 0 =
    jacobianMatrix curvedLeftMap ![0, 1 / 2] 0 0 at h00
  rw [jacobianMatrix_curvedLeftMap, jacobianMatrix_curvedLeftMap] at h00
  norm_num at h00

/-- A cellwise-`C¹` vector field on `curvedTwoCellMesh` that vanishes on cell `0` and equals the
parabolic interface tangent `((1/2)(1 - 2y), 1)` on cell `1`. -/
def curvedNormalContField (x : Plane) : Plane :=
  if x 0 < 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1) then 0
  else mkPlane ((1 / 2 : ℝ) * (1 - 2 * x 1)) 1

/-- Cellwise-`C¹` structure for `curvedNormalContField` on `curvedTwoCellMesh`. -/
def curvedNormalContCellwiseC1 : curvedTwoCellMesh.CellwiseC1Vec curvedNormalContField where
  cellVal k x := if k.val = 0 then 0 else mkPlane ((1 / 2 : ℝ) * (1 - 2 * x 1)) 1
  cellOpen _ := univ
  isOpen_cellOpen _ := isOpen_univ
  closedCell_subset _ := subset_univ _
  contDiffOn k := by
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte]; exact contDiffOn_const
    · simp only [hk, ↓reduceIte]
      have hc : ContDiff ℝ 1 (fun x : Plane ↦ mkPlane ((1 / 2 : ℝ) * (1 - 2 * x 1)) 1) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
        fin_cases i
        · change ContDiff ℝ 1 fun x : Plane ↦ (1 / 2 : ℝ) * (1 - 2 * x 1)
          have hp : ContDiff ℝ 1 (fun x : Plane ↦ x 1) :=
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
          exact contDiff_const.mul (contDiff_const.sub (contDiff_const.mul hp))
        · exact contDiff_const
      exact hc.contDiffOn
  eqOn_openCell k x hx := by
    rcases k with ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 := by
      have hk' : k < 2 := hk
      omega
    rcases hcases with rfl | rfl
    · rw [CurvedQuadMesh.openCell_def] at hx
      change x ∈ ofFin2 '' (curvedLeftMap '' openUnitSquare2D) at hx
      rw [curved_openCell_zero_eq] at hx
      change (0 : Plane) = curvedNormalContField x
      simp only [curvedNormalContField, hx.2.2, ↓reduceIte]
    · rw [CurvedQuadMesh.openCell_def] at hx
      change x ∈ ofFin2 '' (curvedRightMap '' openUnitSquare2D) at hx
      rw [curved_openCell_one_eq] at hx
      have hnot : ¬ (x 0 < 1 + (1 / 2 : ℝ) * x 1 * (1 - x 1)) := not_lt.mpr hx.2.1.le
      change mkPlane ((1 / 2 : ℝ) * (1 - 2 * x 1)) 1 = curvedNormalContField x
      simp only [curvedNormalContField, hnot, ↓reduceIte]

/-- `curvedNormalContField` has continuous normal flux across the parabolic curved interface, so it
belongs to `H(div; Ω)` by curved-mesh Proposition 1. -/
theorem curvedNormalContField_memHDiv :
    MemHDiv curvedTwoCellMesh.domain curvedNormalContField := by
  rw [curved_memHDiv_iff_zero_normal_jump curvedTwoCellMesh curvedNormalContCellwiseC1,
    CurvedQuadMesh.hasZeroNormalJump_iff]
  intro f t _
  rw [CurvedQuadMesh.faceTensorJump_def, CurvedQuadMesh.cellwiseC1Tensor_one_cellVal,
    CurvedQuadMesh.cellwiseC1Tensor_one_cellVal, matMulVec_one]
  have hL : curvedNormalContCellwiseC1.cellVal (curvedTwoCellMesh.leftCell f)
      (curvedTwoCellMesh.facePoint f t) = 0 := rfl
  rw [hL, inner_zero_left, zero_sub, neg_eq_zero]
  rw [CurvedQuadMesh.faceNormal_def, physEdgeOutwardNormal_def, ofFin2_smul, inner_smul_right]
  have hdot : ⟪curvedNormalContCellwiseC1.cellVal (curvedTwoCellMesh.rightCell f)
        (curvedTwoCellMesh.facePoint f t),
      ofFin2 (rotCW (jacobianMatrix (curvedTwoCellMesh.cellMap (curvedTwoCellMesh.leftCell f))
        (edgeParam (curvedTwoCellMesh.leftEdge f) t) *ᵥ
        refEdgeTangent (curvedTwoCellMesh.leftEdge f)))⟫_ℝ = 0 := by
    have hpt1 : (curvedTwoCellMesh.facePoint f t) 1 = t := by
      rw [CurvedQuadMesh.facePoint_def]
      change ofFin2 (curvedLeftMap (edgeParam 1 t)) 1 = t
      simp [curvedLeftMap, edgeParam_one]
    have hvel : jacobianMatrix (curvedTwoCellMesh.cellMap (curvedTwoCellMesh.leftCell f))
        (edgeParam (curvedTwoCellMesh.leftEdge f) t) *ᵥ
        refEdgeTangent (curvedTwoCellMesh.leftEdge f) = ![(1 / 2 : ℝ) * (1 - 2 * t), 1] := by
      change jacobianMatrix curvedLeftMap (edgeParam 1 t) *ᵥ refEdgeTangent 1 = _
      rw [jacobianMatrix_curvedLeftMap]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, edgeParam_one, refEdgeTangent_one]
    rw [hvel, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, ofFin2_apply]
    change (rotCW ![(1 / 2 : ℝ) * (1 - 2 * t), 1] 0) *
        (mkPlane ((1 / 2 : ℝ) * (1 - 2 * (curvedTwoCellMesh.facePoint f t) 1)) 1 0) +
      (rotCW ![(1 / 2 : ℝ) * (1 - 2 * t), 1] 1) *
        (mkPlane ((1 / 2 : ℝ) * (1 - 2 * (curvedTwoCellMesh.facePoint f t) 1)) 1 1) = 0
    rw [hpt1, rotCW_apply_zero, rotCW_apply_one]
    simp
  rw [hdot, mul_zero]

/-- On the non-affine curved two-cell mesh, `curvedNormalContField` belongs to `H(div; Ω)` yet
fails `∇v : E ∈ L²(Ω)` for the symmetric positive-definite Eddington matrix
`anisotropicEddingtonMatrix`. -/
theorem curvedNormalContField_not_memHGradContract :
    ¬ MemHGradContract curvedTwoCellMesh.domain (fun _ ↦ anisotropicEddingtonMatrix)
        (classicalTensorDiv (fun _ ↦ anisotropicEddingtonMatrix)) curvedNormalContField := by
  let hE : curvedTwoCellMesh.CellwiseC1Tensor (fun _ ↦ anisotropicEddingtonMatrix) :=
    { cellVal := fun _ _ ↦ anisotropicEddingtonMatrix
      cellOpen := fun _ ↦ univ
      isOpen_cellOpen := fun _ ↦ isOpen_univ
      closedCell_subset := fun _ ↦ subset_univ _
      contDiffOn := fun _ _ _ ↦ contDiffOn_const
      eqOn_openCell := fun _ _ _ ↦ rfl }
  rw [curved_memHGradContract_iff_zero_tensor_jump curvedTwoCellMesh hE curvedNormalContCellwiseC1,
    CurvedQuadMesh.hasZeroTensorJump_iff]
  intro hzero
  let f₀ : Fin curvedTwoCellMesh.numIntFaces := ⟨0, by decide⟩
  have hmid := hzero f₀ (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [CurvedQuadMesh.faceTensorJump_def] at hmid
  have hL : curvedNormalContCellwiseC1.cellVal (curvedTwoCellMesh.leftCell f₀)
      (curvedTwoCellMesh.facePoint f₀ (1 / 2)) = 0 := rfl
  rw [hL, inner_zero_left, zero_sub, neg_eq_zero] at hmid
  have hpt1 : (curvedTwoCellMesh.facePoint f₀ (1 / 2)) 1 = (1 / 2 : ℝ) := by
    rw [CurvedQuadMesh.facePoint_def]
    change ofFin2 (curvedLeftMap (edgeParam 1 (1 / 2))) 1 = 1 / 2
    simp [curvedLeftMap, edgeParam_one]
  have hvel : jacobianMatrix (curvedTwoCellMesh.cellMap (curvedTwoCellMesh.leftCell f₀))
      (edgeParam (curvedTwoCellMesh.leftEdge f₀) (1 / 2)) *ᵥ
      refEdgeTangent (curvedTwoCellMesh.leftEdge f₀) = ![0, 1] := by
    change jacobianMatrix curvedLeftMap (edgeParam 1 (1 / 2)) *ᵥ refEdgeTangent 1 = _
    rw [jacobianMatrix_curvedLeftMap]
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, edgeParam_one, refEdgeTangent_one]
  have hspd : physEdgeSpeed (curvedTwoCellMesh.cellMap (curvedTwoCellMesh.leftCell f₀))
      (curvedTwoCellMesh.leftEdge f₀) (1 / 2) = 1 := by
    rw [physEdgeSpeed_def, hvel]; simp [dotProduct, Fin.sum_univ_two]
  have hnrm : curvedTwoCellMesh.faceNormal f₀ (1 / 2) = mkPlane 1 0 := by
    rw [CurvedQuadMesh.faceNormal_def, physEdgeOutwardNormal_def, hspd, hvel]
    ext i; fin_cases i <;> simp [rotCW_apply_zero, rotCW_apply_one]
  rw [hnrm] at hmid
  have hval : ⟪curvedNormalContCellwiseC1.cellVal (curvedTwoCellMesh.rightCell f₀)
      (curvedTwoCellMesh.facePoint f₀ (1 / 2)),
      matMulVec (hE.cellVal (curvedTwoCellMesh.rightCell f₀)
        (curvedTwoCellMesh.facePoint f₀ (1 / 2))) (mkPlane 1 0)⟫_ℝ = (1 / 4 : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change (matMulVec anisotropicEddingtonMatrix (mkPlane 1 0) 0) *
        (mkPlane ((1 / 2 : ℝ) * (1 - 2 * (curvedTwoCellMesh.facePoint f₀ (1 / 2)) 1)) 1 0) +
      (matMulVec anisotropicEddingtonMatrix (mkPlane 1 0) 1) *
        (mkPlane ((1 / 2 : ℝ) * (1 - 2 * (curvedTwoCellMesh.facePoint f₀ (1 / 2)) 1)) 1 1) = 1 / 4
    rw [hpt1]
    simp [matMulVec_apply, Fin.sum_univ_two]
  linarith

end CurvedTwoCellWitness

end Papers.arxiv_2301_04758

end
