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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2301_04758.MeshFaceLocalization

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conformity Propositions for $H(\mathrm{div})$ and Tensor-Weighted Contractions

This module proves Propositions 1 and 2 from Samuel Olivier and Terry S. Haut, *High-Order Mixed
Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`, Section 3.3
 and Section 5.1 ) for cellwise-$C^1$ tensor fields
(`CellwiseC1Tensor`), proves that vanishing row-normal jumps characterize row-wise
$H(\mathrm{div})$ regularity (`hasZeroRowNormalJump_iff_rows_memHDiv`,
`hasWeakDivOn_row_of_hasZeroRowNormalJump`), establishes global continuity sufficiency for
row-wise-$H(\mathrm{div})$ tensors (`continuous_memHGradContract`), and provides concrete
separation witnesses for constant, spatially varying, and genuinely discontinuous
row-wise-$H(\mathrm{div})$ symmetric positive-definite Eddington tensors.

## Main declarations

* **Proposition 2**:
  `Papers.arxiv_2301_04758.hasWeakGradContractOn_of_zero_tensor_jump`,
  `Papers.arxiv_2301_04758.zero_tensor_jump_of_hasWeakGradContractOn`,
  `Papers.arxiv_2301_04758.memHGradContract_iff_zero_tensor_jump`
* **Proposition 1**:
  `Papers.arxiv_2301_04758.smoothTensorOn_one`,
  `Papers.arxiv_2301_04758.hasWeakDivOn_of_zero_normal_jump`,
  `Papers.arxiv_2301_04758.zero_normal_jump_of_hasWeakDivOn`,
  `Papers.arxiv_2301_04758.memHDiv_iff_zero_normal_jump`
* **Row-wise $H(\mathrm{div})$ tensor regularity**:
  `Papers.arxiv_2301_04758.hasZeroRowNormalJump_iff_rows_memHDiv`,
  `Papers.arxiv_2301_04758.hasWeakDivOn_row_of_hasZeroRowNormalJump`
* **Continuity sufficiency**: `Papers.arxiv_2301_04758.continuous_memHGradContract`
* **Concrete `RT₀` vs. Eddington-tensor separation witnesses** (constant, spatially varying, and
  discontinuous row-wise-$H(\mathrm{div})$ SPD tensors with nonzero tensor divergence):
  `Papers.arxiv_2301_04758.twoCellMesh`, `Papers.arxiv_2301_04758.rt0WitnessField`,
  `Papers.arxiv_2301_04758.rt0WitnessCellwiseC1`,
  `Papers.arxiv_2301_04758.anisotropicEddingtonMatrix`,
  `Papers.arxiv_2301_04758.anisotropicEddingtonMatrix_posDef`,
  `Papers.arxiv_2301_04758.anisotropicEddingtonSmooth`,
  `Papers.arxiv_2301_04758.rt0WitnessField_memHDiv`,
  `Papers.arxiv_2301_04758.rt0WitnessField_vertTensorJump_ne_zero`,
  `Papers.arxiv_2301_04758.rt0WitnessField_not_memHGradContract`,
  `Papers.arxiv_2301_04758.varyingEddingtonTensor`,
  `Papers.arxiv_2301_04758.varyingEddingtonTensor_posDef`,
  `Papers.arxiv_2301_04758.varyingEddingtonSmooth`,
  `Papers.arxiv_2301_04758.classicalTensorDiv_varyingEddingtonTensor`,
  `Papers.arxiv_2301_04758.classicalTensorDiv_varyingEddingtonTensor_ne_zero`,
  `Papers.arxiv_2301_04758.idCellwiseC1`,
  `Papers.arxiv_2301_04758.id_memHGradContract_varyingEddington`,
  `Papers.arxiv_2301_04758.rt0WitnessField_not_memHGradContract_varyingEddington`,
  `Papers.arxiv_2301_04758.discontHDivEddington`,
  `Papers.arxiv_2301_04758.discontHDivEddington_not_continuous`,
  `Papers.arxiv_2301_04758.discontHDivEddington_posDef`,
  `Papers.arxiv_2301_04758.discontHDivEddingtonCellwiseC1`,
  `Papers.arxiv_2301_04758.discontHDivEddington_hasZeroRowNormalJump`,
  `Papers.arxiv_2301_04758.discontHDivEddington_rows_memHDiv`,
  `Papers.arxiv_2301_04758.classicalTensorDiv_discontHDivEddington_ne_zero`,
  `Papers.arxiv_2301_04758.id_memHGradContract_discontHDivEddington`,
  `Papers.arxiv_2301_04758.rt0WitnessField_not_memHGradContract_discontHDivEddington`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 3.3 (lines 341–397, Proposition 1, ):
    `hasWeakDivOn_of_zero_normal_jump`, `zero_normal_jump_of_hasWeakDivOn`,
    `memHDiv_iff_zero_normal_jump`.
  * Section 5.1 (lines 549–597, Proposition 2, , ):
    `hasWeakGradContractOn_of_zero_tensor_jump`, `zero_tensor_jump_of_hasWeakGradContractOn`,
    `memHGradContract_iff_zero_tensor_jump`, `hasZeroRowNormalJump_iff_rows_memHDiv`,
    `hasWeakDivOn_row_of_hasZeroRowNormalJump`.
  * Section 5.1 (lines 598–610): incompatibility of standard Raviart–Thomas fields with general
    Eddington tensors and sufficiency of globally continuous fields
    (`continuous_memHGradContract`, separation witnesses including `discontHDivEddington`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix

/-! ### Tensor-weighted contraction and `H(div)` conformity -/

section MainPropositions

/-- On a 2D rectangular mesh `ℳ`, if `S` is cellwise-`C¹`, `v` is cellwise-`C¹`, and
`[[v · S n]] = 0` on every interior face, then `v` admits a square-integrable weak tensor-gradient
contraction equal to the broken contraction `∇_h v : S`. -/
theorem hasWeakGradContractOn_of_zero_tensor_jump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v)
    (hjump : ℳ.HasZeroTensorJump hS hv) :
    HasWeakGradContractOn ℳ.domain S (classicalTensorDiv S) v (ℳ.brokenGradContract S v) := by
  refine ⟨hv.memLp_two, ℳ.memLp_two_brokenGradContract hS hv, fun u ↦ ?_⟩
  have hibp := ℳ.mesh_tensor_ibp hS hv u
  have hJ : ℳ.interiorFaceJumpIntegral hS hv u = 0 := by
    rw [RectMesh.interiorFaceJumpIntegral_def]
    have hV : (∑ i : Fin (ℳ.nx - 1), ∑ j : Fin ℳ.ny,
        ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [intervalIntegral.integral_of_le (ℳ.yNode_castSucc_lt_succ j).le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by simp [hjump.1 i j y hy]
    have hH : (∑ i : Fin ℳ.nx, ∑ j : Fin (ℳ.ny - 1),
        ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [intervalIntegral.integral_of_le (ℳ.xNode_castSucc_lt_succ i).le,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hjump.2 i j x hx]
    rw [hV, hH, add_zero]
  linarith

/-- If `v` is cellwise-`C¹` on `ℳ` and admits a square-integrable weak tensor-gradient contraction
`w ∈ L²(Ω)` against a cellwise-`C¹` tensor `S`, then `w =ᵐ ∇_h v : S` on `Ω` and `[[v · S n]] = 0`
on every interior face. -/
theorem zero_tensor_jump_of_hasWeakGradContractOn (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) {w : Plane → ℝ}
    (hw : HasWeakGradContractOn ℳ.domain S (classicalTensorDiv S) v w) :
    w =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenGradContract S v ∧
      ℳ.HasZeroTensorJump hS hv := by
  have hae_cell : ∀ i j, w =ᵐ[volume.restrict (ℳ.openCell i j)] ℳ.brokenGradContract S v := by
    intro i j
    let O : Opens Plane := ⟨ℳ.openCell i j, isOpen_openRect _ _ _ _⟩
    have hsub : (O : Set Plane) ⊆ (ℳ.domain : Set Plane) := ℳ.openCell_subset_domain i j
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
      have hibp := ℳ.mesh_tensor_ibp hS hv u'
      have hu_out : ∀ p : Plane, p ∉ ℳ.openCell i j → u' p = 0 := fun p hp ↦ u.zero_on_compl hp
      have hJ : ℳ.interiorFaceJumpIntegral hS hv u' = 0 := by
        rw [RectMesh.interiorFaceJumpIntegral_def]
        have hV : (∑ a : Fin (ℳ.nx - 1), ∑ b : Fin ℳ.ny,
            ∫ y in ℳ.yNode b.castSucc..ℳ.yNode b.succ,
              ℳ.vertTensorJump hS hv a b y *
                u' (mkPlane (ℳ.xNode ⟨a.val + 1, by omega⟩) y)) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          have hfn : ∀ y, ℳ.vertTensorJump hS hv a b y *
              u' (mkPlane (ℳ.xNode ⟨a.val + 1, by omega⟩) y) = 0 := fun y ↦ by
            have hnot : mkPlane (ℳ.xNode ⟨a.val + 1, by omega⟩) y ∉ ℳ.openCell i j := by
              intro hm; have hm0 := hm.1; simp only [mkPlane_apply_zero, mem_Ioo] at hm0
              rcases le_or_gt (a.val + 1) i.val with hle | hgt
              · have := ℳ.hx_strict.monotone (show ⟨a.val + 1, by omega⟩ ≤ i.castSucc by
                  simpa [Fin.le_iff_val_le_val] using hle); linarith [hm0.1]
              · have := ℳ.hx_strict.monotone (show i.succ ≤ ⟨a.val + 1, by omega⟩ by
                  simpa [Fin.le_iff_val_le_val] using hgt); linarith [hm0.2]
            simp [hu_out _ hnot]
          simp [hfn]
        have hH : (∑ a : Fin ℳ.nx, ∑ b : Fin (ℳ.ny - 1),
            ∫ x in ℳ.xNode a.castSucc..ℳ.xNode a.succ,
              ℳ.horizTensorJump hS hv a b x *
                u' (mkPlane x (ℳ.yNode ⟨b.val + 1, by omega⟩))) = 0 := by
          refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
          have hfn : ∀ x, ℳ.horizTensorJump hS hv a b x *
              u' (mkPlane x (ℳ.yNode ⟨b.val + 1, by omega⟩)) = 0 := fun x ↦ by
            have hnot : mkPlane x (ℳ.yNode ⟨b.val + 1, by omega⟩) ∉ ℳ.openCell i j := by
              intro hm; have hm1 := hm.2; simp only [mkPlane_apply_one, mem_Ioo] at hm1
              rcases le_or_gt (b.val + 1) j.val with hle | hgt
              · have := ℳ.hy_strict.monotone (show ⟨b.val + 1, by omega⟩ ≤ j.castSucc by
                  simpa [Fin.le_iff_val_le_val] using hle); linarith [hm1.1]
              · have := ℳ.hy_strict.monotone (show j.succ ≤ ⟨b.val + 1, by omega⟩ by
                  simpa [Fin.le_iff_val_le_val] using hgt); linarith [hm1.2]
            simp [hu_out _ hnot]
          simp [hfn]
        rw [hV, hH, add_zero]
      rw [hJ] at hibp
      have heq1 : (u' : Plane → ℝ) = (u : Plane → ℝ) := rfl
      rw [heq1] at hibp; linarith
    exact hw_O.ae_eq hbr_O
  have hae : w =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenGradContract S v := by
    rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain, EventuallyEq,
      ae_restrict_iUnion_iff]
    intro p; exact hae_cell p.1 p.2
  refine ⟨hae, ℳ.hasZeroTensorJump_of_interiorFaceJumpIntegral_eq_zero hS hv fun u ↦ ?_⟩
  have hibp := ℳ.mesh_tensor_ibp hS hv u
  have hweak := hw.2.2 u
  have hcompl1 : ∫ x, (u : Plane → ℝ) x * w x =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * w x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  have hcompl2 : ∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * ℳ.brokenGradContract S v x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  have hae_mul : (fun x ↦ (u : Plane → ℝ) x * w x) =ᵐ[volume.restrict (ℳ.domain : Set Plane)]
      fun x ↦ (u : Plane → ℝ) x * ℳ.brokenGradContract S v x :=
    hae.mono fun x hx ↦ by dsimp only; rw [hx]
  have hint_eq : (∫ x, (u : Plane → ℝ) x * w x) =
      ∫ x, (u : Plane → ℝ) x * ℳ.brokenGradContract S v x := by
    rw [hcompl1, hcompl2]
    exact setIntegral_congr_ae ℳ.domain.isOpen.measurableSet
      ((ae_restrict_iff' ℳ.domain.isOpen.measurableSet).mp hae_mul)
  linarith

/-- For a cellwise-`C¹` tensor `S` and cellwise-`C¹` vector field `v` on `ℳ`, `∇v : S ∈ L²(Ω)`
holds if and only if `[[v · S n]] = 0` on every interior face. -/
theorem memHGradContract_iff_zero_tensor_jump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) :
    MemHGradContract ℳ.domain S (classicalTensorDiv S) v ↔ ℳ.HasZeroTensorJump hS hv :=
  ⟨fun ⟨_, hw⟩ ↦ (zero_tensor_jump_of_hasWeakGradContractOn ℳ hS hv hw).2,
   fun hj ↦ ⟨ℳ.brokenGradContract S v, hasWeakGradContractOn_of_zero_tensor_jump ℳ hS hv hj⟩⟩

/-- Constant identity tensor `I` is smooth on every rectangular mesh. -/
def smoothTensorOn_one (ℳ : RectMesh) :
    ℳ.SmoothTensorOn (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) where
  nbhd := univ
  isOpen_nbhd := isOpen_univ
  closedDomain_subset := subset_univ _
  contDiffOn _ _ := contDiffOn_const

/-- If `v` is cellwise-`C¹` on `ℳ` and `[[v · n]] = 0` on every interior face, then `v ∈ H(div; Ω)`
with weak divergence equal to the broken divergence `∇_h · v`. -/
theorem hasWeakDivOn_of_zero_normal_jump (ℳ : RectMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v)
    (hjump : ℳ.HasZeroNormalJump hv) :
    HasWeakDivOn ℳ.domain v (ℳ.brokenDiv v) := by
  rw [hasWeakDivOn_iff_hasWeakGradContractOn_one]
  have h := hasWeakGradContractOn_of_zero_tensor_jump ℳ ℳ.cellwiseC1Tensor_one hv hjump
  have hdiv0 : classicalTensorDiv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 0 := by
    ext x i; simp
  have hbr : ℳ.brokenDiv v = ℳ.brokenGradContract (fun _ ↦ 1) v := by
    ext x; exact ℳ.brokenDiv_eq_brokenGradContract_one v x
  rw [hdiv0] at h; rwa [hbr]

/-- If `v` is cellwise-`C¹` on `ℳ` and admits a weak divergence `g ∈ L²(Ω)`, then `g =ᵐ ∇_h · v`
on `Ω` and `[[v · n]] = 0` on every interior face. -/
theorem zero_normal_jump_of_hasWeakDivOn (ℳ : RectMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) {g : Plane → ℝ}
    (hg : HasWeakDivOn ℳ.domain v g) :
    g =ᵐ[volume.restrict (ℳ.domain : Set Plane)] ℳ.brokenDiv v ∧
      ℳ.HasZeroNormalJump hv := by
  rw [hasWeakDivOn_iff_hasWeakGradContractOn_one] at hg
  have hdiv0 : classicalTensorDiv (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ ↦ 0 := by
    ext x i; simp
  rw [← hdiv0] at hg
  obtain ⟨hae, hj⟩ := zero_tensor_jump_of_hasWeakGradContractOn ℳ ℳ.cellwiseC1Tensor_one hv hg
  have hbr : ℳ.brokenDiv v = ℳ.brokenGradContract (fun _ ↦ 1) v := by
    ext x; exact ℳ.brokenDiv_eq_brokenGradContract_one v x
  exact ⟨hbr ▸ hae, hj⟩

/-- A cellwise-`C¹` vector field `v` on `ℳ` belongs to `H(div; Ω)` if and only if its normal
component is continuous across every interior face (`[[v · n]] = 0`). -/
theorem memHDiv_iff_zero_normal_jump (ℳ : RectMesh)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) :
    MemHDiv ℳ.domain v ↔ ℳ.HasZeroNormalJump hv :=
  ⟨fun ⟨_, hg⟩ ↦ (zero_normal_jump_of_hasWeakDivOn ℳ hv hg).2,
   fun hj ↦ ⟨ℳ.brokenDiv v, hasWeakDivOn_of_zero_normal_jump ℳ hv hj⟩⟩

private lemma hasZeroRowNormalJump_iff_forall_row_hasZeroNormalJump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S) :
    ℳ.HasZeroRowNormalJump hS ↔ ∀ a : Fin 2, ℳ.HasZeroNormalJump (hS.row a) := by
  simp only [RectMesh.hasZeroRowNormalJump_iff, RectMesh.hasZeroNormalJump_iff,
    RectMesh.vertTensorJump_def, RectMesh.horizTensorJump_def,
    RectMesh.CellwiseC1Tensor.row_cellVal, RectMesh.cellwiseC1Tensor_one_cellVal, matMulVec_one]
  have hinner : ∀ (T : Plane → Matrix (Fin 2) (Fin 2) ℝ) (a k : Fin 2) (p : Plane),
      ⟪tensorRow T a p, unitVec k⟫_ℝ = matMulVec (T p) (unitVec k) a := fun T a k p ↦ by
    rw [matMulVec_unitVec_apply, inner_unitVec_right, tensorRow_apply]
  simp_rw [hinner, sub_eq_zero]
  constructor
  · rintro ⟨hV, hH⟩ a
    exact ⟨fun i j y hy ↦ congrArg (fun z : Plane ↦ z a) (hV i j y hy),
           fun i j x hx ↦ congrArg (fun z : Plane ↦ z a) (hH i j x hx)⟩
  · intro h
    refine ⟨fun i j y hy ↦ ?_, fun i j x hx ↦ ?_⟩
    · ext a; exact (h a).1 i j y hy
    · ext a; exact (h a).2 i j x hx

/-- A cellwise-`C¹` tensor field has zero row-normal jumps across interior faces if and only if
each of its row vector fields belongs to `H(div; Ω)`. -/
theorem hasZeroRowNormalJump_iff_rows_memHDiv (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S) :
    ℳ.HasZeroRowNormalJump hS ↔ ∀ a : Fin 2, MemHDiv ℳ.domain (tensorRow S a) := by
  simp_rw [fun a ↦ memHDiv_iff_zero_normal_jump ℳ (hS.row a)]
  exact hasZeroRowNormalJump_iff_forall_row_hasZeroNormalJump ℳ hS

/-- When a cellwise-`C¹` tensor field has zero row-normal jumps across interior faces, each row
`a` has distributional weak divergence equal to the `a`-th component of `classicalTensorDiv S`. -/
theorem hasWeakDivOn_row_of_hasZeroRowNormalJump (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    (hS_row : ℳ.HasZeroRowNormalJump hS) (a : Fin 2) :
    HasWeakDivOn ℳ.domain (tensorRow S a) (fun x ↦ classicalTensorDiv S x a) := by
  have hweak := hasWeakDivOn_of_zero_normal_jump ℳ (hS.row a)
    ((hasZeroRowNormalJump_iff_forall_row_hasZeroNormalJump ℳ hS).mp hS_row a)
  have hae : ℳ.brokenDiv (tensorRow S a) =ᵐ[volume.restrict (ℳ.domain : Set Plane)]
      fun x ↦ classicalTensorDiv S x a := by
    rw [← Measure.restrict_congr_set ℳ.iUnion_openCell_ae_eq_domain, EventuallyEq,
      ae_restrict_iUnion_iff]
    rintro ⟨i, j⟩
    refine (ae_restrict_mem (isOpen_openRect _ _ _ _).measurableSet).mono fun x hx ↦ ?_
    have heq_row : (hS.row a).cellVal i j =ᶠ[𝓝 x] tensorRow S a :=
      Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hx)
        ((hS.row a).eqOn_openCell i j)
    have hdiff_cell : DifferentiableAt ℝ ((hS.row a).cellVal i j) x :=
      (((hS.row a).contDiffOn i j).differentiableOn one_ne_zero).differentiableAt
        ((hS.isOpen_cellOpen i j).mem_nhds
          (hS.closedCell_subset i j (openRect_subset_closedRect _ _ _ _ hx)))
    have hdiff : DifferentiableAt ℝ (tensorRow S a) x :=
      (hdiff_cell.hasFDerivAt.congr_of_eventuallyEq heq_row.symm).differentiableAt
    have hcoord : ∀ b : Fin 2, fderiv ℝ (fun y ↦ S y a b) x (unitVec b) =
        vecJacobian (tensorRow S a) x b b := fun b ↦ by
      have hc : fderiv ℝ (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) b) (tensorRow S a y)) x =
          (EuclideanSpace.proj (𝕜 := ℝ) b) ∘L fderiv ℝ (tensorRow S a) x :=
        ((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      change (fderiv ℝ (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) b) (tensorRow S a y)) x)
          (unitVec b) = _
      rw [hc]; rfl
    change vecJacobian (tensorRow S a) x 0 0 + vecJacobian (tensorRow S a) x 1 1 =
      classicalTensorDiv S x a
    rw [classicalTensorDiv_apply, Fin.sum_univ_two, hcoord 0, hcoord 1]
  refine ⟨hweak.1, hweak.2.1.ae_eq hae, fun u ↦ ?_⟩
  rw [← hweak.2.2 u]
  have hcompl1 : ∫ x, (u : Plane → ℝ) x * classicalTensorDiv S x a =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * classicalTensorDiv S x a :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  have hcompl2 : ∫ x, (u : Plane → ℝ) x * ℳ.brokenDiv (tensorRow S a) x =
      ∫ x in (ℳ.domain : Set Plane), (u : Plane → ℝ) x * ℳ.brokenDiv (tensorRow S a) x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [u.zero_on_compl hx]).symm
  rw [hcompl1, hcompl2]
  exact setIntegral_congr_ae ℳ.domain.isOpen.measurableSet
    ((ae_restrict_iff' ℳ.domain.isOpen.measurableSet).mp
      (hae.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]))

/-- Any globally continuous cellwise-`C¹` vector field `v` on `ℳ` has zero jump `[[v]] = 0` on
every interior face, hence satisfies both `v ∈ H(div; Ω)` and `∇v : S ∈ L²(Ω)` for every
cellwise-`C¹` row-wise-`H(div)` tensor `S`. -/
theorem continuous_memHGradContract (ℳ : RectMesh)
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : ℳ.CellwiseC1Tensor S)
    (hS_row : ℳ.HasZeroRowNormalJump hS)
    {v : Plane → Plane} (hv : ℳ.CellwiseC1Vec v) (hcont : Continuous v) :
    MemHDiv ℳ.domain v ∧ MemHGradContract ℳ.domain S (classicalTensorDiv S) v := by
  have heq_closed : ∀ i j, EqOn (hv.cellVal i j) v (ℳ.closedCell i j) := by
    intro i j x hx
    have hcl : ℳ.closedCell i j ⊆ closure (ℳ.openCell i j) := by
      intro p hp
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δx := min (ε / 4) ((ℳ.xNode i.succ - ℳ.xNode i.castSucc) / 4)
      let δy := min (ε / 4) ((ℳ.yNode j.succ - ℳ.yNode j.castSucc) / 4)
      have hδx : 0 < δx := by
        have := sub_pos.mpr (ℳ.xNode_castSucc_lt_succ i); positivity
      have hδy : 0 < δy := by
        have := sub_pos.mpr (ℳ.yNode_castSucc_lt_succ j); positivity
      let qx := if p 0 ≤ (ℳ.xNode i.castSucc + ℳ.xNode i.succ) / 2 then p 0 + δx else p 0 - δx
      let qy := if p 1 ≤ (ℳ.yNode j.castSucc + ℳ.yNode j.succ) / 2 then p 1 + δy else p 1 - δy
      have hδx_le : δx ≤ (ℳ.xNode i.succ - ℳ.xNode i.castSucc) / 4 := min_le_right _ _
      have hδy_le : δy ≤ (ℳ.yNode j.succ - ℳ.yNode j.castSucc) / 4 := min_le_right _ _
      have hpxl : ℳ.xNode i.castSucc ≤ p 0 := hp.1.1
      have hpxu : p 0 ≤ ℳ.xNode i.succ := hp.1.2
      have hpyl : ℳ.yNode j.castSucc ≤ p 1 := hp.2.1
      have hpyu : p 1 ≤ ℳ.yNode j.succ := hp.2.2
      have hqx_mem : qx ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ) := by
        dsimp only [qx]; split_ifs with h <;> exact ⟨by linarith, by linarith⟩
      have hqy_mem : qy ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ) := by
        dsimp only [qy]; split_ifs with h <;> exact ⟨by linarith, by linarith⟩
      refine ⟨mkPlane qx qy, ⟨by simpa using hqx_mem, by simpa using hqy_mem⟩, ?_⟩
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hx_diff : |p 0 - qx| ≤ ε / 4 := by
        dsimp only [qx]; split_ifs
        · rw [show p 0 - (p 0 + δx) = -δx by ring, abs_neg, abs_of_pos hδx]; exact min_le_left _ _
        · rw [show p 0 - (p 0 - δx) = δx by ring, abs_of_pos hδx]; exact min_le_left _ _
      have hy_diff : |p 1 - qy| ≤ ε / 4 := by
        dsimp only [qy]; split_ifs
        · rw [show p 1 - (p 1 + δy) = -δy by ring, abs_neg, abs_of_pos hδy]; exact min_le_left _ _
        · rw [show p 1 - (p 1 - δy) = δy by ring, abs_of_pos hδy]; exact min_le_left _ _
      have hsq : (p 0 - qx) ^ 2 + (p 1 - qy) ^ 2 < ε ^ 2 := by
        have h1 : (p 0 - qx) ^ 2 ≤ (ε / 4) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx_diff 2
        have h2 : (p 1 - qy) ^ 2 ≤ (ε / 4) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy_diff 2
        nlinarith
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
        mkPlane_apply_zero, mkPlane_apply_one]
      exact (Real.sqrt_lt' hε).mpr hsq
    have hcont_cell := (hv.contDiffOn i j).continuousOn.mono (hv.closedCell_subset i j)
    have hclosed := (isClosed_closedRect _ _ _ _).isClosed_eq hcont_cell hcont.continuousOn
    exact (hclosed.closure_subset_iff.mpr
      (fun y hy ↦ ⟨openRect_subset_closedRect _ _ _ _ hy, hv.eqOn_openCell i j hy⟩) (hcl hx)).2
  have hzero : ∀ {T : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hT : ℳ.CellwiseC1Tensor T),
      ℳ.HasZeroRowNormalJump hT → ℳ.HasZeroTensorJump hT hv := by
    intro T hT hT_row
    refine ⟨fun i j y hy ↦ ?_, fun i j x hx ↦ ?_⟩
    · let iL : Fin ℳ.nx := ⟨i.val, by omega⟩; let iR : Fin ℳ.nx := ⟨i.val + 1, by omega⟩
      have hnode : iR.castSucc = iL.succ := by ext; rfl
      have hL : mkPlane (ℳ.xNode iL.succ) y ∈ ℳ.closedCell iL j :=
        ⟨⟨(ℳ.xNode_castSucc_lt_succ iL).le, le_rfl⟩, Ioo_subset_Icc_self hy⟩
      have hR : mkPlane (ℳ.xNode iL.succ) y ∈ ℳ.closedCell iR j :=
        ⟨⟨hnode ▸ le_rfl, hnode ▸ (ℳ.xNode_castSucc_lt_succ iR).le⟩, Ioo_subset_Icc_self hy⟩
      have hrow : matMulVec (hT.cellVal iL j (mkPlane (ℳ.xNode iL.succ) y)) (unitVec 0) =
          matMulVec (hT.cellVal iR j (mkPlane (ℳ.xNode iL.succ) y)) (unitVec 0) :=
        hT_row.1 i j y hy
      rw [RectMesh.vertTensorJump_def]; dsimp only
      rw [heq_closed iL j hL, heq_closed iR j hR, hrow, sub_self]
    · let jB : Fin ℳ.ny := ⟨j.val, by omega⟩; let jT : Fin ℳ.ny := ⟨j.val + 1, by omega⟩
      have hnode : jT.castSucc = jB.succ := by ext; rfl
      have hB : mkPlane x (ℳ.yNode jB.succ) ∈ ℳ.closedCell i jB :=
        ⟨Ioo_subset_Icc_self hx, ⟨(ℳ.yNode_castSucc_lt_succ jB).le, le_rfl⟩⟩
      have hT' : mkPlane x (ℳ.yNode jB.succ) ∈ ℳ.closedCell i jT :=
        ⟨Ioo_subset_Icc_self hx, ⟨hnode ▸ le_rfl, hnode ▸ (ℳ.yNode_castSucc_lt_succ jT).le⟩⟩
      have hrow : matMulVec (hT.cellVal i jB (mkPlane x (ℳ.yNode jB.succ))) (unitVec 1) =
          matMulVec (hT.cellVal i jT (mkPlane x (ℳ.yNode jB.succ))) (unitVec 1) :=
        hT_row.2 i j x hx
      rw [RectMesh.horizTensorJump_def]; dsimp only
      rw [heq_closed i jB hB, heq_closed i jT hT', hrow, sub_self]
  exact ⟨(memHDiv_iff_zero_normal_jump ℳ hv).mpr
      (hzero ℳ.cellwiseC1Tensor_one ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩),
    (memHGradContract_iff_zero_tensor_jump ℳ hS hv).mpr (hzero hS hS_row)⟩

end MainPropositions

/-! ### Concrete RT₀ vs. Eddington-tensor separation witnesses -/

section SeparationWitness

/-- Two-element rectangular mesh on `Ω = (0, 2) × (0, 1)` with cells `K₀ = [0, 1] × [0, 1]` and
`K₁ = [1, 2] × [0, 1]` sharing the vertical interior face `{1} × (0, 1)`. -/
def twoCellMesh : RectMesh where
  nx := 2
  ny := 1
  hnx := by decide
  hny := by decide
  xNode := ![0, 1, 2]
  yNode := ![0, 1]
  hx_strict := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  hy_strict := by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all

/-- Explicit piecewise-constant `RT₀` vector field on `twoCellMesh`: `(1, 0)` on `x < 1` and
`(1, 1)` on `x ≥ 1`. -/
def rt0WitnessField (x : Plane) : Plane :=
  if x 0 < 1 then mkPlane 1 0 else mkPlane 1 1

/-- Cellwise-`C¹` witness for `rt0WitnessField` on `twoCellMesh`. -/
def rt0WitnessCellwiseC1 : twoCellMesh.CellwiseC1Vec rt0WitnessField where
  cellVal i _ _ := if i.val = 0 then mkPlane 1 0 else mkPlane 1 1
  cellOpen _ _ := univ
  isOpen_cellOpen _ _ := isOpen_univ
  closedCell_subset _ _ := subset_univ _
  contDiffOn _ _ := contDiffOn_const
  eqOn_openCell i _ x hx := by
    fin_cases i
    · have hxlt : x 0 < 1 := by
        simpa [twoCellMesh, RectMesh.openCell_def, openRect_def] using hx.1.2
      simp [rt0WitnessField, hxlt]
    · have hxgt : 1 < x 0 := by
        simpa [twoCellMesh, RectMesh.openCell_def, openRect_def] using hx.1.1
      simp [rt0WitnessField, not_lt.mpr hxgt.le]

/-- Explicit constant symmetric positive-definite Eddington tensor `E = !![1/2, 1/4; 1/4, 1/2]`. -/
def anisotropicEddingtonMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 : ℝ) / 2 else 1 / 4

/-- Entrywise formula for `anisotropicEddingtonMatrix`. -/
@[simp] theorem anisotropicEddingtonMatrix_apply (i j : Fin 2) :
    anisotropicEddingtonMatrix i j = if i = j then (1 : ℝ) / 2 else 1 / 4 := by rfl

/-- `anisotropicEddingtonMatrix` is symmetric positive definite (`PosDef`). -/
theorem anisotropicEddingtonMatrix_posDef : anisotropicEddingtonMatrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [anisotropicEddingtonMatrix],
    fun x hx ↦ ?_⟩
  have hval : star x ⬝ᵥ (anisotropicEddingtonMatrix *ᵥ x) =
      (x 0 ^ 2 + x 1 ^ 2) / 4 + (x 0 + x 1) ^ 2 / 4 := by
    simp only [anisotropicEddingtonMatrix, star_trivial, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Fin.sum_univ_two]
    norm_num; ring
  rw [hval]
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; apply hx; ext i; fin_cases i <;> simp [h]
  rcases hne with h0 | h1
  · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
  · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]

/-- The constant tensor field `x ↦ anisotropicEddingtonMatrix` is smooth on `twoCellMesh`. -/
def anisotropicEddingtonSmooth :
    twoCellMesh.SmoothTensorOn (fun _ ↦ anisotropicEddingtonMatrix) where
  nbhd := univ
  isOpen_nbhd := isOpen_univ
  closedDomain_subset := subset_univ _
  contDiffOn _ _ := contDiffOn_const

/-- The `RT₀` witness field belongs to `H(div; Ω)` by continuity of its normal component. -/
theorem rt0WitnessField_memHDiv : MemHDiv twoCellMesh.domain rt0WitnessField := by
  rw [memHDiv_iff_zero_normal_jump twoCellMesh rt0WitnessCellwiseC1]
  refine ⟨fun i j y _ ↦ ?_, fun _ j _ _ ↦ Fin.elim0 j⟩
  fin_cases i; fin_cases j
  simp only [RectMesh.vertTensorJump_def, RectMesh.cellwiseC1Tensor_one_cellVal,
    rt0WitnessCellwiseC1, ↓reduceIte, Nat.zero_add, matMulVec_one, unitVec_zero_eq,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, mkPlane_apply_zero,
    mkPlane_apply_one]
  norm_num

/-- The `RT₀` witness field has nonzero Eddington-weighted jump `[[v · E n]] = -1/4 ≠ 0` across
the interior face `{1} × (0, 1)`. -/
theorem rt0WitnessField_vertTensorJump_ne_zero (y : ℝ) :
    twoCellMesh.vertTensorJump anisotropicEddingtonSmooth.toCellwiseC1Tensor rt0WitnessCellwiseC1
      ⟨0, by decide⟩ ⟨0, by decide⟩ y = -1 / 4 := by
  rw [RectMesh.vertTensorJump_def]; dsimp only
  simp_rw [RectMesh.SmoothTensorOn.toCellwiseC1Tensor_cellVal]
  simp only [rt0WitnessCellwiseC1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matMulVec_apply, anisotropicEddingtonMatrix, Matrix.of_apply, unitVec_zero_eq,
    Fin.sum_univ_two, mkPlane_apply_zero, mkPlane_apply_one]
  norm_num

/-- Although `rt0WitnessField ∈ H(div; Ω)`, its weak contraction against the symmetric
positive-definite tensor `anisotropicEddingtonMatrix` does not belong to `L²(Ω)`. -/
theorem rt0WitnessField_not_memHGradContract :
    ¬ MemHGradContract twoCellMesh.domain (fun _ ↦ anisotropicEddingtonMatrix)
        (classicalTensorDiv (fun _ ↦ anisotropicEddingtonMatrix)) rt0WitnessField := by
  rw [memHGradContract_iff_zero_tensor_jump twoCellMesh
    anisotropicEddingtonSmooth.toCellwiseC1Tensor rt0WitnessCellwiseC1]
  intro hjump
  have h0 := hjump.1 ⟨0, by decide⟩ ⟨0, by decide⟩ (1 / 2)
    (by simp [twoCellMesh]; norm_num)
  rw [rt0WitnessField_vertTensorJump_ne_zero] at h0
  norm_num at h0

/-- Spatially varying symmetric `2 × 2` tensor field
$S(x) = \begin{pmatrix} \frac{1}{2} + \frac{1}{8} x_0 & \frac{1}{4} \\
\frac{1}{4} & \frac{1}{2} + \frac{1}{8} x_1 \end{pmatrix}$ with nonzero divergence. -/
def varyingEddingtonTensor (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 + x 0 / 8
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => 1 / 2 + x 1 / 8

/-- `varyingEddingtonTensor x` is symmetric positive definite on the nonnegative quadrant
(hence everywhere on `twoCellMesh`). -/
theorem varyingEddingtonTensor_posDef {x : Plane} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    (varyingEddingtonTensor x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [varyingEddingtonTensor],
    fun u hu ↦ ?_⟩
  have hval : star u ⬝ᵥ (varyingEddingtonTensor x *ᵥ u) =
      (u 0 ^ 2 + u 1 ^ 2) / 4 + (u 0 + u 1) ^ 2 / 4 +
        (x 0 / 8) * u 0 ^ 2 + (x 1 / 8) * u 1 ^ 2 := by
    simp only [varyingEddingtonTensor, star_trivial, dotProduct, Matrix.mulVec,
      Matrix.of_apply, Fin.sum_univ_two]
    ring
  rw [hval]
  have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h; push Not at h; apply hu; ext i; fin_cases i <;> simp [h]
  have hterm0 : 0 ≤ (x 0 / 8) * u 0 ^ 2 := by positivity
  have hterm1 : 0 ≤ (x 1 / 8) * u 1 ^ 2 := by positivity
  rcases hne with h0 | h1
  · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (u 1), sq_nonneg (u 0 + u 1)]
  · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 + u 1)]

/-- `varyingEddingtonTensor` is smooth on `twoCellMesh`. -/
def varyingEddingtonSmooth : twoCellMesh.SmoothTensorOn varyingEddingtonTensor where
  nbhd := univ
  isOpen_nbhd := isOpen_univ
  closedDomain_subset := subset_univ _
  contDiffOn i j := by
    fin_cases i <;> fin_cases j
    · change ContDiffOn ℝ 1
        (fun x : Plane ↦ (1 : ℝ) / 2 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) / (8 : ℝ)) univ
      exact (contDiff_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const (8 : ℝ))).contDiffOn
    · exact contDiffOn_const
    · exact contDiffOn_const
    · change ContDiffOn ℝ 1
        (fun x : Plane ↦ (1 : ℝ) / 2 + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) / (8 : ℝ)) univ
      exact (contDiff_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const (8 : ℝ))).contDiffOn

/-- The classical tensor divergence of `varyingEddingtonTensor` is identically `(1/8, 1/8)`. -/
theorem classicalTensorDiv_varyingEddingtonTensor (x : Plane) :
    classicalTensorDiv varyingEddingtonTensor x = mkPlane (1 / 8) (1 / 8) := by
  have hd_proj : ∀ (k : Fin 2) (v : Plane),
      fderiv ℝ (fun y : Plane ↦ (1 : ℝ) / 2 + y k / 8) x v = v k / 8 := fun k v ↦ by
    have hL : HasFDerivAt (fun y : Plane ↦ (1 : ℝ) / 2 + y k / 8)
        ((1 / 8 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) k : Plane →L[ℝ] ℝ)) x := by
      have h1 : HasFDerivAt (fun _ : Plane ↦ (1 : ℝ) / 2) (0 : Plane →L[ℝ] ℝ) x :=
        hasFDerivAt_const _ _
      have h2 : HasFDerivAt (fun y : Plane ↦ (1 / 8 : ℝ) * y k)
          ((1 / 8 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) k : Plane →L[ℝ] ℝ)) x :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul (1 / 8 : ℝ)
      have h12 := h1.fun_add h2
      rw [zero_add] at h12
      exact h12.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)
    rw [hL.fderiv]; simp [div_eq_inv_mul]
  ext i; fin_cases i
  · change classicalTensorDiv varyingEddingtonTensor x 0 = mkPlane (1 / 8) (1 / 8) 0
    rw [classicalTensorDiv_apply, Fin.sum_univ_two, mkPlane_apply_zero]
    change fderiv ℝ (fun y : Plane ↦ (1 : ℝ) / 2 + y 0 / 8) x (unitVec 0) +
        fderiv ℝ (fun _ : Plane ↦ (1 : ℝ) / 4) x (unitVec 1) = (1 : ℝ) / 8
    rw [hd_proj 0 (unitVec 0)]; simp [unitVec_zero_eq]
  · change classicalTensorDiv varyingEddingtonTensor x 1 = mkPlane (1 / 8) (1 / 8) 1
    rw [classicalTensorDiv_apply, Fin.sum_univ_two, mkPlane_apply_one]
    change fderiv ℝ (fun _ : Plane ↦ (1 : ℝ) / 4) x (unitVec 0) +
        fderiv ℝ (fun y : Plane ↦ (1 : ℝ) / 2 + y 1 / 8) x (unitVec 1) = (1 : ℝ) / 8
    rw [hd_proj 1 (unitVec 1)]; simp [unitVec_one_eq]

/-- `varyingEddingtonTensor` has nonzero classical tensor divergence everywhere on `Plane`. -/
theorem classicalTensorDiv_varyingEddingtonTensor_ne_zero (x : Plane) :
    classicalTensorDiv varyingEddingtonTensor x ≠ 0 := by
  intro h0
  have h := congrArg (fun p : Plane ↦ p 0) (classicalTensorDiv_varyingEddingtonTensor x ▸ h0)
  simp [mkPlane_apply_zero] at h

/-- The identity field `x ↦ x` is cellwise-`C¹` on `twoCellMesh`. -/
def idCellwiseC1 : twoCellMesh.CellwiseC1Vec id where
  cellVal _ _ := id
  cellOpen _ _ := univ
  isOpen_cellOpen _ _ := isOpen_univ
  closedCell_subset _ _ := subset_univ _
  contDiffOn _ _ := contDiff_id.contDiffOn
  eqOn_openCell _ _ _ _ := rfl

/-- Non-vacuous positive witness with a spatially varying SPD tensor and nonzero divergence: the
globally continuous field `id` satisfies `MemHGradContract`. -/
theorem id_memHGradContract_varyingEddington :
    MemHGradContract twoCellMesh.domain varyingEddingtonTensor
      (classicalTensorDiv varyingEddingtonTensor) id :=
  (continuous_memHGradContract twoCellMesh varyingEddingtonSmooth.toCellwiseC1Tensor
    varyingEddingtonSmooth.hasZeroRowNormalJump idCellwiseC1 continuous_id).2

/-- Non-vacuous negative witness with a spatially varying SPD tensor and nonzero divergence:
`rt0WitnessField` fails `MemHGradContract`. -/
theorem rt0WitnessField_not_memHGradContract_varyingEddington :
    ¬ MemHGradContract twoCellMesh.domain varyingEddingtonTensor
        (classicalTensorDiv varyingEddingtonTensor) rt0WitnessField := by
  rw [memHGradContract_iff_zero_tensor_jump twoCellMesh
    varyingEddingtonSmooth.toCellwiseC1Tensor rt0WitnessCellwiseC1]
  intro hjump
  have h0 := hjump.1 ⟨0, by decide⟩ ⟨0, by decide⟩ (1 / 2)
    (by simp [twoCellMesh]; norm_num)
  rw [RectMesh.vertTensorJump_def] at h0; dsimp only at h0
  simp_rw [RectMesh.SmoothTensorOn.toCellwiseC1Tensor_cellVal] at h0
  simp only [rt0WitnessCellwiseC1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    matMulVec_apply, varyingEddingtonTensor, Matrix.of_apply, unitVec_zero_eq, Fin.sum_univ_two,
    mkPlane_apply_zero, mkPlane_apply_one, twoCellMesh] at h0
  norm_num at h0

/-- Genuinely discontinuous symmetric `2 × 2` tensor field on `twoCellMesh` whose `(1, 1)` entry
jumps across `{x₀ = 1}` while its normal trace `S e₀` remains continuous across `{x₀ = 1}`. -/
def discontHDivEddington (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 2 + x 0 / 8
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => if x 0 < 1 then 1 / 2 + x 1 / 8 else 3 / 4 + x 1 / 8

/-- Definitional unfolding of `discontHDivEddington`. -/
theorem discontHDivEddington_def (x : Plane) :
    discontHDivEddington x = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / 2 + x 0 / 8
      | 0, 1 => 1 / 4
      | 1, 0 => 1 / 4
      | 1, 1 => if x 0 < 1 then 1 / 2 + x 1 / 8 else 3 / 4 + x 1 / 8 := by rfl

/-- `discontHDivEddington` is not continuous on `Plane` due to the jump across `x₀ = 1`. -/
theorem discontHDivEddington_not_continuous : ¬ Continuous discontHDivEddington := by
  intro hc
  have h11 : Continuous (fun t : ℝ ↦ discontHDivEddington (mkPlane t 0) 1 1) := by
    have hmk : Continuous (fun t : ℝ ↦ mkPlane t 0) := by
      simp_rw [mkPlane_def]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun k ↦ by fin_cases k <;> [exact continuous_id; exact continuous_const])
    exact ((continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))).comp (hc.comp hmk)
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (h11.continuousAt (x := (1 : ℝ)))
    (1 / 8) (by norm_num)
  have hlt : dist (1 - δ / 2) (1 : ℝ) < δ := by
    rw [Real.dist_eq, show (1 - δ / 2) - 1 = -(δ / 2) by ring, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hval := hclose hlt
  have hleft : discontHDivEddington (mkPlane (1 - δ / 2) 0) 1 1 = 1 / 2 := by
    have hlt1 : 1 - δ / 2 < 1 := by linarith
    simp [discontHDivEddington, hlt1]
  have hright : discontHDivEddington (mkPlane 1 0) 1 1 = 3 / 4 := by
    simp [discontHDivEddington]
  rw [hleft, hright, Real.dist_eq] at hval
  norm_num at hval

/-- `discontHDivEddington x` is symmetric positive definite on the nonnegative quadrant (hence
everywhere on `twoCellMesh`). -/
theorem discontHDivEddington_posDef {x : Plane} (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) :
    (discontHDivEddington x).PosDef := by
  by_cases hlt : x 0 < 1
  · have heq : discontHDivEddington x = varyingEddingtonTensor x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [discontHDivEddington, varyingEddingtonTensor,
        hlt]
    rw [heq]; exact varyingEddingtonTensor_posDef hx0 hx1
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [discontHDivEddington],
      fun u hu ↦ ?_⟩
    have hval : star u ⬝ᵥ (discontHDivEddington x *ᵥ u) =
        (u 0 ^ 2 + u 1 ^ 2) / 4 + (u 0 + u 1) ^ 2 / 4 +
          (x 0 / 8) * u 0 ^ 2 + (x 1 / 8) * u 1 ^ 2 + (1 / 4) * u 1 ^ 2 := by
      simp only [discontHDivEddington, hlt, ↓reduceIte, star_trivial, dotProduct, Matrix.mulVec,
        Matrix.of_apply, Fin.sum_univ_two]
      ring
    rw [hval]
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h; apply hu; ext i; fin_cases i <;> simp [h]
    have hterm0 : 0 ≤ (x 0 / 8) * u 0 ^ 2 := by positivity
    have hterm1 : 0 ≤ (x 1 / 8) * u 1 ^ 2 := by positivity
    have hterm2 : 0 ≤ (1 / 4 : ℝ) * u 1 ^ 2 := by positivity
    rcases hne with h0 | h1
    · have := sq_pos_of_ne_zero h0; nlinarith [sq_nonneg (u 1), sq_nonneg (u 0 + u 1)]
    · have := sq_pos_of_ne_zero h1; nlinarith [sq_nonneg (u 0), sq_nonneg (u 0 + u 1)]

/-- Cellwise-`C¹` witness for `discontHDivEddington` on `twoCellMesh`. -/
def discontHDivEddingtonCellwiseC1 : twoCellMesh.CellwiseC1Tensor discontHDivEddington where
  cellVal i _ x := Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 1 / 2 + x 0 / 8
    | 0, 1 => 1 / 4
    | 1, 0 => 1 / 4
    | 1, 1 => if i.val = 0 then 1 / 2 + x 1 / 8 else 3 / 4 + x 1 / 8
  cellOpen _ _ := univ
  isOpen_cellOpen _ _ := isOpen_univ
  closedCell_subset _ _ := subset_univ _
  contDiffOn i _ a b := by
    fin_cases a <;> fin_cases b
    · change ContDiffOn ℝ 1
        (fun x : Plane ↦ (1 : ℝ) / 2 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) x) / (8 : ℝ)) univ
      exact (contDiff_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const (8 : ℝ))).contDiffOn
    · exact contDiffOn_const
    · exact contDiffOn_const
    · fin_cases i
      · change ContDiffOn ℝ 1
          (fun x : Plane ↦ (1 : ℝ) / 2 + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) / (8 : ℝ))
          univ
        exact (contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const (8 : ℝ))).contDiffOn
      · change ContDiffOn ℝ 1
          (fun x : Plane ↦ (3 : ℝ) / 4 + (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) x) / (8 : ℝ))
          univ
        exact (contDiff_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const (8 : ℝ))).contDiffOn
  eqOn_openCell i _ x hx := by
    fin_cases i
    · have hxlt : x 0 < 1 := by
        simpa [twoCellMesh, RectMesh.openCell_def, openRect_def] using hx.1.2
      ext a b; fin_cases a <;> fin_cases b <;> simp [discontHDivEddington, hxlt]
    · have hxgt : 1 < x 0 := by
        simpa [twoCellMesh, RectMesh.openCell_def, openRect_def] using hx.1.1
      ext a b; fin_cases a <;> fin_cases b <;> simp [discontHDivEddington, not_lt.mpr hxgt.le]

/-- `discontHDivEddington` has zero row-normal jump across every interior face of `twoCellMesh`. -/
theorem discontHDivEddington_hasZeroRowNormalJump :
    twoCellMesh.HasZeroRowNormalJump discontHDivEddingtonCellwiseC1 := by
  refine ⟨fun i j y _ ↦ ?_, fun _ j _ _ ↦ Fin.elim0 j⟩
  fin_cases i; fin_cases j; ext a; fin_cases a <;>
    simp [discontHDivEddingtonCellwiseC1]

/-- Every row of `discontHDivEddington` belongs to `H(div; Ω)` on `twoCellMesh`. -/
theorem discontHDivEddington_rows_memHDiv :
    ∀ a : Fin 2, MemHDiv twoCellMesh.domain (tensorRow discontHDivEddington a) :=
  (hasZeroRowNormalJump_iff_rows_memHDiv twoCellMesh discontHDivEddingtonCellwiseC1).mp
    discontHDivEddington_hasZeroRowNormalJump

/-- `discontHDivEddington` has nonzero classical tensor divergence on the left open cell of
`twoCellMesh`. -/
theorem classicalTensorDiv_discontHDivEddington_ne_zero :
    ∀ x ∈ twoCellMesh.openCell ⟨0, by decide⟩ ⟨0, by decide⟩,
      classicalTensorDiv discontHDivEddington x ≠ 0 := by
  intro x hx
  have heq_open : EqOn discontHDivEddington varyingEddingtonTensor
      (twoCellMesh.openCell ⟨0, by decide⟩ ⟨0, by decide⟩) := fun y hy ↦ by
    have hylt : y 0 < 1 := by
      simpa [twoCellMesh, RectMesh.openCell_def, openRect_def] using hy.1.2
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [discontHDivEddington, varyingEddingtonTensor, hylt]
  have hdiv : classicalTensorDiv discontHDivEddington x =
      classicalTensorDiv varyingEddingtonTensor x := by
    ext a; simp only [classicalTensorDiv_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hev : (fun y ↦ discontHDivEddington y a b) =ᶠ[𝓝 x]
        (fun y ↦ varyingEddingtonTensor y a b) :=
      Filter.eventuallyEq_of_mem ((isOpen_openRect _ _ _ _).mem_nhds hx) fun y hy ↦
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b) (heq_open hy)
    rw [hev.fderiv_eq]
  rw [hdiv]; exact classicalTensorDiv_varyingEddingtonTensor_ne_zero x

/-- Positive witness for a discontinuous row-wise-`H(div)` SPD tensor: the globally continuous
field `id` satisfies `MemHGradContract`. -/
theorem id_memHGradContract_discontHDivEddington :
    MemHGradContract twoCellMesh.domain discontHDivEddington
      (classicalTensorDiv discontHDivEddington) id :=
  (continuous_memHGradContract twoCellMesh discontHDivEddingtonCellwiseC1
    discontHDivEddington_hasZeroRowNormalJump idCellwiseC1 continuous_id).2

/-- Negative witness for a discontinuous row-wise-`H(div)` SPD tensor: `rt0WitnessField` fails
`MemHGradContract`. -/
theorem rt0WitnessField_not_memHGradContract_discontHDivEddington :
    ¬ MemHGradContract twoCellMesh.domain discontHDivEddington
        (classicalTensorDiv discontHDivEddington) rt0WitnessField := by
  rw [memHGradContract_iff_zero_tensor_jump twoCellMesh discontHDivEddingtonCellwiseC1
    rt0WitnessCellwiseC1]
  intro hjump
  have h0 := hjump.1 ⟨0, by decide⟩ ⟨0, by decide⟩ (1 / 2)
    (by simp [twoCellMesh]; norm_num)
  simp only [RectMesh.vertTensorJump_def, discontHDivEddingtonCellwiseC1, rt0WitnessCellwiseC1,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVec_apply, Matrix.of_apply,
    unitVec_zero_eq, Fin.sum_univ_two, mkPlane_apply_zero, mkPlane_apply_one, twoCellMesh] at h0
  norm_num at h0

end SeparationWitness

end Papers.arxiv_2301_04758

end
