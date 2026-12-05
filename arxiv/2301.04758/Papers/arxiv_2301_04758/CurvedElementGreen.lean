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

public import Papers.arxiv_2301_04758.PiolaGradient
public import Papers.arxiv_2301_04758.RectMeshGreen

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Curved-Element Green's Identity and Conforming Curved Quadrilateral Meshes

Bridges `Plane` with `Fin 2 → ℝ`, proves the curved-element divergence theorem
(`div_theorem_curvedQuad`) and curved-element tensor Green's identity
(`tensor_greens_identity_curvedQuad`) on $C^2$ orientation-preserving quadrilateral images of
$[0, 1]^2$, and defines conforming piecewise-$C^2$ curved quadrilateral meshes (`CurvedQuadMesh`)
with interior-face speed/normal matching (`face_speed_match`, `face_normal_opp`), cellwise-$C^1$
vector/tensor fields, broken differential operators, and curved interior-face jumps from Samuel
Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor Methods*
(`arXiv:2301.04758`).

## Main declarations

* `Papers.arxiv_2301_04758.toFin2`, `ofFin2`, `closedUnitSquare2D`, `measurePreserving_toFin2`,
  `measurePreserving_ofFin2`, `setIntegral_image_ofFin2`
* `Papers.arxiv_2301_04758.div_theorem_curvedQuad`, `tensor_greens_identity_curvedQuad`
* `Papers.arxiv_2301_04758.CurvedQuadMesh`, `CurvedQuadMesh.openCell`, `closedCell`,
  `facePoint`, `faceNormal`, `faceSpeed`, `isOpen_openCell`, `isCompact_closedCell`,
  `openCell_subset_closedCell`, `openCell_ae_eq_closedCell`, `face_speed_match`,
  `face_normal_opp`, `CellwiseC1Vec`, `CellwiseC1Tensor`, `cellwiseC1Tensor_one`,
  `CellwiseC1Tensor.row`, `brokenGradContract`, `brokenDiv`, `faceTensorJump`,
  `HasZeroTensorJump`, `HasZeroNormalJump`, `HasZeroRowNormalJump`, `interiorFaceJumpIntegral`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 2 (, , ,
    , lines 128–161, 276–288): curved quadrilateral element maps, broken
    operators, face jumps, and boundary normal-flux invariance.
  * Section 3.3 (, lines 341–397) and Section 5.1 (,
    Eq. line 537, lines 536–597): curved-element divergence and tensor Green's identities and
    conforming curved mesh jump operators.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Set TopologicalSpace Filter Topology Matrix
open scoped ContDiff Distributions Gradient InnerProductSpace

/-! ### 1. Plane ↔ `Fin 2 → ℝ` Bridge and the Closed Reference Unit Square -/

/-- Canonical coordinate equivalence from `Plane` to `Fin 2 → ℝ`. -/
def toFin2 (x : Plane) : Fin 2 → ℝ := EuclideanSpace.equiv (Fin 2) ℝ x
theorem toFin2_def (x : Plane) : toFin2 x = EuclideanSpace.equiv (Fin 2) ℝ x := by rfl
@[simp] theorem toFin2_apply (x : Plane) (i : Fin 2) : toFin2 x i = x i := by rfl

/-- Canonical coordinate equivalence from `Fin 2 → ℝ` to `Plane`. -/
def ofFin2 (ξ : Fin 2 → ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ξ
theorem ofFin2_def (ξ : Fin 2 → ℝ) : ofFin2 ξ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ξ := by rfl
@[simp] theorem ofFin2_apply (ξ : Fin 2 → ℝ) (i : Fin 2) : ofFin2 ξ i = ξ i := by rfl
@[simp] theorem toFin2_ofFin2 (ξ : Fin 2 → ℝ) : toFin2 (ofFin2 ξ) = ξ := by rfl
@[simp] theorem ofFin2_toFin2 (x : Plane) : ofFin2 (toFin2 x) = x := by rfl
@[simp] theorem ofFin2_neg (ξ : Fin 2 → ℝ) : ofFin2 (-ξ) = -ofFin2 ξ := by rfl
@[simp] theorem ofFin2_smul (c : ℝ) (ξ : Fin 2 → ℝ) : ofFin2 (c • ξ) = c • ofFin2 ξ := by rfl
@[simp] theorem ofFin2_pair (x y : ℝ) : ofFin2 ![x, y] = mkPlane x y := by rfl
@[simp] theorem toFin2_mkPlane (x y : ℝ) : toFin2 (mkPlane x y) = ![x, y] := by
  ext i; fin_cases i <;> rfl
@[simp] theorem toFin2_unitVec (k : Fin 2) : toFin2 (unitVec k) = Pi.single k 1 := by
  ext i; fin_cases k <;> fin_cases i <;> simp
@[simp] theorem matMulVec_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) :
    matMulVec A (-v) = -matMulVec A v := by
  ext i; simp [matMulVec_apply, Fin.sum_univ_two]

theorem inner_tensorRow_eq_matMulVec_apply (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2)
    (x n : Plane) : ⟪tensorRow S a x, n⟫_ℝ = matMulVec (S x) n a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, tensorRow_apply, matMulVec_apply,
    Fin.sum_univ_two]; ring

theorem continuous_toFin2 : Continuous toFin2 := (EuclideanSpace.equiv (Fin 2) ℝ).continuous
theorem continuous_ofFin2 : Continuous ofFin2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
theorem contDiff_toFin2 {n : WithTop ℕ∞} : ContDiff ℝ n toFin2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).contDiff
theorem contDiff_ofFin2 {n : WithTop ℕ∞} : ContDiff ℝ n ofFin2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff
theorem measurePreserving_toFin2 : MeasurePreserving toFin2 volume volume :=
  PiLp.volume_preserving_ofLp (Fin 2)
theorem measurePreserving_ofFin2 : MeasurePreserving ofFin2 volume volume :=
  PiLp.volume_preserving_toLp (Fin 2)

theorem image_ofFin2_eq_preimage_toFin2 (s : Set (Fin 2 → ℝ)) : ofFin2 '' s = toFin2 ⁻¹' s := by
  ext x; exact ⟨fun ⟨ξ, hξ, hx⟩ ↦ hx ▸ hξ, fun hx ↦ ⟨toFin2 x, hx, rfl⟩⟩

theorem isOpen_image_ofFin2 {s : Set (Fin 2 → ℝ)} (hs : IsOpen s) : IsOpen (ofFin2 '' s) := by
  rw [image_ofFin2_eq_preimage_toFin2]; exact hs.preimage continuous_toFin2

/-- Set integrals transfer identically between `Fin 2 → ℝ` and `Plane` along `ofFin2`. -/
theorem setIntegral_image_ofFin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set (Fin 2 → ℝ)) (f : Plane → E) :
    (∫ x in ofFin2 '' s, f x) = ∫ ξ in s, f (ofFin2 ξ) := by
  rw [image_ofFin2_eq_preimage_toFin2]
  simpa only [Function.comp_apply, ofFin2_toFin2] using
    measurePreserving_toFin2.setIntegral_preimage_emb
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding (f ∘ ofFin2) s

/-- The closed reference unit square $\hat{K} = [0, 1]^2 \subset \mathbb{R}^2$. -/
def closedUnitSquare2D : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
theorem closedUnitSquare2D_def :
    closedUnitSquare2D = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by rfl
@[simp] theorem mem_closedUnitSquare2D_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ closedUnitSquare2D ↔ (0 ≤ ξ 0 ∧ ξ 0 ≤ 1) ∧ (0 ≤ ξ 1 ∧ ξ 1 ≤ 1) := by
  simp only [closedUnitSquare2D_def, Set.mem_univ_pi, Set.mem_Icc, Fin.forall_fin_two]

theorem isOpen_openUnitSquare2D : IsOpen openUnitSquare2D :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
theorem isCompact_closedUnitSquare2D : IsCompact closedUnitSquare2D :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc
theorem isClosed_closedUnitSquare2D : IsClosed closedUnitSquare2D :=
  isCompact_closedUnitSquare2D.isClosed

theorem openUnitSquare2D_subset_closedUnitSquare2D : openUnitSquare2D ⊆ closedUnitSquare2D :=
  fun _ hξ ↦ (mem_closedUnitSquare2D_iff _).mpr (by
    have h := (mem_openUnitSquare2D_iff _).mp hξ
    exact ⟨⟨h.1.1.le, h.1.2.le⟩, ⟨h.2.1.le, h.2.2.le⟩⟩)

theorem edgeParam_mem_closedUnitSquare2D (e : Fin 4) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edgeParam e t ∈ closedUnitSquare2D := by
  rw [mem_closedUnitSquare2D_iff]; fin_cases e <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeParam_zero, edgeParam_one,
      edgeParam_two, edgeParam_three, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩⟩

theorem image_ofFin2_openUnitSquare2D : ofFin2 '' openUnitSquare2D = openRect 0 1 0 1 := by
  rw [image_ofFin2_eq_preimage_toFin2]; ext x; simp [openRect_def, mem_openUnitSquare2D_iff]

theorem image_ofFin2_closedUnitSquare2D : ofFin2 '' closedUnitSquare2D = closedRect 0 1 0 1 := by
  rw [image_ofFin2_eq_preimage_toFin2]; ext x; simp [closedRect_def, mem_closedUnitSquare2D_iff]

theorem openUnitSquare2D_ae_eq_closedUnitSquare2D :
    openUnitSquare2D =ᵐ[volume] closedUnitSquare2D := by
  let e := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  have h1 : openUnitSquare2D = e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    ext ξ; simp [e, mem_openUnitSquare2D_iff]
  have h2 : closedUnitSquare2D = e ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext ξ; simp only [e, mem_closedUnitSquare2D_iff, mem_preimage, mem_prod, mem_Icc,
      ContinuousLinearEquiv.finTwoArrow_apply]
  have hprod : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) =ᵐ[volume] (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    refine MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)]
          simp, ?_⟩
    have hsub : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) \ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆
        ((Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) ∪
          (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1)) := by
      rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
      by_cases ha' : a ∈ Ioo (0 : ℝ) 1
      · exact Or.inr ⟨ha, hb, fun hb' ↦ hnot ⟨ha', hb'⟩⟩
      · exact Or.inl ⟨⟨ha, ha'⟩, hb⟩
    have h0 : volume (Icc (0 : ℝ) 1 \ Ioo (0 : ℝ) 1) = 0 :=
      (MeasureTheory.ae_eq_set.mp Ioo_ae_eq_Icc).2
    refine measure_mono_null hsub (measure_union_null ?_ ?_) <;>
      rw [Measure.volume_eq_prod, Measure.prod_prod, h0] <;> simp
  rw [h1, h2]
  exact (volume_preserving_finTwoArrow ℝ).quasiMeasurePreserving.preimage_ae_eq hprod

/-! ### 2. Curved-Element Divergence Theorem and Tensor Green's Identity -/

private lemma contDiffOn_jacobianMatrix_entry {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hT : ContDiffOn ℝ 2 T U) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun ξ ↦ jacobianMatrix T ξ i j) U := by
  let ev : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
  exact ev.contDiff.comp_contDiffOn (hT.fderiv_of_isOpen hU le_rfl)

private lemma continuousOn_sum_fin2 {α : Type*} [TopologicalSpace α] {s : Set α}
    (f : Fin 2 → α → ℝ) (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 2, f i x) s := by
  simp_rw [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

private lemma isOpen_image_openUnitSquare {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Uhat Uphys : Set (Fin 2 → ℝ)} (hKhat : closedUnitSquare2D ⊆ Uhat)
    (hUphys : IsOpen Uphys) (hKphys : T '' closedUnitSquare2D ⊆ Uphys)
    (hTinv : ContDiffOn ℝ 1 Tinv Uphys) (hLeft : ∀ ξ ∈ Uhat, Tinv (T ξ) = ξ)
    (hRight : ∀ x ∈ Uphys, T (Tinv x) = x) : IsOpen (T '' openUnitSquare2D) := by
  have heq : T '' openUnitSquare2D = Uphys ∩ Tinv ⁻¹' openUnitSquare2D := by
    ext x; constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨hKphys ⟨ξ, openUnitSquare2D_subset_closedUnitSquare2D hξ, rfl⟩,
        by simpa [hLeft ξ (hKhat (openUnitSquare2D_subset_closedUnitSquare2D hξ))] using hξ⟩
    · rintro ⟨hx, hξ⟩; exact ⟨Tinv x, hξ, hRight x hx⟩
  rw [heq]; exact hTinv.continuousOn.isOpen_inter_preimage hUphys isOpen_openUnitSquare2D

private lemma div_unitSquare_eq_edge_sum {V : Set (Fin 2 → ℝ)} (hV : IsOpen V)
    (hKV : closedUnitSquare2D ⊆ V) {what : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hwhat : ContDiffOn ℝ 1 what V) :
    (∫ ξ in closedUnitSquare2D, div2D what ξ) =
      ∑ e : Fin 4, ∫ t in (0 : ℝ)..1, what (edgeParam e t) ⬝ᵥ refEdgeOutwardNormal e := by
  have hU : IsOpen (ofFin2 '' V) := isOpen_image_ofFin2 hV
  have hKU : closedRect 0 1 0 1 ⊆ ofFin2 '' V := by
    rw [← image_ofFin2_closedUnitSquare2D]; exact image_mono hKV
  have hF_c1 : ∀ i : Fin 2, ContDiffOn ℝ 1 (fun x : Plane ↦ what (toFin2 x) i) (ofFin2 '' V) :=
    fun i ↦ ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp_contDiffOn
      hwhat).comp contDiff_toFin2.contDiffOn (fun x hx ↦ by
        rwa [image_ofFin2_eq_preimage_toFin2] at hx)
  have hdiv_pt : ∀ x ∈ ofFin2 '' V,
      fderiv ℝ (fun y : Plane ↦ what (toFin2 y) 0) x (unitVec 0) +
        fderiv ℝ (fun y : Plane ↦ what (toFin2 y) 1) x (unitVec 1) = div2D what (toFin2 x) := by
    intro x hx
    have hxV : toFin2 x ∈ V := by rwa [image_ofFin2_eq_preimage_toFin2] at hx
    have hw_d := (hwhat.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds hxV)
    have hcoord : ∀ i : Fin 2, fderiv ℝ (fun y : Plane ↦ what (toFin2 y) i) x (unitVec i) =
        jacobianMatrix what (toFin2 x) i i := fun i ↦ by
      have hcomp : HasFDerivAt (fun y : Plane ↦ what (toFin2 y) i)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
            (fderiv ℝ what (toFin2 x))).comp
            (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap) x :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.comp
          (toFin2 x) hw_d.hasFDerivAt).comp x (EuclideanSpace.equiv (Fin 2) ℝ).hasFDerivAt
      rw [hcomp.fderiv, jacobianMatrix_apply]
      change (fderiv ℝ what (toFin2 x) (toFin2 (unitVec i))) i = _; rw [toFin2_unitVec]
    rw [div2D_eq_add]; exact congrArg₂ (· + ·) (hcoord 0) (hcoord 1)
  have hi_div : IntegrableOn (fun x : Plane ↦
      fderiv ℝ (fun y ↦ what (toFin2 y) 0) x (unitVec 0) +
        fderiv ℝ (fun y ↦ what (toFin2 y) 1) x (unitVec 1)) (closedRect 0 1 0 1) :=
    (((((hF_c1 0).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).add
      (((hF_c1 1).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).mono
        hKU).integrableOn_compact (isCompact_closedRect 0 1 0 1)
  have hdiv := rect_divergence_theorem (a₀ := 0) (b₀ := 1) (a₁ := 0) (b₁ := 1)
    zero_le_one zero_le_one ((hF_c1 0).continuousOn.mono hKU) ((hF_c1 1).continuousOn.mono hKU)
    (fun x hx ↦ ((hF_c1 0).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU (openRect_subset_closedRect _ _ _ _ hx))) |>.hasFDerivAt)
    (fun x hx ↦ ((hF_c1 1).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hKU (openRect_subset_closedRect _ _ _ _ hx))) |>.hasFDerivAt) hi_div
  have hLHS : (∫ ξ in closedUnitSquare2D, div2D what ξ) =
      ∫ x in closedRect 0 1 0 1,
        fderiv ℝ (fun y ↦ what (toFin2 y) 0) x (unitVec 0) +
          fderiv ℝ (fun y ↦ what (toFin2 y) 1) x (unitVec 1) := by
    rw [← image_ofFin2_closedUnitSquare2D, setIntegral_image_ofFin2]
    exact setIntegral_congr_fun isClosed_closedUnitSquare2D.measurableSet fun ξ hξ ↦
      (hdiv_pt (ofFin2 ξ) ⟨ξ, hKV hξ, rfl⟩).symm
  rw [hLHS, hdiv, Fin.sum_univ_four]
  have h2 : (∫ t in (0 : ℝ)..1, what ![1 - t, 1] 1) = ∫ x in (0 : ℝ)..1, what ![x, 1] 1 := by
    simpa using intervalIntegral.integral_comp_sub_left (fun x ↦ what ![x, 1] 1) (1 : ℝ)
      (a := 0) (b := 1)
  have h3 : (∫ t in (0 : ℝ)..1, -what ![0, 1 - t] 0) = -∫ y in (0 : ℝ)..1, what ![0, y] 0 := by
    rw [intervalIntegral.integral_neg]; congr 1
    simpa using intervalIntegral.integral_comp_sub_left (fun y ↦ what ![0, y] 0) (1 : ℝ)
      (a := 0) (b := 1)
  simp only [toFin2_mkPlane, Fin.isValue, edgeParam_zero, edgeParam_one, edgeParam_two,
    edgeParam_three, refEdgeOutwardNormal_zero, refEdgeOutwardNormal_one,
    refEdgeOutwardNormal_two, refEdgeOutwardNormal_three, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, add_zero, mul_one, mul_neg,
    h2, h3, intervalIntegral.integral_neg]; ring

/-- **Curved-element divergence theorem**: on a $C^2$ orientation-preserving diffeomorphic image
$T((0, 1)^2)$ with $C^1$ inverse $T^{-1}$ and $C^1$ vector field $w$, the volume integral of
$\nabla \cdot w$ equals the sum of physical outward normal-flux integrals over the four edges. -/
theorem div_theorem_curvedQuad {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Uhat Uphys : Set (Fin 2 → ℝ)} (hUhat : IsOpen Uhat) (hKhat : closedUnitSquare2D ⊆ Uhat)
    (hUphys : IsOpen Uphys) (hKphys : T '' closedUnitSquare2D ⊆ Uphys)
    (hT : ContDiffOn ℝ 2 T Uhat) (hTinv : ContDiffOn ℝ 1 Tinv Uphys)
    (hLeft : ∀ ξ ∈ Uhat, Tinv (T ξ) = ξ) (hRight : ∀ x ∈ Uphys, T (Tinv x) = x)
    (hPos : ∀ ξ ∈ Uhat, 0 < jacobianDet T ξ)
    {w : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hw : ContDiffOn ℝ 1 w Uphys) :
    (∫ x in T '' openUnitSquare2D, div2D w x) =
      ∑ e : Fin 4, ∫ t in (0 : ℝ)..1,
        (w (T (edgeParam e t)) ⬝ᵥ physEdgeOutwardNormal T e t) * physEdgeSpeed T e t := by
  let Vhat := Uhat ∩ T ⁻¹' Uphys
  have hVhat : IsOpen Vhat := hT.continuousOn.isOpen_inter_preimage hUhat hUphys
  have hK_Vhat : closedUnitSquare2D ⊆ Vhat := fun ξ hξ ↦ ⟨hKhat hξ, hKphys ⟨ξ, hξ, rfl⟩⟩
  let Vphys := Uphys ∩ Tinv ⁻¹' Vhat
  have hVphys : IsOpen Vphys := hTinv.continuousOn.isOpen_inter_preimage hUphys hVhat
  have hK_Vphys : T '' closedUnitSquare2D ⊆ Vphys := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨hKphys ⟨ξ, hξ, rfl⟩, by simpa [hLeft ξ (hKhat hξ)] using hK_Vhat hξ⟩
  let what : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun ξ ↦ jacobianDet T ξ • ((jacobianMatrix T ξ)⁻¹ *ᵥ w (T ξ))
  let whatAdj : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ (jacobianMatrix T ξ).adjugate *ᵥ w (T ξ)
  have hwhat_eq : EqOn what whatAdj Vhat := fun ξ hξ ↦ by
    have hJ : jacobianDet T ξ ≠ 0 := (hPos ξ hξ.1).ne'
    ext i; simp only [what, whatAdj, Pi.smul_apply, Matrix.inv_def, Matrix.smul_mulVec,
      det_jacobianMatrix, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hJ, one_smul]
  have hwT : ContDiffOn ℝ 1 (fun ξ ↦ w (T ξ)) Vhat :=
    hw.comp ((hT.of_le (by norm_num)).mono inter_subset_left) inter_subset_right
  have hwhat_c1 : ContDiffOn ℝ 1 what Vhat := by
    refine ContDiffOn.congr (contDiffOn_pi.mpr fun i ↦ ?_) hwhat_eq
    have hF : ∀ a b, ContDiffOn ℝ 1 (fun ξ ↦ jacobianMatrix T ξ a b) Vhat := fun a b ↦
      (contDiffOn_jacobianMatrix_entry hUhat hT a b).mono inter_subset_left
    have hw_c : ∀ j, ContDiffOn ℝ 1 (fun ξ ↦ w (T ξ) j) Vhat := fun j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).contDiff.comp_contDiffOn hwT
    fin_cases i
    · have h0 : (fun ξ ↦ whatAdj ξ 0) = fun ξ ↦
          jacobianMatrix T ξ 1 1 * w (T ξ) 0 + (-jacobianMatrix T ξ 0 1) * w (T ξ) 1 := by
        ext ξ; simp [whatAdj, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      change ContDiffOn ℝ 1 (fun ξ ↦ whatAdj ξ 0) Vhat
      rw [h0]; exact ((hF 1 1).mul (hw_c 0)).add ((hF 0 1).neg.mul (hw_c 1))
    · have h1 : (fun ξ ↦ whatAdj ξ 1) = fun ξ ↦
          (-jacobianMatrix T ξ 1 0) * w (T ξ) 0 + jacobianMatrix T ξ 0 0 * w (T ξ) 1 := by
        ext ξ; simp [whatAdj, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two]
      change ContDiffOn ℝ 1 (fun ξ ↦ whatAdj ξ 1) Vhat
      rw [h1]; exact ((hF 1 0).neg.mul (hw_c 0)).add ((hF 0 0).mul (hw_c 1))
  have hpiola_eq : EqOn (contravariantPiola T Tinv what) w Vphys := fun x hx ↦ by
    have hJ : jacobianDet T (Tinv x) ≠ 0 := (hPos (Tinv x) hx.2.1).ne'
    have hunit : IsUnit (jacobianMatrix T (Tinv x)).det := isUnit_iff_ne_zero.mpr hJ
    rw [contravariantPiola_def]; dsimp only [what]
    rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hJ, one_smul, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, hRight x hx.1]
  have hopen_im := isOpen_image_openUnitSquare hKhat hUphys hKphys hTinv hLeft hRight
  have hdiv_eq : EqOn (div2D w) (div2D (contravariantPiola T Tinv what))
      (T '' openUnitSquare2D) := fun x hx ↦ by
    have hev : w =ᶠ[𝓝 x] contravariantPiola T Tinv what :=
      Filter.eventuallyEq_of_mem (hVphys.mem_nhds
        (hK_Vphys (image_mono openUnitSquare2D_subset_closedUnitSquare2D hx))) hpiola_eq.symm
    simp only [div2D_def, jacobianMatrix_def, hev.fderiv_eq]
  have hmul := integral_mul_div2D_contravariantPiola (T := T) (Tinv := Tinv)
    isOpen_openUnitSquare2D
    (fun ξ hξ ↦ hT.contDiffAt (hUhat.mem_nhds
      (hKhat (openUnitSquare2D_subset_closedUnitSquare2D hξ))))
    (fun ξ hξ ↦ (hTinv.differentiableOn one_ne_zero).differentiableAt
      (hUphys.mem_nhds (hKphys ⟨ξ, openUnitSquare2D_subset_closedUnitSquare2D hξ, rfl⟩)))
    (fun ξ hξ ↦ hLeft ξ (hKhat (openUnitSquare2D_subset_closedUnitSquare2D hξ)))
    (fun ξ hξ ↦ hPos ξ (hKhat (openUnitSquare2D_subset_closedUnitSquare2D hξ)))
    (fun _ ↦ (1 : ℝ))
    (fun ξ hξ ↦ (hwhat_c1.differentiableOn one_ne_zero).differentiableAt
      (hVhat.mem_nhds (hK_Vhat (openUnitSquare2D_subset_closedUnitSquare2D hξ))))
  simp only [Function.comp_apply, one_mul] at hmul
  have hbd := boundaryIntegral_contravariantPiola (T := T) (Tinv := Tinv) (fun _ ↦ (1 : ℝ)) what
    (fun e t ht ↦ (hPos _ (hKhat (edgeParam_mem_closedUnitSquare2D e
      (by rwa [Set.uIcc_of_le zero_le_one] at ht)))).ne')
    (fun e t ht ↦ hLeft _ (hKhat (edgeParam_mem_closedUnitSquare2D e
      (by rwa [Set.uIcc_of_le zero_le_one] at ht))))
  simp only [Function.comp_apply, one_mul] at hbd
  rw [setIntegral_congr_fun hopen_im.measurableSet hdiv_eq, hmul,
    setIntegral_congr_set openUnitSquare2D_ae_eq_closedUnitSquare2D,
    div_unitSquare_eq_edge_sum hVhat hK_Vhat hwhat_c1, ← hbd]
  refine Finset.sum_congr rfl fun e _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  rw [hpiola_eq (hK_Vphys ⟨edgeParam e t, edgeParam_mem_closedUnitSquare2D e ht, rfl⟩)]

/-- **Curved-element tensor Green's identity**: on a $C^2$ orientation-preserving quadrilateral
element $K = T((0, 1)^2)$ in `Plane`, for $C^1$ vector field $v$, tensor field $S$, and scalar
test function $u$,
$\int_K (\nabla v : S)\,u + \int_K \langle v, u\,(\nabla \cdot S) + S \nabla u \rangle =
\int_{\partial K} \langle v, S \mathbf{n} \rangle u\,\mathrm{d}s$. -/
theorem tensor_greens_identity_curvedQuad {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Uhat Uphys : Set (Fin 2 → ℝ)} (hUhat : IsOpen Uhat) (hKhat : closedUnitSquare2D ⊆ Uhat)
    (hUphys : IsOpen Uphys) (hKphys : T '' closedUnitSquare2D ⊆ Uphys)
    (hT : ContDiffOn ℝ 2 T Uhat) (hTinv : ContDiffOn ℝ 1 Tinv Uphys)
    (hLeft : ∀ ξ ∈ Uhat, Tinv (T ξ) = ξ) (hRight : ∀ x ∈ Uphys, T (Tinv x) = x)
    (hPos : ∀ ξ ∈ Uhat, 0 < jacobianDet T ξ)
    {v : Plane → Plane} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {u : Plane → ℝ}
    (hv : ContDiffOn ℝ 1 v (ofFin2 '' Uphys))
    (hS : ∀ a b : Fin 2, ContDiffOn ℝ 1 (fun x ↦ S x a b) (ofFin2 '' Uphys))
    (hu : ContDiff ℝ 1 u) :
    (∫ x in ofFin2 '' (T '' openUnitSquare2D),
        frobInner (vecJacobian v x) (S x) * u x) +
      (∫ x in ofFin2 '' (T '' openUnitSquare2D),
        ⟪v x, u x • classicalTensorDiv S x + matMulVec (S x) (∇ u x)⟫_ℝ) =
      ∑ e : Fin 4, ∫ t in (0 : ℝ)..1,
        ⟪v (ofFin2 (T (edgeParam e t))),
          matMulVec (S (ofFin2 (T (edgeParam e t))))
            (ofFin2 (physEdgeOutwardNormal T e t))⟫_ℝ *
        u (ofFin2 (T (edgeParam e t))) * physEdgeSpeed T e t := by
  have hUplane : IsOpen (ofFin2 '' Uphys) := isOpen_image_ofFin2 hUphys
  let F : Fin 2 → Plane → ℝ := fun j x ↦ (∑ i : Fin 2, v x i * S x i j) * u x
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ j ↦ F j (ofFin2 ξ)
  have hF_c1 : ∀ j, ContDiffOn ℝ 1 (F j) (ofFin2 '' Uphys) := fun j ↦
    (ContDiffOn.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv).mul (hS i j)).mul
      hu.contDiffOn
  have hw_c1 : ContDiffOn ℝ 1 w Uphys :=
    contDiffOn_pi.mpr fun j ↦ (hF_c1 j).comp contDiff_ofFin2.contDiffOn
      (fun ξ hξ ↦ ⟨ξ, hξ, rfl⟩)
  have hdiv_pt : ∀ ξ ∈ Uphys, div2D w ξ =
      frobInner (vecJacobian v (ofFin2 ξ)) (S (ofFin2 ξ)) * u (ofFin2 ξ) +
        ⟪v (ofFin2 ξ), u (ofFin2 ξ) • classicalTensorDiv S (ofFin2 ξ) +
          matMulVec (S (ofFin2 ξ)) (∇ u (ofFin2 ξ))⟫_ℝ := by
    intro ξ hξ; let x := ofFin2 ξ; have hx : x ∈ ofFin2 '' Uphys := ⟨ξ, hξ, rfl⟩
    have hv_d := (hv.differentiableOn one_ne_zero).differentiableAt (hUplane.mem_nhds hx)
    have hS_d : ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x := fun i j ↦
      ((hS i j).differentiableOn one_ne_zero).differentiableAt (hUplane.mem_nhds hx)
    have hw_d := (hw_c1.differentiableOn one_ne_zero).differentiableAt (hUphys.mem_nhds hξ)
    have hF_d : ∀ j, DifferentiableAt ℝ (F j) x := fun j ↦
      ((hF_c1 j).differentiableOn one_ne_zero).differentiableAt (hUplane.mem_nhds hx)
    have hvi_f : ∀ i : Fin 2, HasFDerivAt (fun y ↦ v y i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘L fderiv ℝ v x) x := fun i ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv_d.hasFDerivAt
    have hterm : ∀ j : Fin 2, jacobianMatrix w ξ j j =
        ((vecJacobian v x 0 j * S x 0 j + v x 0 * fderiv ℝ (fun y ↦ S y 0 j) x (unitVec j)) +
          (vecJacobian v x 1 j * S x 1 j + v x 1 * fderiv ℝ (fun y ↦ S y 1 j) x (unitVec j))) *
          u x + (v x 0 * S x 0 j + v x 1 * S x 1 j) * fderiv ℝ u x (unitVec j) := fun j ↦ by
      rw [jacobianMatrix_apply_eq_fderiv_coord hw_d j j]
      have hcomp : HasFDerivAt (fun η ↦ w η j)
          ((fderiv ℝ (F j) x).comp (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap)
          ξ := (hF_d j).hasFDerivAt.comp ξ (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt
      have huj : ofFin2 (Pi.single j 1) = unitVec j := by
        ext a; fin_cases j <;> fin_cases a <;> simp
      rw [hcomp.fderiv]; change fderiv ℝ (F j) x (ofFin2 (Pi.single j 1)) = _; rw [huj]
      have hFj_eq : F j = ((((fun y ↦ v y 0) * (fun y ↦ S y 0 j)) +
          ((fun y ↦ v y 1) * (fun y ↦ S y 1 j))) * u) := by
        ext y; simp [F, Fin.sum_univ_two]
      have hprod := (((hvi_f 0).mul (hS_d 0 j).hasFDerivAt).add
        ((hvi_f 1).mul (hS_d 1 j).hasFDerivAt)).mul (hu.differentiable one_ne_zero x).hasFDerivAt
      rw [hFj_eq, hprod.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
        Pi.add_apply, Pi.mul_apply, smul_eq_mul, ← vecJacobian_apply]; ring
    have hgrad : ∀ j : Fin 2, fderiv ℝ u x (unitVec j) = (∇ u x) j := fun j ↦ by
      rw [← inner_gradient_left (f := u) (x := x) (y := unitVec j), inner_unitVec_right]
    rw [div2D_eq_add, hterm 0, hterm 1]
    simp only [hgrad, frobInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, classicalTensorDiv_apply, matMulVec_apply,
      Fin.sum_univ_two]; ring
  have hcomp_K : IsCompact (ofFin2 '' (T '' closedUnitSquare2D)) :=
    (isCompact_closedUnitSquare2D.image_of_continuousOn
      (hT.continuousOn.mono hKhat)).image continuous_ofFin2
  have hKU : ofFin2 '' (T '' closedUnitSquare2D) ⊆ ofFin2 '' Uphys := image_mono hKphys
  have hsub_K : ofFin2 '' (T '' openUnitSquare2D) ⊆ ofFin2 '' (T '' closedUnitSquare2D) :=
    image_mono (image_mono openUnitSquare2D_subset_closedUnitSquare2D)
  have hopen_im := isOpen_image_openUnitSquare hKhat hUphys hKphys hTinv hLeft hRight
  have hT1_int : IntegrableOn (fun x ↦ frobInner (vecJacobian v x) (S x) * u x)
      (ofFin2 '' (T '' openUnitSquare2D)) := by
    have hv_fd := hv.continuousOn_fderiv_of_isOpen hUplane le_rfl
    have hfrob : ContinuousOn (fun x ↦ frobInner (vecJacobian v x) (S x)) (ofFin2 '' Uphys) := by
      simp_rw [frobInner_def]
      exact continuousOn_sum_fin2 _ fun a ↦ continuousOn_sum_fin2 _ fun b ↦
        ((EuclideanSpace.proj a).continuous.comp_continuousOn
          (hv_fd.clm_apply continuousOn_const)).mul (hS a b).continuousOn
    exact (((hfrob.mul hu.continuous.continuousOn).mono hKU).integrableOn_compact
      hcomp_K).mono_set hsub_K
  have hdiv_int : IntegrableOn (fun x ↦ div2D w (toFin2 x))
      (ofFin2 '' (T '' openUnitSquare2D)) := by
    have hw_fd := hw_c1.continuousOn_fderiv_of_isOpen hUphys le_rfl
    have hdiv_c : ContinuousOn (fun ξ ↦ div2D w ξ) Uphys := by
      simp_rw [div2D_eq_add, jacobianMatrix_apply]
      exact ((continuous_apply 0).comp_continuousOn (hw_fd.clm_apply continuousOn_const)).add
        ((continuous_apply 1).comp_continuousOn (hw_fd.clm_apply continuousOn_const))
    exact (((hdiv_c.comp continuous_toFin2.continuousOn (fun x hx ↦ by
      rwa [image_ofFin2_eq_preimage_toFin2] at hx)).mono hKU).integrableOn_compact
        hcomp_K).mono_set hsub_K
  have hT2_int : IntegrableOn (fun x ↦
      ⟪v x, u x • classicalTensorDiv S x + matMulVec (S x) (∇ u x)⟫_ℝ)
      (ofFin2 '' (T '' openUnitSquare2D)) :=
    (hdiv_int.sub hT1_int).congr_fun (fun x hx ↦ by
      have hp := hdiv_pt (toFin2 x) (hKphys (image_mono openUnitSquare2D_subset_closedUnitSquare2D
        (by rwa [image_ofFin2_eq_preimage_toFin2] at hx)))
      simp only [ofFin2_toFin2, Pi.sub_apply] at hp ⊢; linarith)
      (isOpen_image_ofFin2 hopen_im).measurableSet
  rw [← integral_add hT1_int hT2_int, setIntegral_image_ofFin2,
    ← setIntegral_congr_fun hopen_im.measurableSet (fun ξ hξ ↦ hdiv_pt ξ
      (hKphys (image_mono openUnitSquare2D_subset_closedUnitSquare2D hξ))),
    div_theorem_curvedQuad hUhat hKhat hUphys hKphys hT hTinv hLeft hRight hPos hw_c1]
  refine Finset.sum_congr rfl fun e _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  simp only [w, F, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVec_apply,
    ofFin2_apply, Fin.sum_univ_two]; ring

/-! ### 3. Conforming Piecewise-`C²` Curved Quadrilateral Meshes -/

/-- A conforming piecewise-$C^2$ curved quadrilateral mesh on an open domain `domain ⊆ Plane`. -/
structure CurvedQuadMesh where
  /-- Number of curved quadrilateral cells. -/
  numCells : ℕ
  /-- Open physical domain `Ω ⊆ Plane`. -/
  domain : Opens Plane
  /-- Reference-to-physical cell map $T_k$ for cell `k`. -/
  cellMap : Fin numCells → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  /-- Local physical-to-reference inverse $T_k^{-1}$ for cell `k`. -/
  cellInv : Fin numCells → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  /-- Open reference neighborhood containing $[0, 1]^2$. -/
  refOpen : Fin numCells → Set (Fin 2 → ℝ)
  /-- Open physical neighborhood containing $T_k([0, 1]^2)$. -/
  physOpen : Fin numCells → Set (Fin 2 → ℝ)
  /-- Each `refOpen k` is open. -/
  isOpen_refOpen : ∀ k, IsOpen (refOpen k)
  /-- Each `refOpen k` contains the closed unit square. -/
  closedUnitSquare_subset_refOpen : ∀ k, closedUnitSquare2D ⊆ refOpen k
  /-- Each cell map is $C^2$ on `refOpen k`. -/
  contDiffOn_cellMap : ∀ k, ContDiffOn ℝ 2 (cellMap k) (refOpen k)
  /-- Each `physOpen k` is open. -/
  isOpen_physOpen : ∀ k, IsOpen (physOpen k)
  /-- Each `physOpen k` contains $T_k([0, 1]^2)$. -/
  image_closedUnitSquare_subset_physOpen : ∀ k, cellMap k '' closedUnitSquare2D ⊆ physOpen k
  /-- Each inverse map is $C^1$ on `physOpen k`. -/
  contDiffOn_cellInv : ∀ k, ContDiffOn ℝ 1 (cellInv k) (physOpen k)
  /-- Left inverse relation on `refOpen k`. -/
  left_inv : ∀ k, ∀ ξ ∈ refOpen k, cellInv k (cellMap k ξ) = ξ
  /-- Right inverse relation on `physOpen k`. -/
  right_inv : ∀ k, ∀ x ∈ physOpen k, cellMap k (cellInv k x) = x
  /-- Orientation-preserving positive Jacobian determinant on `refOpen k`. -/
  jacobianDet_pos : ∀ k, ∀ ξ ∈ refOpen k, 0 < jacobianDet (cellMap k) ξ
  /-- Every open cell lies inside `domain`. -/
  openCell_subset_domain : ∀ k, ofFin2 '' (cellMap k '' openUnitSquare2D) ⊆ (domain : Set Plane)
  /-- Distinct open cells are pairwise disjoint. -/
  openCell_disjoint : ∀ {k₁ k₂}, k₁ ≠ k₂ →
    Disjoint (ofFin2 '' (cellMap k₁ '' openUnitSquare2D))
      (ofFin2 '' (cellMap k₂ '' openUnitSquare2D))
  /-- The union of open cells equals `domain` up to a null set. -/
  iUnion_openCell_ae_eq_domain :
    (⋃ k : Fin numCells, ofFin2 '' (cellMap k '' openUnitSquare2D)) =ᵐ[volume]
      (domain : Set Plane)
  /-- Number of conforming interior faces. -/
  numIntFaces : ℕ
  /-- Left-side cell index of interior face `f`. -/
  leftCell : Fin numIntFaces → Fin numCells
  /-- Left-side reference edge index of interior face `f`. -/
  leftEdge : Fin numIntFaces → Fin 4
  /-- Right-side cell index of interior face `f`. -/
  rightCell : Fin numIntFaces → Fin numCells
  /-- Right-side reference edge index of interior face `f`. -/
  rightEdge : Fin numIntFaces → Fin 4
  /-- Conforming opposite-orientation edge parameterization matching across interior faces. -/
  face_match : ∀ f, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    cellMap (rightCell f) (edgeParam (rightEdge f) (1 - t)) =
      cellMap (leftCell f) (edgeParam (leftEdge f) t)
  /-- Distinct interior faces use distinct left cell-edge slots. -/
  leftSlot_inj : Function.Injective (fun f ↦ (leftCell f, leftEdge f))
  /-- Distinct interior faces use distinct right cell-edge slots. -/
  rightSlot_inj : Function.Injective (fun f ↦ (rightCell f, rightEdge f))
  /-- Left and right cell-edge slots are disjoint. -/
  left_right_disjoint : ∀ f₁ f₂, (leftCell f₁, leftEdge f₁) ≠ (rightCell f₂, rightEdge f₂)
  /-- Every unpaired cell-edge lies outside the open domain `domain`. -/
  unpaired_on_boundary : ∀ (k : Fin numCells) (e : Fin 4),
    (∀ f, (leftCell f, leftEdge f) ≠ (k, e)) → (∀ f, (rightCell f, rightEdge f) ≠ (k, e)) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ofFin2 (cellMap k (edgeParam e t)) ∉ (domain : Set Plane)
  /-- Every interior point of an interior face lies in `domain`. -/
  intFace_mem_domain : ∀ f, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ofFin2 (cellMap (leftCell f) (edgeParam (leftEdge f) t)) ∈ (domain : Set Plane)
  /-- Open interior faces do not intersect any other closed interior face. -/
  intFace_disjoint : ∀ {f₁ f₂}, f₁ ≠ f₂ → ∀ t₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
    ofFin2 (cellMap (leftCell f₁) (edgeParam (leftEdge f₁) t₁)) ≠
      ofFin2 (cellMap (leftCell f₂) (edgeParam (leftEdge f₂) t₂))

namespace CurvedQuadMesh

/-- Open physical cell $K_k^\circ = T_k((0, 1)^2)$ in `Plane`. -/
def openCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) : Set Plane :=
  ofFin2 '' (ℳ.cellMap k '' openUnitSquare2D)
theorem openCell_def (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    ℳ.openCell k = ofFin2 '' (ℳ.cellMap k '' openUnitSquare2D) := by rfl

/-- Closed physical cell $K_k = T_k([0, 1]^2)$ in `Plane`. -/
def closedCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) : Set Plane :=
  ofFin2 '' (ℳ.cellMap k '' closedUnitSquare2D)
theorem closedCell_def (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    ℳ.closedCell k = ofFin2 '' (ℳ.cellMap k '' closedUnitSquare2D) := by rfl

/-- Physical point on interior face `f` at parameter `t ∈ [0, 1]`. -/
def facePoint (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) : Plane :=
  ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t))
theorem facePoint_def (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) :
    ℳ.facePoint f t = ofFin2 (ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) t)) := by rfl

/-- Unit outward normal vector (outward from `leftCell f`) along interior face `f` at `t`. -/
def faceNormal (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) : Plane :=
  ofFin2 (physEdgeOutwardNormal (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t)
theorem faceNormal_def (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) :
    ℳ.faceNormal f t =
      ofFin2 (physEdgeOutwardNormal (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t) := by rfl

/-- Arc-length speed along interior face `f` at parameter `t`. -/
def faceSpeed (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) : ℝ :=
  physEdgeSpeed (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t
theorem faceSpeed_def (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) (t : ℝ) :
    ℳ.faceSpeed f t = physEdgeSpeed (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t := by rfl

theorem isOpen_openCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) : IsOpen (ℳ.openCell k) :=
  isOpen_image_ofFin2 (isOpen_image_openUnitSquare (ℳ.closedUnitSquare_subset_refOpen k)
    (ℳ.isOpen_physOpen k) (ℳ.image_closedUnitSquare_subset_physOpen k)
    (ℳ.contDiffOn_cellInv k) (ℳ.left_inv k) (ℳ.right_inv k))

theorem isCompact_closedCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    IsCompact (ℳ.closedCell k) :=
  (isCompact_closedUnitSquare2D.image_of_continuousOn
    ((ℳ.contDiffOn_cellMap k).continuousOn.mono
      (ℳ.closedUnitSquare_subset_refOpen k))).image continuous_ofFin2

theorem isClosed_closedCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    IsClosed (ℳ.closedCell k) := (ℳ.isCompact_closedCell k).isClosed

theorem openCell_subset_closedCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    ℳ.openCell k ⊆ ℳ.closedCell k :=
  image_mono (image_mono openUnitSquare2D_subset_closedUnitSquare2D)

theorem openCell_ae_eq_closedCell (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) :
    ℳ.openCell k =ᵐ[volume] ℳ.closedCell k := by
  refine MeasureTheory.ae_eq_set.mpr
    ⟨by rw [Set.sdiff_eq_empty.mpr (ℳ.openCell_subset_closedCell k)]; simp, ?_⟩
  have hdiff : ℳ.closedCell k \ ℳ.openCell k ⊆
      ofFin2 '' (ℳ.cellMap k '' (closedUnitSquare2D \ openUnitSquare2D)) := by
    rintro _ ⟨⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩, hno⟩
    exact ⟨ℳ.cellMap k ξ, ⟨ξ, ⟨hξ, fun hξo ↦ hno ⟨ℳ.cellMap k ξ, ⟨ξ, hξo, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
  refine measure_mono_null hdiff ?_
  rw [image_ofFin2_eq_preimage_toFin2, measurePreserving_toFin2.measure_preimage_emb
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.measurableEmbedding]
  exact MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (((ℳ.contDiffOn_cellMap k).differentiableOn two_ne_zero).mono
      (sdiff_subset.trans (ℳ.closedUnitSquare_subset_refOpen k)))
    (MeasureTheory.ae_eq_set.mp openUnitSquare2D_ae_eq_closedUnitSquare2D).2

theorem facePoint_mem_closedCell_left (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℳ.facePoint f t ∈ ℳ.closedCell (ℳ.leftCell f) :=
  ⟨_, ⟨edgeParam (ℳ.leftEdge f) t, edgeParam_mem_closedUnitSquare2D _ ht, rfl⟩, rfl⟩

theorem facePoint_mem_closedCell_right (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ℳ.facePoint f t ∈ ℳ.closedCell (ℳ.rightCell f) := by
  rw [facePoint_def, ← ℳ.face_match f t ht]
  exact ⟨_, ⟨edgeParam (ℳ.rightEdge f) (1 - t),
    edgeParam_mem_closedUnitSquare2D _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩, rfl⟩

theorem setIntegral_domain_eq_sum_closedCell (ℳ : CurvedQuadMesh) {f : Plane → ℝ}
    (hf : ∀ k, IntegrableOn f (ℳ.closedCell k)) :
    (∫ x in (ℳ.domain : Set Plane), f x) = ∑ k : Fin ℳ.numCells, ∫ x in ℳ.closedCell k, f x := by
  have hu : (∫ x in ⋃ k : Fin ℳ.numCells, ℳ.openCell k, f x) =
      ∑ k : Fin ℳ.numCells, ∫ x in ℳ.openCell k, f x :=
    integral_iUnion_fintype (fun k ↦ (ℳ.isOpen_openCell k).measurableSet)
      (fun _ _ hne ↦ ℳ.openCell_disjoint hne)
      (fun k ↦ (hf k).mono_set (ℳ.openCell_subset_closedCell k))
  rw [← setIntegral_congr_set ℳ.iUnion_openCell_ae_eq_domain]
  change (∫ x in ⋃ k : Fin ℳ.numCells, ℳ.openCell k, f x) = _
  rw [hu]
  exact Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_set (ℳ.openCell_ae_eq_closedCell k)

private lemma continuous_edgeParam (e : Fin 4) : Continuous (edgeParam e) := by
  fin_cases e <;> exact continuous_pi fun i ↦ by
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, edgeParam_zero, edgeParam_one,
        edgeParam_two, edgeParam_three, Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

private lemma continuousOn_edgeVelocity (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells) (e : Fin 4) :
    ContinuousOn (fun t ↦ jacobianMatrix (ℳ.cellMap k) (edgeParam e t) *ᵥ refEdgeTangent e)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_pi.mpr fun i ↦ by
    simp_rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hF : ∀ j, ContinuousOn (fun t ↦ jacobianMatrix (ℳ.cellMap k) (edgeParam e t) i j)
        (Set.Icc (0 : ℝ) 1) := fun j ↦
      (contDiffOn_jacobianMatrix_entry (ℳ.isOpen_refOpen k) (ℳ.contDiffOn_cellMap k) i j)
        |>.continuousOn.comp (continuous_edgeParam e).continuousOn
        (fun t ht ↦ ℳ.closedUnitSquare_subset_refOpen k (edgeParam_mem_closedUnitSquare2D e ht))
    exact ((hF 0).mul continuousOn_const).add ((hF 1).mul continuousOn_const)

theorem continuousOn_facePoint (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) :
    ContinuousOn (ℳ.facePoint f) (Set.Icc (0 : ℝ) 1) :=
  continuous_ofFin2.comp_continuousOn
    ((ℳ.contDiffOn_cellMap (ℳ.leftCell f)).continuousOn.comp
      (continuous_edgeParam (ℳ.leftEdge f)).continuousOn
      (fun _ ht ↦ ℳ.closedUnitSquare_subset_refOpen _ (edgeParam_mem_closedUnitSquare2D _ ht)))

theorem faceSpeed_pos (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < ℳ.faceSpeed f t :=
  physEdgeSpeed_pos (ℳ.leftEdge f) (ℳ.jacobianDet_pos (ℳ.leftCell f) _
    (ℳ.closedUnitSquare_subset_refOpen _ (edgeParam_mem_closedUnitSquare2D _ ht))).ne'

theorem continuousOn_faceSpeed (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) :
    ContinuousOn (ℳ.faceSpeed f) (Set.Icc (0 : ℝ) 1) := by
  have hv := ℳ.continuousOn_edgeVelocity (ℳ.leftCell f) (ℳ.leftEdge f)
  refine Real.continuous_sqrt.comp_continuousOn ?_
  simp_rw [dotProduct, Fin.sum_univ_two]
  exact (((continuous_apply 0).comp_continuousOn hv).mul
    ((continuous_apply 0).comp_continuousOn hv)).add
    (((continuous_apply 1).comp_continuousOn hv).mul ((continuous_apply 1).comp_continuousOn hv))

theorem continuousOn_faceNormal (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces) :
    ContinuousOn (ℳ.faceNormal f) (Set.Icc (0 : ℝ) 1) := by
  have hv := ℳ.continuousOn_edgeVelocity (ℳ.leftCell f) (ℳ.leftEdge f)
  have hrot : ContinuousOn (fun t ↦ rotCW (jacobianMatrix (ℳ.cellMap (ℳ.leftCell f))
      (edgeParam (ℳ.leftEdge f) t) *ᵥ refEdgeTangent (ℳ.leftEdge f))) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuous_apply 1).comp_continuousOn hv
      · exact ((continuous_apply 0).comp_continuousOn hv).neg
  exact continuous_ofFin2.comp_continuousOn
    (((ℳ.continuousOn_faceSpeed f).inv₀ fun t ht ↦ (ℳ.faceSpeed_pos f ht).ne').smul hrot)

private theorem face_velocity_opp (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    jacobianMatrix (ℳ.cellMap (ℳ.rightCell f)) (edgeParam (ℳ.rightEdge f) (1 - t)) *ᵥ
        refEdgeTangent (ℳ.rightEdge f) =
      -(jacobianMatrix (ℳ.cellMap (ℳ.leftCell f)) (edgeParam (ℳ.leftEdge f) t) *ᵥ
        refEdgeTangent (ℳ.leftEdge f)) := by
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      jacobianMatrix (ℳ.cellMap (ℳ.rightCell f)) (edgeParam (ℳ.rightEdge f) (1 - s)) *ᵥ
          refEdgeTangent (ℳ.rightEdge f) =
        -(jacobianMatrix (ℳ.cellMap (ℳ.leftCell f)) (edgeParam (ℳ.leftEdge f) s) *ᵥ
          refEdgeTangent (ℳ.leftEdge f)) := fun s hs ↦ by
    have hγL := (hasDerivAt_comp_edgeParam (ℳ.leftEdge f) (t := s)
      (((ℳ.contDiffOn_cellMap (ℳ.leftCell f)).differentiableOn two_ne_zero).differentiableAt
        ((ℳ.isOpen_refOpen _).mem_nhds (ℳ.closedUnitSquare_subset_refOpen _
          (edgeParam_mem_closedUnitSquare2D _ (Ioo_subset_Icc_self hs)))))).hasFDerivAt
    have hγR_in := (hasDerivAt_comp_edgeParam (ℳ.rightEdge f) (t := 1 - s)
      (((ℳ.contDiffOn_cellMap (ℳ.rightCell f)).differentiableOn two_ne_zero).differentiableAt
        ((ℳ.isOpen_refOpen _).mem_nhds (ℳ.closedUnitSquare_subset_refOpen _
          (edgeParam_mem_closedUnitSquare2D _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)))))
      |>.hasFDerivAt
    have hsub : HasFDerivAt (fun u : ℝ ↦ 1 - u) (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ))
        s := by simpa [hasDerivAt_iff_hasFDerivAt] using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hev : (fun u ↦ ℳ.cellMap (ℳ.rightCell f) (edgeParam (ℳ.rightEdge f) (1 - u))) =ᶠ[𝓝 s]
        (fun u ↦ ℳ.cellMap (ℳ.leftCell f) (edgeParam (ℳ.leftEdge f) u)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun u hu ↦
        ℳ.face_match f u (Ioo_subset_Icc_self hu)
    have heval := congrArg (fun L : ℝ →L[ℝ] Fin 2 → ℝ ↦ L 1)
      (((hγR_in.comp s hsub).congr_of_eventuallyEq hev.symm).unique hγL)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, neg_smul] at heval
    exact neg_eq_iff_eq_neg.mp heval
  have hcl : IsClosed {s ∈ Set.Icc (0 : ℝ) 1 |
      jacobianMatrix (ℳ.cellMap (ℳ.rightCell f)) (edgeParam (ℳ.rightEdge f) (1 - s)) *ᵥ
        refEdgeTangent (ℳ.rightEdge f) =
      -(jacobianMatrix (ℳ.cellMap (ℳ.leftCell f)) (edgeParam (ℳ.leftEdge f) s) *ᵥ
        refEdgeTangent (ℳ.leftEdge f))} :=
    isClosed_Icc.isClosed_eq
      ((ℳ.continuousOn_edgeVelocity (ℳ.rightCell f) (ℳ.rightEdge f)).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩))
      (ℳ.continuousOn_edgeVelocity (ℳ.leftCell f) (ℳ.leftEdge f)).neg
  have hmem : t ∈ closure (Set.Ioo (0 : ℝ) 1) := by rwa [closure_Ioo (zero_ne_one' ℝ)]
  exact (hcl.closure_subset_iff.mpr (fun s hs ↦ ⟨Ioo_subset_Icc_self hs, hIoo s hs⟩) hmem).2

/-- Arc-length speeds from the left and right cells coincide along every interior face. -/
theorem face_speed_match (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    physEdgeSpeed (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) (1 - t) = ℳ.faceSpeed f t := by
  rw [physEdgeSpeed_def, faceSpeed_def, physEdgeSpeed_def, ℳ.face_velocity_opp f ht,
    neg_dotProduct, dotProduct_neg, neg_neg]

/-- Physical outward unit normals from adjacent cells are opposites along every interior face. -/
theorem face_normal_opp (ℳ : CurvedQuadMesh) (f : Fin ℳ.numIntFaces)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    physEdgeOutwardNormal (ℳ.cellMap (ℳ.rightCell f)) (ℳ.rightEdge f) (1 - t) =
      -physEdgeOutwardNormal (ℳ.cellMap (ℳ.leftCell f)) (ℳ.leftEdge f) t := by
  have hrot_neg : ∀ w : Fin 2 → ℝ, rotCW (-w) = -rotCW w := fun w ↦ by
    ext i; fin_cases i <;> simp [rotCW_def]
  rw [physEdgeOutwardNormal_def, physEdgeOutwardNormal_def, ℳ.face_speed_match f ht,
    faceSpeed_def, ℳ.face_velocity_opp f ht, hrot_neg, smul_neg]

/-- A cellwise-`C¹` vector field on a curved quadrilateral mesh `ℳ`. -/
structure CellwiseC1Vec (ℳ : CurvedQuadMesh) (v : Plane → Plane) where
  /-- Local `C¹` representative on cell `k`. -/
  cellVal : Fin ℳ.numCells → Plane → Plane
  /-- Open neighborhood of `closedCell k`. -/
  cellOpen : Fin ℳ.numCells → Set Plane
  /-- Each `cellOpen k` is open. -/
  isOpen_cellOpen : ∀ k, IsOpen (cellOpen k)
  /-- Each `cellOpen k` contains `closedCell k`. -/
  closedCell_subset : ∀ k, ℳ.closedCell k ⊆ cellOpen k
  /-- Each local representative is `C¹` on `cellOpen k`. -/
  contDiffOn : ∀ k, ContDiffOn ℝ 1 (cellVal k) (cellOpen k)
  /-- Each local representative agrees with `v` on `openCell k`. -/
  eqOn_openCell : ∀ k, EqOn (cellVal k) v (ℳ.openCell k)

/-- A cellwise-`C¹` `2 × 2` tensor field on a curved quadrilateral mesh `ℳ`. -/
structure CellwiseC1Tensor (ℳ : CurvedQuadMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) where
  /-- Local `C¹` tensor representative on cell `k`. -/
  cellVal : Fin ℳ.numCells → Plane → Matrix (Fin 2) (Fin 2) ℝ
  /-- Open neighborhood of `closedCell k`. -/
  cellOpen : Fin ℳ.numCells → Set Plane
  /-- Each `cellOpen k` is open. -/
  isOpen_cellOpen : ∀ k, IsOpen (cellOpen k)
  /-- Each `cellOpen k` contains `closedCell k`. -/
  closedCell_subset : ∀ k, ℳ.closedCell k ⊆ cellOpen k
  /-- Every matrix entry of `cellVal k` is `C¹` on `cellOpen k`. -/
  contDiffOn : ∀ k (a b : Fin 2), ContDiffOn ℝ 1 (fun x ↦ cellVal k x a b) (cellOpen k)
  /-- Each local representative agrees with `S` on `openCell k`. -/
  eqOn_openCell : ∀ k, EqOn (cellVal k) S (ℳ.openCell k)

/-- Constant identity tensor `I` as a cellwise-`C¹` tensor field on `ℳ`. -/
def cellwiseC1Tensor_one (ℳ : CurvedQuadMesh) :
    ℳ.CellwiseC1Tensor (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) where
  cellVal _ _ := 1; cellOpen _ := univ; isOpen_cellOpen _ := isOpen_univ
  closedCell_subset _ := subset_univ _; contDiffOn _ _ _ := contDiffOn_const
  eqOn_openCell _ _ _ := rfl

@[simp] theorem cellwiseC1Tensor_one_cellVal (ℳ : CurvedQuadMesh) (k : Fin ℳ.numCells)
    (x : Plane) : ℳ.cellwiseC1Tensor_one.cellVal k x = 1 := by rfl

/-- The `a`-th row of a cellwise-`C¹` tensor field on `ℳ` is a cellwise-`C¹` vector field. -/
def CellwiseC1Tensor.row {ℳ : CurvedQuadMesh} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) (a : Fin 2) : CellwiseC1Vec ℳ (tensorRow S a) where
  cellVal k := tensorRow (hS.cellVal k) a; cellOpen := hS.cellOpen
  isOpen_cellOpen := hS.isOpen_cellOpen; closedCell_subset := hS.closedCell_subset
  contDiffOn k := (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun b ↦ hS.contDiffOn k a b)
  eqOn_openCell k x hx := by simp [tensorRow_def, hS.eqOn_openCell k hx]

@[simp] theorem CellwiseC1Tensor.row_cellVal {ℳ : CurvedQuadMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) (a : Fin 2)
    (k : Fin ℳ.numCells) (x : Plane) :
    (hS.row a).cellVal k x = tensorRow (hS.cellVal k) a x := by rfl

/-- Broken (elementwise) tensor-gradient contraction `(∇_h v : S)(x)`. -/
def brokenGradContract (_ℳ : CurvedQuadMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → Plane) (x : Plane) : ℝ := frobInner (vecJacobian v x) (S x)
theorem brokenGradContract_def (ℳ : CurvedQuadMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → Plane) (x : Plane) :
    ℳ.brokenGradContract S v x = frobInner (vecJacobian v x) (S x) := by rfl

/-- Broken (elementwise) divergence `(∇_h · v)(x)`. -/
def brokenDiv (_ℳ : CurvedQuadMesh) (v : Plane → Plane) (x : Plane) : ℝ := classicalDiv v x
theorem brokenDiv_def (ℳ : CurvedQuadMesh) (v : Plane → Plane) (x : Plane) :
    ℳ.brokenDiv v x = classicalDiv v x := by rfl

theorem brokenDiv_eq_brokenGradContract_one (ℳ : CurvedQuadMesh) (v : Plane → Plane) (x : Plane) :
    ℳ.brokenDiv v x = ℳ.brokenGradContract (fun _ ↦ 1) v x := by
  rw [brokenDiv_def, brokenGradContract_def, classicalDiv_eq_frobInner_one]

/-- Two-sided tensor-weighted normal jump `[[v · S n]]` across curved interior face `f`. -/
def faceTensorJump (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (f : Fin ℳ.numIntFaces) (t : ℝ) : ℝ :=
  let p := ℳ.facePoint f t; let n := ℳ.faceNormal f t
  ⟪hv.cellVal (ℳ.leftCell f) p, matMulVec (hS.cellVal (ℳ.leftCell f) p) n⟫_ℝ -
    ⟪hv.cellVal (ℳ.rightCell f) p, matMulVec (hS.cellVal (ℳ.rightCell f) p) n⟫_ℝ
theorem faceTensorJump_def (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (f : Fin ℳ.numIntFaces) (t : ℝ) :
    ℳ.faceTensorJump hS hv f t =
      ⟪hv.cellVal (ℳ.leftCell f) (ℳ.facePoint f t),
        matMulVec (hS.cellVal (ℳ.leftCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t)⟫_ℝ -
      ⟪hv.cellVal (ℳ.rightCell f) (ℳ.facePoint f t),
        matMulVec (hS.cellVal (ℳ.rightCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t)⟫_ℝ := by rfl

/-- `HasZeroTensorJump ℳ hS hv` states `[[v · S n]] = 0` on every interior face of `ℳ`. -/
def HasZeroTensorJump (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) : Prop :=
  ∀ (f : Fin ℳ.numIntFaces), ∀ t ∈ Set.Ioo (0 : ℝ) 1, ℳ.faceTensorJump hS hv f t = 0
theorem hasZeroTensorJump_iff (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    ℳ.HasZeroTensorJump hS hv ↔
      ∀ (f : Fin ℳ.numIntFaces), ∀ t ∈ Set.Ioo (0 : ℝ) 1, ℳ.faceTensorJump hS hv f t = 0 := by rfl

/-- `HasZeroNormalJump ℳ hv` states `[[v · n]] = 0` on every interior face of `ℳ`. -/
def HasZeroNormalJump (ℳ : CurvedQuadMesh) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) : Prop :=
  ℳ.HasZeroTensorJump ℳ.cellwiseC1Tensor_one hv
theorem hasZeroNormalJump_iff (ℳ : CurvedQuadMesh) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    ℳ.HasZeroNormalJump hv ↔
      ∀ (f : Fin ℳ.numIntFaces), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ℳ.faceTensorJump ℳ.cellwiseC1Tensor_one hv f t = 0 := by rfl

/-- `HasZeroRowNormalJump ℳ hS` states `[[S n]] = 0` on every interior face of `ℳ`. -/
def HasZeroRowNormalJump (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) : Prop :=
  ∀ (f : Fin ℳ.numIntFaces), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    matMulVec (hS.cellVal (ℳ.leftCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t) =
      matMulVec (hS.cellVal (ℳ.rightCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t)
theorem hasZeroRowNormalJump_iff (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) :
    ℳ.HasZeroRowNormalJump hS ↔
      ∀ (f : Fin ℳ.numIntFaces), ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        matMulVec (hS.cellVal (ℳ.leftCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t) =
          matMulVec (hS.cellVal (ℳ.rightCell f) (ℳ.facePoint f t)) (ℳ.faceNormal f t) := by rfl

/-- Total interior-face jump integral $\int_{\Gamma_0} [[v \cdot S \mathbf{n}]] u\,\mathrm{d}s$. -/
def interiorFaceJumpIntegral (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (u : Plane → ℝ) : ℝ :=
  ∑ f : Fin ℳ.numIntFaces, ∫ t in (0 : ℝ)..1,
    ℳ.faceTensorJump hS hv f t * u (ℳ.facePoint f t) * ℳ.faceSpeed f t
theorem interiorFaceJumpIntegral_def (ℳ : CurvedQuadMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (u : Plane → ℝ) :
    ℳ.interiorFaceJumpIntegral hS hv u =
      ∑ f : Fin ℳ.numIntFaces, ∫ t in (0 : ℝ)..1,
        ℳ.faceTensorJump hS hv f t * u (ℳ.facePoint f t) * ℳ.faceSpeed f t := by rfl

end CurvedQuadMesh

end Papers.arxiv_2301_04758

end
