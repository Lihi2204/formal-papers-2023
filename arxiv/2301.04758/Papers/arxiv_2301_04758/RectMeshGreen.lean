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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2301_04758.PiolaTransform

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Distributional Operators, Tensor Green's Identity, and Rectangular Meshes

This module establishes the Euclidean-plane distributional operators (`HasWeakDivOn`, `MemHDiv`,
`HasWeakGradContractOn`, `MemHGradContract`), the cellwise tensor Green's identity on a closed
rectangle (`tensor_greens_identity_rect`), and the 2D tensor-product rectangular mesh framework
(`RectMesh`, `CellwiseC1Vec`, `CellwiseC1Tensor`, `SmoothTensorOn`, broken differential operators,
row-normal continuity `HasZeroRowNormalJump`, and two-sided interior-face jump traces) from Samuel
Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor Methods*
(`arXiv:2301.04758`, Sections 2, 3.3, and 5.1).

## Main declarations

* `Papers.arxiv_2301_04758.Plane`, `Papers.arxiv_2301_04758.mkPlane`,
  `Papers.arxiv_2301_04758.unitVec`, `Papers.arxiv_2301_04758.matMulVec`,
  `Papers.arxiv_2301_04758.tensorRow`, `Papers.arxiv_2301_04758.vecJacobian`,
  `Papers.arxiv_2301_04758.classicalDiv`, `Papers.arxiv_2301_04758.classicalTensorDiv`
* `Papers.arxiv_2301_04758.HasWeakGradContractOn`, `Papers.arxiv_2301_04758.MemHGradContract`,
  `Papers.arxiv_2301_04758.HasWeakDivOn`, `Papers.arxiv_2301_04758.MemHDiv`,
  `Papers.arxiv_2301_04758.HasWeakGradContractOn.ae_eq`
* `Papers.arxiv_2301_04758.closedRect`, `Papers.arxiv_2301_04758.openRect`,
  `Papers.arxiv_2301_04758.rect_divergence_theorem`,
  `Papers.arxiv_2301_04758.tensor_greens_identity_rect`
* `Papers.arxiv_2301_04758.RectMesh`, `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Vec`,
  `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Tensor`,
  `Papers.arxiv_2301_04758.RectMesh.SmoothTensorOn`,
  `Papers.arxiv_2301_04758.RectMesh.SmoothTensorOn.toCellwiseC1Tensor`,
  `Papers.arxiv_2301_04758.RectMesh.cellwiseC1Tensor_one`,
  `Papers.arxiv_2301_04758.RectMesh.CellwiseC1Tensor.row`,
  `Papers.arxiv_2301_04758.RectMesh.brokenGradContract`,
  `Papers.arxiv_2301_04758.RectMesh.brokenDiv`,
  `Papers.arxiv_2301_04758.RectMesh.vertTensorJump`,
  `Papers.arxiv_2301_04758.RectMesh.horizTensorJump`,
  `Papers.arxiv_2301_04758.RectMesh.HasZeroTensorJump`,
  `Papers.arxiv_2301_04758.RectMesh.HasZeroNormalJump`,
  `Papers.arxiv_2301_04758.RectMesh.HasZeroRowNormalJump`,
  `Papers.arxiv_2301_04758.RectMesh.SmoothTensorOn.hasZeroRowNormalJump`,
  `Papers.arxiv_2301_04758.RectMesh.interiorFaceJumpIntegral`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  * Section 2 (, , lines 128–151): face jumps and
    broken differential operators.
  * Section 3.3 (lines 341–355): distributional $H(\mathrm{div}; \Omega)$ definition.
  * Section 5.1 (lines 536–556, Eq. line 537, ): tensor Green's identity
    (`tensor_greens_identity_rect`), distributional $\nabla v : S$, and cellwise-$C^1$
    row-wise-$H(\mathrm{div})$ tensor fields (`CellwiseC1Tensor`, `HasZeroRowNormalJump`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Set TopologicalSpace Filter Topology Metric
open scoped ContDiff Distributions Gradient InnerProductSpace Matrix

/-- The Euclidean plane `ℝ²` modeled as `EuclideanSpace ℝ (Fin 2)`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The canonical coordinate vector `mkPlane x y = (x, y)` in `Plane`. -/
def mkPlane (x y : ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- Definitional unfolding of `mkPlane`. -/
theorem mkPlane_def (x y : ℝ) : mkPlane x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := rfl

/-- First coordinate of `mkPlane x y`. -/
@[simp] theorem mkPlane_apply_zero (x y : ℝ) : mkPlane x y 0 = x := by simp [mkPlane]

/-- Second coordinate of `mkPlane x y`. -/
@[simp] theorem mkPlane_apply_one (x y : ℝ) : mkPlane x y 1 = y := by simp [mkPlane]

/-- Standard unit basis vector in `Plane` along coordinate `k : Fin 2`. -/
def unitVec (k : Fin 2) : Plane := EuclideanSpace.single k 1

/-- Coordinate form of `unitVec 0`. -/
@[simp] theorem unitVec_zero_eq : unitVec 0 = mkPlane 1 0 := by
  ext i; fin_cases i <;> simp [unitVec, mkPlane]

/-- Coordinate form of `unitVec 1`. -/
@[simp] theorem unitVec_one_eq : unitVec 1 = mkPlane 0 1 := by
  ext i; fin_cases i <;> simp [unitVec, mkPlane]

/-- Inner product against `unitVec k` extracts the `k`-th coordinate of a plane vector. -/
theorem inner_unitVec_right (v : Plane) (k : Fin 2) : ⟪v, unitVec k⟫_ℝ = v k := by
  simpa [unitVec] using EuclideanSpace.inner_single_right k (1 : ℝ) v

/-- Apply a `2 × 2` matrix `A` to a vector `v : Plane`. -/
def matMulVec (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (A *ᵥ (EuclideanSpace.equiv (Fin 2) ℝ v))

/-- Coordinate evaluation of `matMulVec`. -/
@[simp] theorem matMulVec_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) (i : Fin 2) :
    matMulVec A v i = ∑ j : Fin 2, A i j * v j := by
  simp [matMulVec, Matrix.mulVec, dotProduct]

/-- Multiplying a vector by the identity matrix leaves it unchanged. -/
@[simp] theorem matMulVec_one (v : Plane) : matMulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) v = v := by
  ext i; simp [matMulVec]

/-- Applying any `2 × 2` matrix to the zero vector returns zero. -/
@[simp] theorem matMulVec_zero (A : Matrix (Fin 2) (Fin 2) ℝ) : matMulVec A 0 = 0 := by
  ext i; simp [matMulVec_apply]

/-- Classical coordinate Jacobian matrix `(∇v)_{ij} = ∂_j v_i` of `v : Plane → Plane` at `x`. -/
def vecJacobian (v : Plane → Plane) (x : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ v x (unitVec j)) i

/-- Entrywise evaluation of `vecJacobian`. -/
theorem vecJacobian_apply (v : Plane → Plane) (x : Plane) (i j : Fin 2) :
    vecJacobian v x i j = (fderiv ℝ v x (unitVec j)) i := rfl

/-- Classical divergence `∇ · v = ∂_0 v_0 + ∂_1 v_1` of `v : Plane → Plane`. -/
def classicalDiv (v : Plane → Plane) (x : Plane) : ℝ :=
  vecJacobian v x 0 0 + vecJacobian v x 1 1

/-- Classical divergence equals the Frobenius contraction of the Jacobian against the identity. -/
theorem classicalDiv_eq_frobInner_one (v : Plane → Plane) (x : Plane) :
    classicalDiv v x = frobInner (vecJacobian v x) 1 := by
  simp [classicalDiv, frobInner_one_right, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

/-- Classical row-divergence `(∇ · S)_i = ∑_j ∂_j S_{ij}` of a `2 × 2` tensor field `S`. -/
def classicalTensorDiv (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i ↦
    ∑ j : Fin 2, fderiv ℝ (fun y ↦ S y i j) x (unitVec j)

/-- Coordinate evaluation of `classicalTensorDiv`. -/
theorem classicalTensorDiv_apply (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) (i : Fin 2) :
    classicalTensorDiv S x i = ∑ j : Fin 2, fderiv ℝ (fun y ↦ S y i j) x (unitVec j) := rfl

/-- The row-divergence of a constant tensor field vanishes identically. -/
@[simp] theorem classicalTensorDiv_const (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Plane) :
    classicalTensorDiv (fun _ ↦ A) x = 0 := by ext i; simp [classicalTensorDiv]

/-- Applying `A` to `unitVec k` selects the `k`-th column entry `A a k` in coordinate `a`. -/
theorem matMulVec_unitVec_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (k a : Fin 2) :
    matMulVec A (unitVec k) a = A a k := by
  simp [matMulVec_apply, unitVec, EuclideanSpace.single, PiLp.single_apply]

/-- The `a`-th row vector field `x ↦ (S(x)_{a,0}, S(x)_{a,1})` of a `2 × 2` tensor field `S`. -/
def tensorRow (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) (x : Plane) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (S x a)

/-- Definitional unfolding of `tensorRow`. -/
theorem tensorRow_def (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) (x : Plane) :
    tensorRow S a x = (EuclideanSpace.equiv (Fin 2) ℝ).symm (S x a) := rfl

/-- Coordinate evaluation of `tensorRow`. -/
@[simp] theorem tensorRow_apply (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2) (x : Plane)
    (b : Fin 2) : tensorRow S a x b = S x a b := rfl

/-! ### Distributional weak divergence and weak tensor-gradient contraction -/

section WeakOperators

/-- `HasWeakGradContractOn Ω S divS v w` holds when `v ∈ [L²(Ω)]²`, `w ∈ L²(Ω)`, and
`∫ u w = -∫ ⟪v, u • divS + S (∇u)⟫` for all `u : 𝓓(Ω, ℝ)`. -/
def HasWeakGradContractOn (Ω : Opens Plane) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (divS v : Plane → Plane) (w : Plane → ℝ) : Prop :=
  MemLp v 2 (volume.restrict (Ω : Set Plane)) ∧
    MemLp w 2 (volume.restrict (Ω : Set Plane)) ∧
    ∀ u : 𝓓(Ω, ℝ),
      ∫ x, (u : Plane → ℝ) x * w x =
        -∫ x, ⟪v x, (u : Plane → ℝ) x • divS x + matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ

/-- Definitional characterization of `HasWeakGradContractOn`. -/
theorem hasWeakGradContractOn_iff (Ω : Opens Plane) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (divS v : Plane → Plane) (w : Plane → ℝ) :
    HasWeakGradContractOn Ω S divS v w ↔
      MemLp v 2 (volume.restrict (Ω : Set Plane)) ∧
        MemLp w 2 (volume.restrict (Ω : Set Plane)) ∧
        ∀ u : 𝓓(Ω, ℝ),
          ∫ x, (u : Plane → ℝ) x * w x =
            -∫ x, ⟪v x, (u : Plane → ℝ) x • divS x + matMulVec (S x) (∇ (u : Plane → ℝ) x)⟫_ℝ :=
  Iff.rfl

/-- `MemHGradContract Ω S divS v` says `∇v : S ∈ L²(Ω)`. -/
def MemHGradContract (Ω : Opens Plane) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (divS v : Plane → Plane) : Prop :=
  ∃ w : Plane → ℝ, HasWeakGradContractOn Ω S divS v w

/-- Definitional characterization of `MemHGradContract`. -/
theorem memHGradContract_iff (Ω : Opens Plane) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (divS v : Plane → Plane) :
    MemHGradContract Ω S divS v ↔ ∃ w : Plane → ℝ, HasWeakGradContractOn Ω S divS v w := Iff.rfl

/-- `HasWeakDivOn Ω v g` holds when `v ∈ [L²(Ω)]²`, `g ∈ L²(Ω)`, and `∫ u g = -∫ ⟪∇u, v⟫`
for all `u : 𝓓(Ω, ℝ)`. -/
def HasWeakDivOn (Ω : Opens Plane) (v : Plane → Plane) (g : Plane → ℝ) : Prop :=
  MemLp v 2 (volume.restrict (Ω : Set Plane)) ∧
    MemLp g 2 (volume.restrict (Ω : Set Plane)) ∧
    ∀ u : 𝓓(Ω, ℝ), ∫ x, (u : Plane → ℝ) x * g x = -∫ x, ⟪∇ (u : Plane → ℝ) x, v x⟫_ℝ

/-- Definitional characterization of `HasWeakDivOn`. -/
theorem hasWeakDivOn_iff (Ω : Opens Plane) (v : Plane → Plane) (g : Plane → ℝ) :
    HasWeakDivOn Ω v g ↔
      MemLp v 2 (volume.restrict (Ω : Set Plane)) ∧
        MemLp g 2 (volume.restrict (Ω : Set Plane)) ∧
        ∀ u : 𝓓(Ω, ℝ), ∫ x, (u : Plane → ℝ) x * g x = -∫ x, ⟪∇ (u : Plane → ℝ) x, v x⟫_ℝ :=
  Iff.rfl

/-- `MemHDiv Ω v` states that `v ∈ H(div; Ω)`. -/
def MemHDiv (Ω : Opens Plane) (v : Plane → Plane) : Prop := ∃ g : Plane → ℝ, HasWeakDivOn Ω v g

/-- Definitional characterization of `MemHDiv`. -/
theorem memHDiv_iff (Ω : Opens Plane) (v : Plane → Plane) :
    MemHDiv Ω v ↔ ∃ g : Plane → ℝ, HasWeakDivOn Ω v g := Iff.rfl

/-- Weak divergence is the `S = I`, `divS = 0` special case of weak tensor-gradient contraction. -/
theorem hasWeakDivOn_iff_hasWeakGradContractOn_one (Ω : Opens Plane) (v : Plane → Plane)
    (g : Plane → ℝ) :
    HasWeakDivOn Ω v g ↔
      HasWeakGradContractOn Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) v g := by
  simp only [hasWeakDivOn_iff, hasWeakGradContractOn_iff, smul_zero, zero_add, matMulVec_one]
  constructor <;> rintro ⟨hv, hg, h⟩ <;> refine ⟨hv, hg, fun u ↦ ?_⟩ <;>
    simpa only [real_inner_comm] using h u

/-- Membership in `H(div; Ω)` is the `S = I`, `divS = 0` special case of `MemHGradContract`. -/
theorem memHDiv_iff_memHGradContract_one (Ω : Opens Plane) (v : Plane → Plane) :
    MemHDiv Ω v ↔ MemHGradContract Ω (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) v := by
  simp only [memHDiv_iff, memHGradContract_iff, hasWeakDivOn_iff_hasWeakGradContractOn_one]

/-- Uniqueness of weak tensor-gradient contraction almost everywhere on `Ω`. -/
theorem HasWeakGradContractOn.ae_eq {Ω : Opens Plane}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {divS v : Plane → Plane} {w₁ w₂ : Plane → ℝ}
    (h₁ : HasWeakGradContractOn Ω S divS v w₁) (h₂ : HasWeakGradContractOn Ω S divS v w₂) :
    w₁ =ᵐ[volume.restrict (Ω : Set Plane)] w₂ := by
  have hw₁ := locallyIntegrableOn_of_locallyIntegrable_restrict
    (h₁.2.1.locallyIntegrable one_le_two)
  have hw₂ := locallyIntegrableOn_of_locallyIntegrable_restrict
    (h₂.2.1.locallyIntegrable one_le_two)
  have key : ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set Plane) → ∫ x, φ x • (w₁ - w₂) x = 0 := fun φ hφ hφc hφs ↦ by
    have hi₁ : Integrable (fun x ↦ φ x * w₁ x) volume := by
      simpa [smul_eq_mul] using hw₁.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc hφs
    have hi₂ : Integrable (fun x ↦ φ x * w₂ x) volume := by
      simpa [smul_eq_mul] using hw₂.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc hφs
    have hsame : ∫ x, φ x * w₁ x = ∫ x, φ x * w₂ x :=
      (h₁.2.2 ⟨φ, hφ, hφc, hφs⟩).trans (h₂.2.2 ⟨φ, hφ, hφc, hφs⟩).symm
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]; rw [integral_sub hi₁ hi₂, hsame, sub_self]
  have hzero := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hw₁.sub hw₂) key
  rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
  filter_upwards [hzero] with x hx hxΩ using sub_eq_zero.mp (hx hxΩ)

end WeakOperators

/-! ### Cellwise tensor Green's identity on a closed rectangle -/

section RectGreen

/-- Closed rectangle `[a₀, b₀] × [a₁, b₁]` in `Plane`. -/
def closedRect (a₀ b₀ a₁ b₁ : ℝ) : Set Plane := {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁}

/-- Definitional unfolding of `closedRect`. -/
theorem closedRect_def (a₀ b₀ a₁ b₁ : ℝ) :
    closedRect a₀ b₀ a₁ b₁ = {x | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁} := rfl

/-- Open rectangle `(a₀, b₀) × (a₁, b₁)` in `Plane`. -/
def openRect (a₀ b₀ a₁ b₁ : ℝ) : Set Plane := {x | x 0 ∈ Ioo a₀ b₀ ∧ x 1 ∈ Ioo a₁ b₁}

/-- Definitional unfolding of `openRect`. -/
theorem openRect_def (a₀ b₀ a₁ b₁ : ℝ) :
    openRect a₀ b₀ a₁ b₁ = {x | x 0 ∈ Ioo a₀ b₀ ∧ x 1 ∈ Ioo a₁ b₁} := rfl

/-- Every `openRect` is open in `Plane`. -/
theorem isOpen_openRect (a₀ b₀ a₁ b₁ : ℝ) : IsOpen (openRect a₀ b₀ a₁ b₁) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

/-- Every `closedRect` is closed in `Plane`. -/
theorem isClosed_closedRect (a₀ b₀ a₁ b₁ : ℝ) : IsClosed (closedRect a₀ b₀ a₁ b₁) :=
  (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)

/-- Every `closedRect` is compact in `Plane`. -/
theorem isCompact_closedRect (a₀ b₀ a₁ b₁ : ℝ) : IsCompact (closedRect a₀ b₀ a₁ b₁) := by
  let e : Plane ≃ₜ ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.trans Homeomorph.finTwoArrow
  have hpre : closedRect a₀ b₀ a₁ b₁ = e ⁻¹' (Icc a₀ b₀ ×ˢ Icc a₁ b₁) := by
    ext x; simp only [closedRect, mem_preimage, mem_prod, mem_Icc, mem_ofPred_eq, e]; tauto
  rw [hpre]; exact e.isClosedEmbedding.isCompact_preimage (isCompact_Icc.prod isCompact_Icc)

/-- The open rectangle is contained in the corresponding closed rectangle. -/
theorem openRect_subset_closedRect (a₀ b₀ a₁ b₁ : ℝ) :
    openRect a₀ b₀ a₁ b₁ ⊆ closedRect a₀ b₀ a₁ b₁ := fun _ hx ↦
  ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩

private lemma continuousOn_sum_fin2 {α : Type*} [TopologicalSpace α] {s : Set α}
    (f : Fin 2 → α → ℝ) (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin 2, f i x) s := by
  simp_rw [Fin.sum_univ_two]; exact (hf 0).add (hf 1)

private def planeToProd : Plane ≃L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private theorem volume_preserving_planeToProd : MeasurePreserving planeToProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem planeToProd_symm_apply (p : ℝ × ℝ) : planeToProd.symm p = mkPlane p.1 p.2 := by
  ext i; fin_cases i <;> rfl

/-- Divergence theorem on a closed rectangle `[a₀, b₀] × [a₁, b₁]` in `Plane`. -/
theorem rect_divergence_theorem {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {F₀ F₁ : Plane → ℝ} {D₀ D₁ : Plane → Plane →L[ℝ] ℝ}
    (hc₀ : ContinuousOn F₀ (closedRect a₀ b₀ a₁ b₁))
    (hc₁ : ContinuousOn F₁ (closedRect a₀ b₀ a₁ b₁))
    (hd₀ : ∀ x ∈ openRect a₀ b₀ a₁ b₁, HasFDerivAt F₀ (D₀ x) x)
    (hd₁ : ∀ x ∈ openRect a₀ b₀ a₁ b₁, HasFDerivAt F₁ (D₁ x) x)
    (hi : IntegrableOn (fun x ↦ D₀ x (unitVec 0) + D₁ x (unitVec 1))
      (closedRect a₀ b₀ a₁ b₁)) :
    (∫ x in closedRect a₀ b₀ a₁ b₁, D₀ x (unitVec 0) + D₁ x (unitVec 1)) =
      ((∫ y in a₁..b₁, F₀ (mkPlane b₀ y)) - ∫ y in a₁..b₁, F₀ (mkPlane a₀ y)) +
        ((∫ x in a₀..b₀, F₁ (mkPlane x b₁)) - ∫ x in a₀..b₀, F₁ (mkPlane x a₁)) := by
  let e := planeToProd
  have hIcc : e ⁻¹' Icc (a₀, a₁) (b₀, b₁) = closedRect a₀ b₀ a₁ b₁ := by
    ext x; simp only [closedRect, mem_preimage, mem_Icc, mem_ofPred_eq, Prod.le_def, e,
      planeToProd]; tauto
  have hIcc' : Icc (a₀, a₁) (b₀, b₁) = e.symm ⁻¹' closedRect a₀ b₀ a₁ b₁ := by
    rw [← hIcc, e.symm_preimage_preimage]
  have he0 : e.symm (1, 0) = unitVec 0 := by rw [planeToProd_symm_apply, unitVec_zero_eq]
  have he1 : e.symm (0, 1) = unitVec 1 := by rw [planeToProd_symm_apply, unitVec_one_eq]
  have hLHS : (∫ x in closedRect a₀ b₀ a₁ b₁, D₀ x (unitVec 0) + D₁ x (unitVec 1)) =
      ∫ p in Icc (a₀, a₁) (b₀, b₁),
        (D₀ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane)) (1, 0) +
          (D₁ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane)) (0, 1) := by
    rw [← hIcc, ← volume_preserving_planeToProd.setIntegral_preimage_emb
      e.toHomeomorph.measurableEmbedding]
    refine setIntegral_congr_fun (measurableSet_Icc.preimage e.continuous.measurable) fun p _ ↦ ?_
    change D₀ p (unitVec 0) + D₁ p (unitVec 1) =
      D₀ (e.symm (e p)) (e.symm (1, 0)) + D₁ (e.symm (e p)) (e.symm (0, 1))
    rw [e.symm_apply_apply, he0, he1]
  have hsymm_pres : MeasurePreserving e.symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hi' : IntegrableOn (fun p : ℝ × ℝ ↦
      (D₀ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane)) (1, 0) +
        (D₁ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane)) (0, 1)) (Icc (a₀, a₁) (b₀, b₁)) := by
    have h1' := (hsymm_pres.integrableOn_comp_preimage e.symm.toHomeomorph.measurableEmbedding).mpr
      hi
    rw [← hIcc'] at h1'
    exact h1'.congr_fun (fun p _ ↦ by simp [he0, he1]) measurableSet_Icc
  have hopen : ∀ p ∈ Ioo a₀ b₀ ×ˢ Ioo a₁ b₁, e.symm p ∈ openRect a₀ b₀ a₁ b₁ := fun p hp ↦ by
    rw [planeToProd_symm_apply]; exact ⟨hp.1, hp.2⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    (fun p ↦ F₀ (e.symm p)) (fun p ↦ F₁ (e.symm p))
    (fun p ↦ D₀ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane))
    (fun p ↦ D₁ (e.symm p) ∘L (e.symm : ℝ × ℝ →L[ℝ] Plane)) (a₀, a₁) (b₀, b₁) ⟨h₀, h₁⟩
    (hc₀.comp e.symm.continuousOn hIcc'.subset) (hc₁.comp e.symm.continuousOn hIcc'.subset)
    (fun p hp ↦ (hd₀ (e.symm p) (hopen p hp)).comp p e.symm.hasFDerivAt)
    (fun p hp ↦ (hd₁ (e.symm p) (hopen p hp)).comp p e.symm.hasFDerivAt) hi'
  rw [hLHS, hdiv]; dsimp only [e] at *; simp_rw [planeToProd_symm_apply]; ring

/-- Tensor Green's identity on a closed rectangle `[a₀, b₀] × [a₁, b₁]`. -/
theorem tensor_greens_identity_rect {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {U : Set Plane} (hU_open : IsOpen U) (hKU : closedRect a₀ b₀ a₁ b₁ ⊆ U)
    {v : Plane → Plane} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} {u : Plane → ℝ}
    (hv : ContDiffOn ℝ 1 v U) (hS : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ S x i j) U)
    (hu : ContDiff ℝ 1 u) :
    (∫ x in closedRect a₀ b₀ a₁ b₁, frobInner (vecJacobian v x) (S x) * u x) +
      (∫ x in closedRect a₀ b₀ a₁ b₁,
        ⟪v x, u x • classicalTensorDiv S x + matMulVec (S x) (∇ u x)⟫_ℝ) =
      ((∫ y in a₁..b₁, ⟪v (mkPlane b₀ y), matMulVec (S (mkPlane b₀ y)) (unitVec 0)⟫_ℝ *
          u (mkPlane b₀ y)) -
        ∫ y in a₁..b₁, ⟪v (mkPlane a₀ y), matMulVec (S (mkPlane a₀ y)) (unitVec 0)⟫_ℝ *
          u (mkPlane a₀ y)) +
      ((∫ x in a₀..b₀, ⟪v (mkPlane x b₁), matMulVec (S (mkPlane x b₁)) (unitVec 1)⟫_ℝ *
          u (mkPlane x b₁)) -
        ∫ x in a₀..b₀, ⟪v (mkPlane x a₁), matMulVec (S (mkPlane x a₁)) (unitVec 1)⟫_ℝ *
          u (mkPlane x a₁)) := by
  let F : Fin 2 → Plane → ℝ := fun j x ↦ (∑ i : Fin 2, v x i * S x i j) * u x
  have hF_eq : ∀ j x, F j x = ⟪v x, matMulVec (S x) (unitVec j)⟫_ℝ * u x := fun j x ↦ by
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matMulVec_unitVec_apply]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hF_c1 : ∀ j, ContDiffOn ℝ 1 (F j) U := fun j ↦
    (ContDiffOn.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hv).mul (hS i j)).mul
      hu.contDiffOn
  have hF_diff : ∀ j, ∀ x ∈ U, DifferentiableAt ℝ (F j) x := fun j x hx ↦
    ((hF_c1 j).differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hx)
  have hv_diff : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx ↦
    (hv.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hx)
  have hS_diff : ∀ i j, ∀ x ∈ U, DifferentiableAt ℝ (fun y ↦ S y i j) x := fun i j x hx ↦
    ((hS i j).differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hx)
  have hdiv_point : ∀ x ∈ U, fderiv ℝ (F 0) x (unitVec 0) + fderiv ℝ (F 1) x (unitVec 1) =
      frobInner (vecJacobian v x) (S x) * u x +
        ⟪v x, u x • classicalTensorDiv S x + matMulVec (S x) (∇ u x)⟫_ℝ := fun x hx ↦ by
    have hterm : ∀ j : Fin 2, fderiv ℝ (F j) x (unitVec j) =
        (∑ i : Fin 2, (vecJacobian v x i j * S x i j +
          v x i * fderiv ℝ (fun y ↦ S y i j) x (unitVec j))) * u x +
        (∑ i : Fin 2, v x i * S x i j) * fderiv ℝ u x (unitVec j) := fun j ↦ by
      have hvi : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ v y i) x := fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hv_diff x hx)
      have hpr : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ v y i * S y i j) x := fun i ↦
        (hvi i).mul (hS_diff i j x hx)
      have h1 := fderiv_fun_mul (DifferentiableAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hpr i)
        (hu.differentiable one_ne_zero x)
      have h2 := fderiv_fun_sum fun i (_ : i ∈ Finset.univ) ↦ hpr i
      have h3 : ∀ i : Fin 2, fderiv ℝ (fun y ↦ v y i * S y i j) x (unitVec j) =
          vecJacobian v x i j * S x i j + v x i * fderiv ℝ (fun y ↦ S y i j) x (unitVec j) := by
        intro i; rw [fderiv_fun_mul (hvi i) (hS_diff i j x hx)]
        simp only [add_apply, smul_apply, smul_eq_mul]
        have hc : fderiv ℝ (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (v y)) x =
            (EuclideanSpace.proj (𝕜 := ℝ) i) ∘L fderiv ℝ v x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (hv_diff x hx).hasFDerivAt).fderiv
        have hp : fderiv ℝ (fun y ↦ v y i) x (unitVec j) = vecJacobian v x i j := by
          change (fderiv ℝ (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (v y)) x) (unitVec j) = _
          rw [hc]; rfl
        rw [hp]; ring
      change fderiv ℝ (F j) x (unitVec j) = _
      rw [h1]; simp only [add_apply, smul_apply, smul_eq_mul, h2, sum_apply, h3]; ring
    have hgrad : ∀ j : Fin 2, fderiv ℝ u x (unitVec j) = (∇ u x) j := fun j ↦ by
      rw [← inner_gradient_left (f := u) (x := x) (y := unitVec j)]
      simpa [unitVec] using EuclideanSpace.inner_single_right j (1 : ℝ) (∇ u x)
    rw [hterm 0, hterm 1]
    simp only [hgrad, frobInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, classicalTensorDiv_apply, matMulVec_apply,
      Fin.sum_univ_two]
    ring
  have hi_div : IntegrableOn (fun x ↦ fderiv ℝ (F 0) x (unitVec 0) +
      fderiv ℝ (F 1) x (unitVec 1)) (closedRect a₀ b₀ a₁ b₁) :=
    (((((hF_c1 0).continuousOn_fderiv_of_isOpen hU_open le_rfl).clm_apply continuousOn_const).add
      (((hF_c1 1).continuousOn_fderiv_of_isOpen hU_open le_rfl).clm_apply
        continuousOn_const)).mono hKU).integrableOn_compact (isCompact_closedRect a₀ b₀ a₁ b₁)
  have hT1_int : IntegrableOn (fun x ↦ frobInner (vecJacobian v x) (S x) * u x)
      (closedRect a₀ b₀ a₁ b₁) := by
    have hv_fd := hv.continuousOn_fderiv_of_isOpen hU_open le_rfl
    have hfrob : ContinuousOn (fun x ↦ frobInner (vecJacobian v x) (S x)) U := by
      simp_rw [frobInner_def]
      exact continuousOn_sum_fin2 _ fun i ↦ continuousOn_sum_fin2 _ fun j ↦
        ((EuclideanSpace.proj i).continuous.comp_continuousOn
          (hv_fd.clm_apply continuousOn_const)).mul (hS i j).continuousOn
    exact ((hfrob.mul hu.continuous.continuousOn).mono hKU).integrableOn_compact
      (isCompact_closedRect a₀ b₀ a₁ b₁)
  have hT2_int : IntegrableOn (fun x ↦ ⟪v x, u x • classicalTensorDiv S x +
      matMulVec (S x) (∇ u x)⟫_ℝ) (closedRect a₀ b₀ a₁ b₁) :=
    (hi_div.sub hT1_int).congr_fun (fun x hx ↦ by
      have hp := hdiv_point x (hKU hx); dsimp only [Pi.sub_apply]; linarith)
      (isClosed_closedRect a₀ b₀ a₁ b₁).measurableSet
  have hdiv := rect_divergence_theorem h₀ h₁ ((hF_c1 0).continuousOn.mono hKU)
    ((hF_c1 1).continuousOn.mono hKU)
    (fun x hx ↦ (hF_diff 0 x (hKU (openRect_subset_closedRect _ _ _ _ hx))).hasFDerivAt)
    (fun x hx ↦ (hF_diff 1 x (hKU (openRect_subset_closedRect _ _ _ _ hx))).hasFDerivAt) hi_div
  rw [← integral_add hT1_int hT2_int,
    setIntegral_congr_fun (isClosed_closedRect a₀ b₀ a₁ b₁).measurableSet
      fun x hx ↦ (hdiv_point x (hKU hx)).symm, hdiv]
  simp only [hF_eq]

end RectGreen

/-! ### 2D non-uniform rectangular meshes, cellwise `C¹` fields, and face jumps -/

/-- A 2D tensor-product rectangular mesh `ℳ` on `(xNode 0, xNode nx) × (yNode 0, yNode ny)`. -/
@[ext]
structure RectMesh where
  /-- Number of cells in the `x`-direction (`≥ 1`). -/
  nx : ℕ
  /-- Number of cells in the `y`-direction (`≥ 1`). -/
  ny : ℕ
  /-- Positivity of `nx`. -/
  hnx : 0 < nx
  /-- Positivity of `ny`. -/
  hny : 0 < ny
  /-- Strictly increasing `x`-grid nodes. -/
  xNode : Fin (nx + 1) → ℝ
  /-- Strictly increasing `y`-grid nodes. -/
  yNode : Fin (ny + 1) → ℝ
  /-- Strict monotonicity of `xNode`. -/
  hx_strict : StrictMono xNode
  /-- Strict monotonicity of `yNode`. -/
  hy_strict : StrictMono yNode

namespace RectMesh

/-- The open rectangular domain `Ω = (x₀, x_{nx}) × (y₀, y_{ny})`. -/
def domain (ℳ : RectMesh) : Opens Plane :=
  ⟨openRect (ℳ.xNode 0) (ℳ.xNode (Fin.last ℳ.nx)) (ℳ.yNode 0) (ℳ.yNode (Fin.last ℳ.ny)),
    isOpen_openRect _ _ _ _⟩

/-- The closed cell `K_{i,j} = [x_i, x_{i+1}] × [y_j, y_{j+1}]`. -/
def closedCell (ℳ : RectMesh) (i : Fin ℳ.nx) (j : Fin ℳ.ny) : Set Plane :=
  closedRect (ℳ.xNode i.castSucc) (ℳ.xNode i.succ) (ℳ.yNode j.castSucc) (ℳ.yNode j.succ)

/-- The open cell interior `K_{i,j}ᵒ = (x_i, x_{i+1}) × (y_j, y_{j+1})`. -/
def openCell (ℳ : RectMesh) (i : Fin ℳ.nx) (j : Fin ℳ.ny) : Set Plane :=
  openRect (ℳ.xNode i.castSucc) (ℳ.xNode i.succ) (ℳ.yNode j.castSucc) (ℳ.yNode j.succ)

/-- Definitional unfolding of `RectMesh.openCell`. -/
theorem openCell_def (ℳ : RectMesh) (i : Fin ℳ.nx) (j : Fin ℳ.ny) :
    ℳ.openCell i j =
      openRect (ℳ.xNode i.castSucc) (ℳ.xNode i.succ) (ℳ.yNode j.castSucc) (ℳ.yNode j.succ) := rfl

/-- Consecutive `x`-grid nodes are strictly ordered. -/
theorem xNode_castSucc_lt_succ (ℳ : RectMesh) (i : Fin ℳ.nx) :
    ℳ.xNode i.castSucc < ℳ.xNode i.succ := ℳ.hx_strict Fin.castSucc_lt_succ

/-- Consecutive `y`-grid nodes are strictly ordered. -/
theorem yNode_castSucc_lt_succ (ℳ : RectMesh) (j : Fin ℳ.ny) :
    ℳ.yNode j.castSucc < ℳ.yNode j.succ := ℳ.hy_strict Fin.castSucc_lt_succ

/-- Every open cell is contained in `ℳ.domain`. -/
theorem openCell_subset_domain (ℳ : RectMesh) (i : Fin ℳ.nx) (j : Fin ℳ.ny) :
    ℳ.openCell i j ⊆ (ℳ.domain : Set Plane) := fun _ hx ↦
  ⟨⟨(ℳ.hx_strict.monotone (Fin.zero_le i.castSucc)).trans_lt hx.1.1,
    hx.1.2.trans_le (ℳ.hx_strict.monotone (Fin.le_last i.succ))⟩,
   ⟨(ℳ.hy_strict.monotone (Fin.zero_le j.castSucc)).trans_lt hx.2.1,
    hx.2.2.trans_le (ℳ.hy_strict.monotone (Fin.le_last j.succ))⟩⟩

/-- Distinct open cells of a rectangular mesh are disjoint. -/
theorem openCell_disjoint (ℳ : RectMesh) {i₁ i₂ : Fin ℳ.nx} {j₁ j₂ : Fin ℳ.ny}
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : Disjoint (ℳ.openCell i₁ j₁) (ℳ.openCell i₂ j₂) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  by_cases hi : i₁ = i₂
  · subst hi; have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have := ℳ.hy_strict.monotone (by simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt :
        j₁.succ ≤ j₂.castSucc); linarith [hx₁.2.2, hx₂.2.1]
    · have := ℳ.hy_strict.monotone (by simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hgt :
        j₂.succ ≤ j₁.castSucc); linarith [hx₂.2.2, hx₁.2.1]
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · have := ℳ.hx_strict.monotone (by simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hlt :
        i₁.succ ≤ i₂.castSucc); linarith [hx₁.1.2, hx₂.1.1]
    · have := ℳ.hx_strict.monotone (by simpa [Fin.le_iff_val_le_val] using Nat.succ_le_of_lt hgt :
        i₂.succ ≤ i₁.castSucc); linarith [hx₂.1.2, hx₁.1.1]

private theorem volume_axis_line_eq_zero (k : Fin 2) (c : ℝ) :
    volume ({x : Plane | x k = c}) = 0 := by
  fin_cases k
  · have he : planeToProd ⁻¹' ({c} ×ˢ (univ : Set ℝ)) = {x : Plane | x 0 = c} := by
      ext x; simp [planeToProd]
    change volume ({x : Plane | x 0 = c}) = 0
    rw [← he, volume_preserving_planeToProd.measure_preimage
      ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet]
    simp [Measure.volume_eq_prod]
  · have he : planeToProd ⁻¹' ((univ : Set ℝ) ×ˢ {c}) = {x : Plane | x 1 = c} := by
      ext x; simp [planeToProd]
    change volume ({x : Plane | x 1 = c}) = 0
    rw [← he, volume_preserving_planeToProd.measure_preimage
      (MeasurableSet.univ.prod (MeasurableSet.singleton c)).nullMeasurableSet]
    simp [Measure.volume_eq_prod]

private theorem exists_node_interval {n : ℕ} (f : Fin (n + 1) → ℝ)
    {a : ℝ} (ha : a ∈ Ioo (f 0) (f (Fin.last n))) (hnot : ∀ k, a ≠ f k) :
    ∃ i : Fin n, a ∈ Ioo (f i.castSucc) (f i.succ) := by
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ a < f k
  have hSne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2⟩⟩
  let m := S.min' hSne
  have hm_mem : a < f m := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hm_pos : 0 < m.val := by
    by_contra h0; rw [Fin.ext (Nat.eq_zero_of_not_pos h0) (b := 0)] at hm_mem
    exact not_lt_of_gt ha.1 hm_mem
  let i : Fin n := ⟨m.val - 1, Nat.sub_lt_right_of_lt_add hm_pos m.isLt⟩
  refine ⟨i, lt_of_le_of_ne (le_of_not_gt fun hlt ↦ ?_) (hnot i.castSucc).symm,
    (Fin.ext (Nat.sub_add_cancel hm_pos) : i.succ = m) ▸ hm_mem⟩
  have hle := S.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have : m.val ≤ m.val - 1 := by simpa [i, Fin.le_iff_val_le_val] using hle
  omega

/-- The union of all open cells equals `Ω` up to a null set (the mesh skeleton). -/
theorem iUnion_openCell_ae_eq_domain (ℳ : RectMesh) :
    (⋃ p : Fin ℳ.nx × Fin ℳ.ny, ℳ.openCell p.1 p.2) =ᵐ[volume] (ℳ.domain : Set Plane) := by
  have hsub : (⋃ p : Fin ℳ.nx × Fin ℳ.ny, ℳ.openCell p.1 p.2) ⊆ (ℳ.domain : Set Plane) :=
    iUnion_subset fun p ↦ ℳ.openCell_subset_domain p.1 p.2
  refine MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, ?_⟩
  let skel : Set Plane := (⋃ k : Fin (ℳ.nx + 1), {x : Plane | x 0 = ℳ.xNode k}) ∪
    (⋃ k : Fin (ℳ.ny + 1), {x : Plane | x 1 = ℳ.yNode k})
  have hskel_zero : volume skel = 0 := measure_union_null
    (measure_iUnion_null fun _ ↦ volume_axis_line_eq_zero 0 _)
    (measure_iUnion_null fun _ ↦ volume_axis_line_eq_zero 1 _)
  refine measure_mono_null (fun x hx ↦ ?_) hskel_zero
  by_contra hnot
  simp only [skel, mem_union, mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hnot
  obtain ⟨i, hi⟩ := exists_node_interval ℳ.xNode hx.1.1 hnot.1
  obtain ⟨j, hj⟩ := exists_node_interval ℳ.yNode hx.1.2 hnot.2
  exact hx.2 (mem_iUnion.mpr ⟨(i, j), ⟨hi, hj⟩⟩)

/-- Every open cell equals its closed cell up to a null set. -/
theorem openCell_ae_eq_closedCell (ℳ : RectMesh) (i : Fin ℳ.nx) (j : Fin ℳ.ny) :
    ℳ.openCell i j =ᵐ[volume] ℳ.closedCell i j := by
  have hsub : ℳ.openCell i j ⊆ ℳ.closedCell i j := openRect_subset_closedRect _ _ _ _
  refine MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, ?_⟩
  let bd : Set Plane :=
    ({x : Plane | x 0 = ℳ.xNode i.castSucc} ∪ {x : Plane | x 0 = ℳ.xNode i.succ}) ∪
      ({x : Plane | x 1 = ℳ.yNode j.castSucc} ∪ {x : Plane | x 1 = ℳ.yNode j.succ})
  have hbd : volume bd = 0 := measure_union_null
    (measure_union_null (volume_axis_line_eq_zero 0 _) (volume_axis_line_eq_zero 0 _))
    (measure_union_null (volume_axis_line_eq_zero 1 _) (volume_axis_line_eq_zero 1 _))
  refine measure_mono_null (fun x hx ↦ ?_) hbd
  rcases hx with ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, hnot⟩
  by_contra hnbd; simp only [bd, mem_union, Set.mem_ofPred_eq, not_or] at hnbd
  exact hnot ⟨⟨lt_of_le_of_ne h0l (Ne.symm hnbd.1.1), lt_of_le_of_ne h0u hnbd.1.2⟩,
    ⟨lt_of_le_of_ne h1l (Ne.symm hnbd.2.1), lt_of_le_of_ne h1u hnbd.2.2⟩⟩

/-- Integrating over `Ω` splits as the finite sum of integrals over all closed cells `K_{i,j}`. -/
theorem setIntegral_domain_eq_sum_closedCell (ℳ : RectMesh) {f : Plane → ℝ}
    (hf : ∀ i j, IntegrableOn f (ℳ.closedCell i j)) :
    (∫ x in (ℳ.domain : Set Plane), f x) =
      ∑ i : Fin ℳ.nx, ∑ j : Fin ℳ.ny, ∫ x in ℳ.closedCell i j, f x := by
  have hint_union : (∫ x in ⋃ p : Fin ℳ.nx × Fin ℳ.ny, ℳ.openCell p.1 p.2, f x) =
      ∑ p : Fin ℳ.nx × Fin ℳ.ny, ∫ x in ℳ.openCell p.1 p.2, f x :=
    integral_iUnion_fintype (fun _ ↦ (isOpen_openRect _ _ _ _).measurableSet)
      (fun _ _ hpq ↦ ℳ.openCell_disjoint hpq)
      (fun p ↦ (hf p.1 p.2).mono_set (openRect_subset_closedRect _ _ _ _))
  rw [← setIntegral_congr_set ℳ.iUnion_openCell_ae_eq_domain, hint_union, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    setIntegral_congr_set (ℳ.openCell_ae_eq_closedCell i j)

/-- A cellwise-`C¹` vector field on `ℳ`. -/
structure CellwiseC1Vec (ℳ : RectMesh) (v : Plane → Plane) where
  /-- Local `C¹` representative on cell `(i, j)`. -/
  cellVal : Fin ℳ.nx → Fin ℳ.ny → Plane → Plane
  /-- Open neighborhood of `closedCell i j` on which `cellVal i j` is `C¹`. -/
  cellOpen : Fin ℳ.nx → Fin ℳ.ny → Set Plane
  /-- Each `cellOpen i j` is open. -/
  isOpen_cellOpen : ∀ i j, IsOpen (cellOpen i j)
  /-- Each `cellOpen i j` contains the closed cell `K_{i,j}`. -/
  closedCell_subset : ∀ i j, ℳ.closedCell i j ⊆ cellOpen i j
  /-- Each local representative is `C¹` on `cellOpen i j`. -/
  contDiffOn : ∀ i j, ContDiffOn ℝ 1 (cellVal i j) (cellOpen i j)
  /-- Each local representative agrees with `v` on the open cell `K_{i,j}ᵒ`. -/
  eqOn_openCell : ∀ i j, EqOn (cellVal i j) v (ℳ.openCell i j)

/-- A cellwise-`C¹` `2 × 2` tensor field on `ℳ`. -/
structure CellwiseC1Tensor (ℳ : RectMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) where
  /-- Local `C¹` tensor representative on cell `(i, j)`. -/
  cellVal : Fin ℳ.nx → Fin ℳ.ny → Plane → Matrix (Fin 2) (Fin 2) ℝ
  /-- Open neighborhood of `closedCell i j` on which `cellVal i j` is `C¹`. -/
  cellOpen : Fin ℳ.nx → Fin ℳ.ny → Set Plane
  /-- Each `cellOpen i j` is open. -/
  isOpen_cellOpen : ∀ i j, IsOpen (cellOpen i j)
  /-- Each `cellOpen i j` contains the closed cell `K_{i,j}`. -/
  closedCell_subset : ∀ i j, ℳ.closedCell i j ⊆ cellOpen i j
  /-- Every matrix entry of `cellVal i j` is `C¹` on `cellOpen i j`. -/
  contDiffOn : ∀ i j (a b : Fin 2), ContDiffOn ℝ 1 (fun x ↦ cellVal i j x a b) (cellOpen i j)
  /-- Each local representative agrees with `S` on the open cell `K_{i,j}ᵒ`. -/
  eqOn_openCell : ∀ i j, EqOn (cellVal i j) S (ℳ.openCell i j)

/-- A globally `C¹` tensor field `S` on an open neighborhood of `closure Ω`. -/
structure SmoothTensorOn (ℳ : RectMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ) where
  /-- Open neighborhood containing every closed cell of `ℳ`. -/
  nbhd : Set Plane
  /-- `nbhd` is open. -/
  isOpen_nbhd : IsOpen nbhd
  /-- `nbhd` contains the closed rectangle `closure Ω`. -/
  closedDomain_subset : closedRect (ℳ.xNode 0) (ℳ.xNode (Fin.last ℳ.nx))
      (ℳ.yNode 0) (ℳ.yNode (Fin.last ℳ.ny)) ⊆ nbhd
  /-- Every matrix entry of `S` is `C¹` on `nbhd`. -/
  contDiffOn : ∀ i j : Fin 2, ContDiffOn ℝ 1 (fun x ↦ S x i j) nbhd

/-- Every closed cell is contained in the open neighborhood of a `SmoothTensorOn` datum. -/
theorem SmoothTensorOn.closedCell_subset {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : SmoothTensorOn ℳ S)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) : ℳ.closedCell i j ⊆ hS.nbhd := by
  refine Subset.trans ?_ hS.closedDomain_subset
  intro x hx
  exact ⟨⟨(ℳ.hx_strict.monotone (Fin.zero_le i.castSucc)).trans hx.1.1,
    hx.1.2.trans (ℳ.hx_strict.monotone (Fin.le_last i.succ))⟩,
    ⟨(ℳ.hy_strict.monotone (Fin.zero_le j.castSucc)).trans hx.2.1,
    hx.2.2.trans (ℳ.hy_strict.monotone (Fin.le_last j.succ))⟩⟩

/-- Every globally `C¹` tensor field on a neighborhood of `closure Ω` is cellwise-`C¹`. -/
def SmoothTensorOn.toCellwiseC1Tensor {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : SmoothTensorOn ℳ S) :
    CellwiseC1Tensor ℳ S where
  cellVal _ _ := S
  cellOpen _ _ := hS.nbhd
  isOpen_cellOpen _ _ := hS.isOpen_nbhd
  closedCell_subset i j := hS.closedCell_subset i j
  contDiffOn _ _ a b := hS.contDiffOn a b
  eqOn_openCell _ _ _ _ := rfl

/-- Cellwise representative of `SmoothTensorOn.toCellwiseC1Tensor`. -/
@[simp] theorem SmoothTensorOn.toCellwiseC1Tensor_cellVal {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : SmoothTensorOn ℳ S)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) (x : Plane) : hS.toCellwiseC1Tensor.cellVal i j x = S x := rfl

/-- Constant identity tensor `I` as a cellwise-`C¹` tensor field on `ℳ`. -/
def cellwiseC1Tensor_one (ℳ : RectMesh) :
    ℳ.CellwiseC1Tensor (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) where
  cellVal _ _ _ := 1
  cellOpen _ _ := univ
  isOpen_cellOpen _ _ := isOpen_univ
  closedCell_subset _ _ := subset_univ _
  contDiffOn _ _ _ _ := contDiffOn_const
  eqOn_openCell _ _ _ _ := rfl

/-- Cellwise representative of `cellwiseC1Tensor_one`. -/
@[simp] theorem cellwiseC1Tensor_one_cellVal (ℳ : RectMesh)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) (x : Plane) :
    ℳ.cellwiseC1Tensor_one.cellVal i j x = 1 := rfl

/-- The `a`-th row of a cellwise-`C¹` tensor field is a cellwise-`C¹` vector field. -/
def CellwiseC1Tensor.row {ℳ : RectMesh} {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) (a : Fin 2) : CellwiseC1Vec ℳ (tensorRow S a) where
  cellVal i j := tensorRow (hS.cellVal i j) a
  cellOpen := hS.cellOpen
  isOpen_cellOpen := hS.isOpen_cellOpen
  closedCell_subset := hS.closedCell_subset
  contDiffOn i j :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun b ↦ hS.contDiffOn i j a b)
  eqOn_openCell i j x hx := by simp [tensorRow_def, hS.eqOn_openCell i j hx]

/-- Cellwise representative of `CellwiseC1Tensor.row`. -/
@[simp] theorem CellwiseC1Tensor.row_cellVal {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : CellwiseC1Tensor ℳ S) (a : Fin 2)
    (i : Fin ℳ.nx) (j : Fin ℳ.ny) (x : Plane) :
    (hS.row a).cellVal i j x = tensorRow (hS.cellVal i j) a x := rfl

/-- Broken (elementwise) tensor-gradient contraction `(∇_h v : S)(x)`. -/
def brokenGradContract (_ℳ : RectMesh) (S : Plane → Matrix (Fin 2) (Fin 2) ℝ)
    (v : Plane → Plane) (x : Plane) : ℝ := frobInner (vecJacobian v x) (S x)

/-- Broken (elementwise) divergence `(∇_h · v)(x)`. -/
def brokenDiv (_ℳ : RectMesh) (v : Plane → Plane) (x : Plane) : ℝ := classicalDiv v x

/-- The broken divergence equals the broken contraction against the identity tensor. -/
theorem brokenDiv_eq_brokenGradContract_one (ℳ : RectMesh) (v : Plane → Plane) (x : Plane) :
    ℳ.brokenDiv v x = ℳ.brokenGradContract (fun _ ↦ 1) v x := by
  simp [brokenDiv, brokenGradContract, classicalDiv_eq_frobInner_one]

/-- Jump `[[v · S e₀]]` across the vertical interior face `{x_{i+1}} × (y_j, y_{j+1})`. -/
def vertTensorJump (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny) (y : ℝ) : ℝ :=
  let iL : Fin ℳ.nx := ⟨i.val, by omega⟩; let iR : Fin ℳ.nx := ⟨i.val + 1, by omega⟩
  let p := mkPlane (ℳ.xNode iL.succ) y
  ⟪hv.cellVal iL j p, matMulVec (hS.cellVal iL j p) (unitVec 0)⟫_ℝ -
    ⟪hv.cellVal iR j p, matMulVec (hS.cellVal iR j p) (unitVec 0)⟫_ℝ

/-- Definitional unfolding of `RectMesh.vertTensorJump`. -/
theorem vertTensorJump_def (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny) (y : ℝ) :
    ℳ.vertTensorJump hS hv i j y =
      let iL : Fin ℳ.nx := ⟨i.val, by omega⟩; let iR : Fin ℳ.nx := ⟨i.val + 1, by omega⟩
      let p := mkPlane (ℳ.xNode iL.succ) y
      ⟪hv.cellVal iL j p, matMulVec (hS.cellVal iL j p) (unitVec 0)⟫_ℝ -
        ⟪hv.cellVal iR j p, matMulVec (hS.cellVal iR j p) (unitVec 0)⟫_ℝ := rfl

/-- Jump `[[v · S e₁]]` across the horizontal interior face `(x_i, x_{i+1}) × {y_{j+1}}`. -/
def horizTensorJump (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)) (x : ℝ) : ℝ :=
  let jB : Fin ℳ.ny := ⟨j.val, by omega⟩; let jT : Fin ℳ.ny := ⟨j.val + 1, by omega⟩
  let p := mkPlane x (ℳ.yNode jB.succ)
  ⟪hv.cellVal i jB p, matMulVec (hS.cellVal i jB p) (unitVec 1)⟫_ℝ -
    ⟪hv.cellVal i jT p, matMulVec (hS.cellVal i jT p) (unitVec 1)⟫_ℝ

/-- Definitional unfolding of `RectMesh.horizTensorJump`. -/
theorem horizTensorJump_def (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)) (x : ℝ) :
    ℳ.horizTensorJump hS hv i j x =
      let jB : Fin ℳ.ny := ⟨j.val, by omega⟩; let jT : Fin ℳ.ny := ⟨j.val + 1, by omega⟩
      let p := mkPlane x (ℳ.yNode jB.succ)
      ⟪hv.cellVal i jB p, matMulVec (hS.cellVal i jB p) (unitVec 1)⟫_ℝ -
        ⟪hv.cellVal i jT p, matMulVec (hS.cellVal i jT p) (unitVec 1)⟫_ℝ := rfl

/-- `HasZeroTensorJump ℳ hS hv` states `[[v · S n]] = 0` on every interior face `F ∈ Γ₀`. -/
def HasZeroTensorJump (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) : Prop :=
  (∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
      ∀ y ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ), ℳ.vertTensorJump hS hv i j y = 0) ∧
    (∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
      ∀ x ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ), ℳ.horizTensorJump hS hv i j x = 0)

/-- Definitional characterization of `HasZeroTensorJump`. -/
theorem hasZeroTensorJump_iff (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    ℳ.HasZeroTensorJump hS hv ↔
      (∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
        ∀ y ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ), ℳ.vertTensorJump hS hv i j y = 0) ∧
      (∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
        ∀ x ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ), ℳ.horizTensorJump hS hv i j x = 0) :=
  Iff.rfl

/-- `HasZeroNormalJump ℳ hv` states `[[v · n]] = 0` on every interior face `F ∈ Γ₀`. -/
def HasZeroNormalJump (ℳ : RectMesh) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) : Prop :=
  ℳ.HasZeroTensorJump ℳ.cellwiseC1Tensor_one hv

/-- Definitional characterization of `HasZeroNormalJump`. -/
theorem hasZeroNormalJump_iff (ℳ : RectMesh) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v) :
    ℳ.HasZeroNormalJump hv ↔
      (∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
        ∀ y ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ),
          ℳ.vertTensorJump ℳ.cellwiseC1Tensor_one hv i j y = 0) ∧
      (∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
        ∀ x ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ),
          ℳ.horizTensorJump ℳ.cellwiseC1Tensor_one hv i j x = 0) :=
  Iff.rfl

/-- `HasZeroRowNormalJump ℳ hS` states `[[S n]] = 0` on every interior face `F ∈ Γ₀`, meaning each
row of `S` has continuous normal trace across interior faces. -/
def HasZeroRowNormalJump (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) : Prop :=
  (∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
      ∀ y ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ),
        matMulVec (hS.cellVal ⟨i.val, by omega⟩ j
            (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) (unitVec 0) =
          matMulVec (hS.cellVal ⟨i.val + 1, by omega⟩ j
            (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) (unitVec 0)) ∧
    (∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
      ∀ x ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ),
        matMulVec (hS.cellVal i ⟨j.val, by omega⟩
            (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) (unitVec 1) =
          matMulVec (hS.cellVal i ⟨j.val + 1, by omega⟩
            (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) (unitVec 1))

/-- Definitional characterization of `HasZeroRowNormalJump`. -/
theorem hasZeroRowNormalJump_iff (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) :
    ℳ.HasZeroRowNormalJump hS ↔
      (∀ (i : Fin (ℳ.nx - 1)) (j : Fin ℳ.ny),
        ∀ y ∈ Ioo (ℳ.yNode j.castSucc) (ℳ.yNode j.succ),
          matMulVec (hS.cellVal ⟨i.val, by omega⟩ j
              (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) (unitVec 0) =
            matMulVec (hS.cellVal ⟨i.val + 1, by omega⟩ j
              (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) (unitVec 0)) ∧
      (∀ (i : Fin ℳ.nx) (j : Fin (ℳ.ny - 1)),
        ∀ x ∈ Ioo (ℳ.xNode i.castSucc) (ℳ.xNode i.succ),
          matMulVec (hS.cellVal i ⟨j.val, by omega⟩
              (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) (unitVec 1) =
            matMulVec (hS.cellVal i ⟨j.val + 1, by omega⟩
              (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) (unitVec 1)) :=
  Iff.rfl

/-- Every globally `C¹` tensor field automatically has zero row-normal jump across interior
faces. -/
theorem SmoothTensorOn.hasZeroRowNormalJump {ℳ : RectMesh}
    {S : Plane → Matrix (Fin 2) (Fin 2) ℝ} (hS : SmoothTensorOn ℳ S) :
    ℳ.HasZeroRowNormalJump hS.toCellwiseC1Tensor :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- Total interior-face jump integral `∫_{Γ₀} [[v · S n]] u ds`. -/
def interiorFaceJumpIntegral (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (u : Plane → ℝ) : ℝ :=
  (∑ i : Fin (ℳ.nx - 1), ∑ j : Fin ℳ.ny,
    ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
      ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) +
  (∑ i : Fin ℳ.nx, ∑ j : Fin (ℳ.ny - 1),
    ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
      ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩)))

/-- Definitional unfolding of `RectMesh.interiorFaceJumpIntegral`. -/
theorem interiorFaceJumpIntegral_def (ℳ : RectMesh) {S : Plane → Matrix (Fin 2) (Fin 2) ℝ}
    (hS : CellwiseC1Tensor ℳ S) {v : Plane → Plane} (hv : CellwiseC1Vec ℳ v)
    (u : Plane → ℝ) :
    ℳ.interiorFaceJumpIntegral hS hv u =
      (∑ i : Fin (ℳ.nx - 1), ∑ j : Fin ℳ.ny,
        ∫ y in ℳ.yNode j.castSucc..ℳ.yNode j.succ,
          ℳ.vertTensorJump hS hv i j y * u (mkPlane (ℳ.xNode ⟨i.val + 1, by omega⟩) y)) +
      (∑ i : Fin ℳ.nx, ∑ j : Fin (ℳ.ny - 1),
        ∫ x in ℳ.xNode i.castSucc..ℳ.xNode i.succ,
          ℳ.horizTensorJump hS hv i j x * u (mkPlane x (ℳ.yNode ⟨j.val + 1, by omega⟩))) := rfl

end RectMesh

end Papers.arxiv_2301_04758

end
