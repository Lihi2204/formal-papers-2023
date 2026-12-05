module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Papers.arxiv_2302_07997.LegendreAndHessian

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Spatial Differential Operators, Symmetric Tensor Fields, and Field Phase Space

This module defines the 3D spatial Laplacian `laplacian3`, the spatial `L²` pairing `l2Inner3`,
symmetric `3 × 3` Schwartz tensor fields `SymTensor3Field` (`l2InnerSym3`, `trace`, `idSmul`,
`partial3Op`, `laplacianOp`, `eval`, `symBasis`), the 22-component spatial field space
`FieldConfig3`, and the 44-component canonical phase space
`PhaseSpace = FieldConfig3 × FieldConfig3`.

## Main declarations

- `Papers.arxiv_2302_07997.laplacian3`, `schwartzMul3`, `l2Inner3`: 3D spatial Laplacian,
  pointwise Schwartz product, and spatial `L²` inner product.
- `Papers.arxiv_2302_07997.SymTensor3Field`, `l2InnerSym3`: symmetric `3 × 3` Schwartz tensor
  fields with `trace`, `idSmul`, `partial3Op`, `laplacianOp`, `eval`, and `symBasis`.
- `Papers.arxiv_2302_07997.FieldConfig3`, `PhaseSpace`, `l2InnerFieldConfig3`: 22-field
  configuration/momentum space `{K_{ab}, h_{ab}, h_{0a}, h_{00}, λ^{ab}}` and 44-field phase space.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2 (lines 81–125):
- Spatial phase-space variables `(𝒬^{(μ)}, 𝒫^{(μ)})`: `FieldConfig3`, `PhaseSpace`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. 3D Schwartz Differential and `L²` Calculus -/

/-- Three-dimensional spatial Laplacian `∇² f = ∑ i : Fin 3, ∂_i ∂_i f` on `𝓢(Space3, ℝ)`. -/
def laplacian3 (f : 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) :=
  ∑ i : Fin 3, partial3 i (partial3 i f)

lemma laplacian3_def (f : 𝓢(Space3, ℝ)) :
    laplacian3 f = ∑ i : Fin 3, partial3 i (partial3 i f) := by rfl

@[simp]
theorem laplacian3_apply (f : 𝓢(Space3, ℝ)) (x : Space3) :
    laplacian3 f x = ∑ i : Fin 3, partial3 i (partial3 i f) x := by
  simp [laplacian3_def]

@[simp]
theorem laplacian3_add (f g : 𝓢(Space3, ℝ)) :
    laplacian3 (f + g) = laplacian3 f + laplacian3 g := by
  simp [laplacian3_def, Finset.sum_add_distrib]

@[simp]
theorem laplacian3_smul (c : ℝ) (f : 𝓢(Space3, ℝ)) :
    laplacian3 (c • f) = c • laplacian3 f := by
  simp [laplacian3_def, Finset.smul_sum]

@[simp]
theorem laplacian3_sub (f g : 𝓢(Space3, ℝ)) :
    laplacian3 (f - g) = laplacian3 f - laplacian3 g := by
  simp [laplacian3_def, Finset.sum_sub_distrib]

@[simp]
theorem laplacian3_neg (f : 𝓢(Space3, ℝ)) : laplacian3 (-f) = -laplacian3 f := by
  simp [laplacian3_def, Finset.sum_neg_distrib]

@[simp]
theorem laplacian3_zero : laplacian3 0 = 0 := by
  simp [laplacian3_def]

theorem laplacian3_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Space3, ℝ)) :
    laplacian3 (∑ i ∈ s, f i) = ∑ i ∈ s, laplacian3 (f i) := by
  simp only [laplacian3_def, partial3_sum]
  exact Finset.sum_comm

theorem partial3_laplacian3 (i : Fin 3) (f : 𝓢(Space3, ℝ)) :
    partial3 i (laplacian3 f) = laplacian3 (partial3 i f) := by
  simp only [laplacian3_def, partial3_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partial3_comm i j, partial3_comm i j]

/-- Pointwise product of two 3D Schwartz functions as a 3D Schwartz function. -/
def schwartzMul3 (f g : 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g

lemma schwartzMul3_def (f g : 𝓢(Space3, ℝ)) :
    schwartzMul3 f g = SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g := by rfl

@[simp]
theorem schwartzMul3_apply (f g : 𝓢(Space3, ℝ)) (x : Space3) :
    schwartzMul3 f g x = f x * g x := by rfl

/-- Spatial `L²` pairing `∫ f(x) g(x) d³x` of 3D Schwartz functions. -/
def l2Inner3 (f g : 𝓢(Space3, ℝ)) : ℝ :=
  ∫ x : Space3, f x * g x

lemma l2Inner3_def (f g : 𝓢(Space3, ℝ)) :
    l2Inner3 f g = ∫ x : Space3, f x * g x := by rfl

theorem l2Inner3_comm (f g : 𝓢(Space3, ℝ)) : l2Inner3 f g = l2Inner3 g f := by
  simp only [l2Inner3_def, mul_comm]

@[simp] theorem l2Inner3_zero_left (g : 𝓢(Space3, ℝ)) : l2Inner3 0 g = 0 := by simp [l2Inner3_def]
@[simp] theorem l2Inner3_zero_right (f : 𝓢(Space3, ℝ)) : l2Inner3 f 0 = 0 := by simp [l2Inner3_def]

theorem l2Inner3_add_left (f₁ f₂ g : 𝓢(Space3, ℝ)) :
    l2Inner3 (f₁ + f₂) g = l2Inner3 f₁ g + l2Inner3 f₂ g := by
  simp only [l2Inner3_def, add_apply, add_mul]
  exact integral_add (schwartzMul3 f₁ g).integrable (schwartzMul3 f₂ g).integrable

theorem l2Inner3_add_right (f g₁ g₂ : 𝓢(Space3, ℝ)) :
    l2Inner3 f (g₁ + g₂) = l2Inner3 f g₁ + l2Inner3 f g₂ := by
  rw [l2Inner3_comm, l2Inner3_add_left, l2Inner3_comm g₁ f, l2Inner3_comm g₂ f]

theorem l2Inner3_smul_left (c : ℝ) (f g : 𝓢(Space3, ℝ)) :
    l2Inner3 (c • f) g = c * l2Inner3 f g := by
  simp only [l2Inner3_def, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem l2Inner3_smul_right (c : ℝ) (f g : 𝓢(Space3, ℝ)) :
    l2Inner3 f (c • g) = c * l2Inner3 f g := by
  rw [l2Inner3_comm, l2Inner3_smul_left, l2Inner3_comm]

theorem l2Inner3_neg_left (f g : 𝓢(Space3, ℝ)) : l2Inner3 (-f) g = -l2Inner3 f g := by
  rw [← neg_one_smul ℝ f, l2Inner3_smul_left]; ring

theorem l2Inner3_neg_right (f g : 𝓢(Space3, ℝ)) : l2Inner3 f (-g) = -l2Inner3 f g := by
  rw [← neg_one_smul ℝ g, l2Inner3_smul_right]; ring

theorem l2Inner3_sub_left (f₁ f₂ g : 𝓢(Space3, ℝ)) :
    l2Inner3 (f₁ - f₂) g = l2Inner3 f₁ g - l2Inner3 f₂ g := by
  simp only [sub_eq_add_neg, l2Inner3_add_left, l2Inner3_neg_left]

theorem l2Inner3_sub_right (f g₁ g₂ : 𝓢(Space3, ℝ)) :
    l2Inner3 f (g₁ - g₂) = l2Inner3 f g₁ - l2Inner3 f g₂ := by
  simp only [sub_eq_add_neg, l2Inner3_add_right, l2Inner3_neg_right]

theorem l2Inner3_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Space3, ℝ)) (g : 𝓢(Space3, ℝ)) :
    l2Inner3 (∑ i ∈ s, f i) g = ∑ i ∈ s, l2Inner3 (f i) g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, l2Inner3_add_left, ih]

theorem l2Inner3_sum_right {ι : Type*} (s : Finset ι) (f : 𝓢(Space3, ℝ)) (g : ι → 𝓢(Space3, ℝ)) :
    l2Inner3 f (∑ i ∈ s, g i) = ∑ i ∈ s, l2Inner3 f (g i) := by
  rw [l2Inner3_comm, l2Inner3_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ l2Inner3_comm _ _

theorem l2Inner3_self_nonneg (f : 𝓢(Space3, ℝ)) : 0 ≤ l2Inner3 f f :=
  integral_nonneg fun x ↦ mul_self_nonneg (f x)

theorem l2Inner3_self_eq_zero_iff (f : 𝓢(Space3, ℝ)) : l2Inner3 f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hnonneg : (0 : Space3 → ℝ) ≤ᵐ[volume] fun x ↦ f x * f x :=
      Filter.Eventually.of_forall fun x ↦ mul_self_nonneg (f x)
    have hint : Integrable (fun x : Space3 ↦ f x * f x) := (schwartzMul3 f f).integrable
    have hae : (fun x : Space3 ↦ f x * f x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h
    have hpt : (fun x : Space3 ↦ f x * f x) = 0 :=
      ((f.continuous.mul f.continuous).ae_eq_iff_eq volume continuous_zero).mp hae
    ext x
    exact mul_self_eq_zero.mp (congrFun hpt x)
  · rintro rfl; simp

theorem l2Inner3_partial3_right (f g : 𝓢(Space3, ℝ)) (i : Fin 3) :
    l2Inner3 f (partial3 i g) = -l2Inner3 (partial3 i f) g := by
  simp only [l2Inner3_def, partial3_def]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (space3Basis i)

theorem l2Inner3_partial3_left (f g : 𝓢(Space3, ℝ)) (i : Fin 3) :
    l2Inner3 (partial3 i f) g = -l2Inner3 f (partial3 i g) := by
  rw [l2Inner3_partial3_right, neg_neg]

theorem l2Inner3_laplacian3_right (f g : 𝓢(Space3, ℝ)) :
    l2Inner3 f (laplacian3 g) = l2Inner3 (laplacian3 f) g := by
  simp only [laplacian3_def, l2Inner3_sum_right, l2Inner3_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [l2Inner3_partial3_right, l2Inner3_partial3_right, neg_neg]

/-! ### 2. 3D Symmetric Tensor Fields and Field Phase Space -/

/-- Symmetric `3 × 3` spatial Schwartz tensor field `A_{ij} = A_{ji}` on `Space3`. -/
@[ext]
public structure SymTensor3Field where
  /-- Component Schwartz function `A_{ij}` for `i, j : Fin 3`. -/
  entry : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)
  /-- Symmetry `A_{ij} = A_{ji}`. -/
  symm : ∀ i j : Fin 3, entry i j = entry j i

instance : Zero SymTensor3Field where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩

instance : Add SymTensor3Field where
  add A B := ⟨fun i j ↦ A.entry i j + B.entry i j, fun i j ↦ by rw [A.symm, B.symm]⟩

instance : Neg SymTensor3Field where
  neg A := ⟨fun i j ↦ -A.entry i j, fun i j ↦ by rw [A.symm]⟩

instance : Sub SymTensor3Field where
  sub A B := ⟨fun i j ↦ A.entry i j - B.entry i j, fun i j ↦ by rw [A.symm, B.symm]⟩

instance : SMul ℝ SymTensor3Field where
  smul c A := ⟨fun i j ↦ c • A.entry i j, fun i j ↦ by rw [A.symm]⟩

@[simp] theorem SymTensor3Field.zero_entry (i j : Fin 3) :
    (0 : SymTensor3Field).entry i j = 0 := by rfl
@[simp] theorem SymTensor3Field.add_entry (A B : SymTensor3Field) (i j : Fin 3) :
    (A + B).entry i j = A.entry i j + B.entry i j := by rfl
@[simp] theorem SymTensor3Field.neg_entry (A : SymTensor3Field) (i j : Fin 3) :
    (-A).entry i j = -A.entry i j := by rfl
@[simp] theorem SymTensor3Field.sub_entry (A B : SymTensor3Field) (i j : Fin 3) :
    (A - B).entry i j = A.entry i j - B.entry i j := by rfl
@[simp] theorem SymTensor3Field.smul_entry (c : ℝ) (A : SymTensor3Field) (i j : Fin 3) :
    (c • A).entry i j = c • A.entry i j := by rfl

instance : AddCommGroup SymTensor3Field where
  add_assoc a b c := by ext i j x; simp [add_assoc]
  zero_add a := by ext i j x; simp
  add_zero a := by ext i j x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i j x; simp
  add_comm a b := by ext i j x; simp [add_comm]
  sub_eq_add_neg a b := by ext i j x; simp [sub_eq_add_neg]

instance : Module ℝ SymTensor3Field where
  one_smul a := by ext i j x; simp
  mul_smul c d a := by ext i j x; simp [mul_smul]
  smul_zero c := by ext i j x; simp
  smul_add c a b := by ext i j x; simp [smul_add]
  add_smul c d a := by ext i j x; simp [add_smul]
  zero_smul a := by ext i j x; simp

@[simp]
theorem SymTensor3Field.sum_entry {ι : Type*} (s : Finset ι) (f : ι → SymTensor3Field)
    (i j : Fin 3) : (∑ k ∈ s, f k).entry i j = ∑ k ∈ s, (f k).entry i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

/-- Spatial trace linear map `A ↦ ∑ i, A_{ii}` on `SymTensor3Field`. -/
def SymTensor3Field.trace : SymTensor3Field →ₗ[ℝ] 𝓢(Space3, ℝ) where
  toFun A := ∑ i : Fin 3, A.entry i i
  map_add' A B := by simp [Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum]

lemma SymTensor3Field.trace_def (A : SymTensor3Field) :
    A.trace = ∑ i : Fin 3, A.entry i i := by rfl

@[simp]
theorem SymTensor3Field.trace_apply (A : SymTensor3Field) :
    A.trace = ∑ i : Fin 3, A.entry i i := by rfl

/-- Scalar-multiple identity tensor field `φ ↦ δ_{ij} φ` in `SymTensor3Field`. -/
def SymTensor3Field.idSmul : 𝓢(Space3, ℝ) →ₗ[ℝ] SymTensor3Field where
  toFun φ := ⟨fun i j ↦ if i = j then φ else 0,
    fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]⟩
  map_add' φ ψ := by ext i j x; by_cases h : i = j <;> simp [h]
  map_smul' c φ := by ext i j x; by_cases h : i = j <;> simp [h]

lemma SymTensor3Field.idSmul_def (φ : 𝓢(Space3, ℝ)) :
    SymTensor3Field.idSmul φ = ⟨fun i j ↦ if i = j then φ else 0,
      fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]⟩ := by rfl

@[simp]
theorem SymTensor3Field.idSmul_entry (φ : 𝓢(Space3, ℝ)) (i j : Fin 3) :
    (SymTensor3Field.idSmul φ).entry i j = if i = j then φ else 0 := by rfl

theorem SymTensor3Field.trace_idSmul (φ : 𝓢(Space3, ℝ)) :
    (SymTensor3Field.idSmul φ).trace = (3 : ℝ) • φ := by
  simp only [SymTensor3Field.trace_apply, SymTensor3Field.idSmul_entry, Fin.sum_univ_three]
  ext x
  simp only [reduceIte, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Componentwise spatial partial derivative `∂_k` on `SymTensor3Field`. -/
def SymTensor3Field.partial3Op (k : Fin 3) : SymTensor3Field →ₗ[ℝ] SymTensor3Field where
  toFun A := ⟨fun i j ↦ partial3 k (A.entry i j), fun i j ↦ by rw [A.symm]⟩
  map_add' A B := by ext i j x; simp
  map_smul' c A := by ext i j x; simp

lemma SymTensor3Field.partial3Op_def (k : Fin 3) (A : SymTensor3Field) :
    SymTensor3Field.partial3Op k A =
      ⟨fun i j ↦ partial3 k (A.entry i j), fun i j ↦ by rw [A.symm]⟩ := by rfl

@[simp]
theorem SymTensor3Field.partial3Op_entry (k : Fin 3) (A : SymTensor3Field) (i j : Fin 3) :
    (SymTensor3Field.partial3Op k A).entry i j = partial3 k (A.entry i j) := by rfl

/-- Componentwise spatial Laplacian `∇²` on `SymTensor3Field`. -/
def SymTensor3Field.laplacianOp : SymTensor3Field →ₗ[ℝ] SymTensor3Field where
  toFun A := ⟨fun i j ↦ laplacian3 (A.entry i j), fun i j ↦ by rw [A.symm]⟩
  map_add' A B := by ext i j x; simp
  map_smul' c A := by ext i j x; simp

lemma SymTensor3Field.laplacianOp_def (A : SymTensor3Field) :
    SymTensor3Field.laplacianOp A =
      ⟨fun i j ↦ laplacian3 (A.entry i j), fun i j ↦ by rw [A.symm]⟩ := by rfl

@[simp]
theorem SymTensor3Field.laplacianOp_entry (A : SymTensor3Field) (i j : Fin 3) :
    (SymTensor3Field.laplacianOp A).entry i j = laplacian3 (A.entry i j) := by rfl

/-- Pointwise evaluation `A(x) : SymTensor3` of a `SymTensor3Field` at `x : Space3`. -/
def SymTensor3Field.eval (A : SymTensor3Field) (x : Space3) : SymTensor3 where
  entry i j := A.entry i j x
  symm i j := by rw [A.symm]

lemma SymTensor3Field.eval_def (A : SymTensor3Field) (x : Space3) :
    A.eval x = ⟨fun i j ↦ A.entry i j x, fun i j ↦ by rw [A.symm]⟩ := by rfl

@[simp]
theorem SymTensor3Field.eval_entry (A : SymTensor3Field) (x : Space3) (i j : Fin 3) :
    (A.eval x).entry i j = A.entry i j x := by rfl

/-- Symmetrized tensor test element `(1/2)(δ_i^r δ_j^s + δ_j^r δ_i^s) φ` in `SymTensor3Field`. -/
def SymTensor3Field.symBasis (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) : SymTensor3Field where
  entry r s :=
    ((1 / 2 : ℝ) * ((if i = r then (1 : ℝ) else 0) * (if j = s then 1 else 0) +
      (if j = r then 1 else 0) * (if i = s then 1 else 0))) • φ
  symm r s := by congr 1; ring

lemma SymTensor3Field.symBasis_def (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    SymTensor3Field.symBasis i j φ =
      ⟨fun r s ↦ ((1 / 2 : ℝ) * ((if i = r then (1 : ℝ) else 0) * (if j = s then 1 else 0) +
        (if j = r then 1 else 0) * (if i = s then 1 else 0))) • φ,
        fun r s ↦ by congr 1; ring⟩ := by rfl

@[simp]
theorem SymTensor3Field.symBasis_entry (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (r s : Fin 3) :
    (SymTensor3Field.symBasis i j φ).entry r s =
      ((1 / 2 : ℝ) * ((if i = r then (1 : ℝ) else 0) * (if j = s then 1 else 0) +
        (if j = r then 1 else 0) * (if i = s then 1 else 0))) • φ := by rfl

/-- `L²` inner product `∑ i j, ∫ A_{ij}(x) B_{ij}(x) d³x` on `SymTensor3Field`. -/
def l2InnerSym3 (A B : SymTensor3Field) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (B.entry i j)

lemma l2InnerSym3_def (A B : SymTensor3Field) :
    l2InnerSym3 A B = ∑ i : Fin 3, ∑ j : Fin 3, l2Inner3 (A.entry i j) (B.entry i j) := by rfl

theorem l2InnerSym3_comm (A B : SymTensor3Field) : l2InnerSym3 A B = l2InnerSym3 B A := by
  simp only [l2InnerSym3_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ l2Inner3_comm _ _

@[simp] theorem l2InnerSym3_zero_left (B : SymTensor3Field) : l2InnerSym3 0 B = 0 := by
  simp [l2InnerSym3_def]
@[simp] theorem l2InnerSym3_zero_right (A : SymTensor3Field) : l2InnerSym3 A 0 = 0 := by
  simp [l2InnerSym3_def]

theorem l2InnerSym3_add_left (A₁ A₂ B : SymTensor3Field) :
    l2InnerSym3 (A₁ + A₂) B = l2InnerSym3 A₁ B + l2InnerSym3 A₂ B := by
  simp only [l2InnerSym3_def, SymTensor3Field.add_entry, l2Inner3_add_left, Finset.sum_add_distrib]

theorem l2InnerSym3_add_right (A B₁ B₂ : SymTensor3Field) :
    l2InnerSym3 A (B₁ + B₂) = l2InnerSym3 A B₁ + l2InnerSym3 A B₂ := by
  rw [l2InnerSym3_comm, l2InnerSym3_add_left, l2InnerSym3_comm B₁ A, l2InnerSym3_comm B₂ A]

theorem l2InnerSym3_smul_left (c : ℝ) (A B : SymTensor3Field) :
    l2InnerSym3 (c • A) B = c * l2InnerSym3 A B := by
  simp only [l2InnerSym3_def, SymTensor3Field.smul_entry, l2Inner3_smul_left, Finset.mul_sum]

theorem l2InnerSym3_smul_right (c : ℝ) (A B : SymTensor3Field) :
    l2InnerSym3 A (c • B) = c * l2InnerSym3 A B := by
  rw [l2InnerSym3_comm, l2InnerSym3_smul_left, l2InnerSym3_comm]

theorem l2InnerSym3_neg_left (A B : SymTensor3Field) :
    l2InnerSym3 (-A) B = -l2InnerSym3 A B := by
  rw [← neg_one_smul ℝ A, l2InnerSym3_smul_left]; ring

theorem l2InnerSym3_neg_right (A B : SymTensor3Field) :
    l2InnerSym3 A (-B) = -l2InnerSym3 A B := by
  rw [← neg_one_smul ℝ B, l2InnerSym3_smul_right]; ring

theorem l2InnerSym3_sub_left (A₁ A₂ B : SymTensor3Field) :
    l2InnerSym3 (A₁ - A₂) B = l2InnerSym3 A₁ B - l2InnerSym3 A₂ B := by
  simp only [sub_eq_add_neg, l2InnerSym3_add_left, l2InnerSym3_neg_left]

theorem l2InnerSym3_sub_right (A B₁ B₂ : SymTensor3Field) :
    l2InnerSym3 A (B₁ - B₂) = l2InnerSym3 A B₁ - l2InnerSym3 A B₂ := by
  simp only [sub_eq_add_neg, l2InnerSym3_add_right, l2InnerSym3_neg_right]

theorem l2InnerSym3_self_nonneg (A : SymTensor3Field) : 0 ≤ l2InnerSym3 A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ l2Inner3_self_nonneg _

theorem l2InnerSym3_self_eq_zero_iff (A : SymTensor3Field) : l2InnerSym3 A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have h1 : ∀ i ∈ Finset.univ,
        (∑ j : Fin 3, l2Inner3 (A.entry i j) (A.entry i j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ l2Inner3_self_nonneg _).mp h
    ext i j x
    have h2 : l2Inner3 (A.entry i j) (A.entry i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ l2Inner3_self_nonneg _).mp
        (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have h0 : A.entry i j = 0 := (l2Inner3_self_eq_zero_iff _).mp h2
    simp [h0]
  · rintro rfl; simp

private lemma sum_kron2 (a b : Fin 3) (f : Fin 3 → Fin 3 → ℝ) :
    (∑ r : Fin 3, ∑ s : Fin 3,
      (if a = r then (1 : ℝ) else 0) * (if b = s then 1 else 0) * f r s) = f a b := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro s _ hs; simp [Ne.symm hs]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ b))
  · intro r _ hr
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp [Ne.symm hr]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ a))

theorem l2InnerSym3_symBasis_left (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) (B : SymTensor3Field) :
    l2InnerSym3 (SymTensor3Field.symBasis i j φ) B = l2Inner3 φ (B.entry i j) := by
  simp only [l2InnerSym3_def, SymTensor3Field.symBasis_entry, l2Inner3_smul_left]
  have hterm (r s : Fin 3) :
      (1 / 2 : ℝ) * ((if i = r then (1 : ℝ) else 0) * (if j = s then 1 else 0) +
        (if j = r then 1 else 0) * (if i = s then 1 else 0)) * l2Inner3 φ (B.entry r s) =
        (1 / 2 : ℝ) * ((if i = r then (1 : ℝ) else 0) * (if j = s then 1 else 0) *
            l2Inner3 φ (B.entry r s)) +
          (1 / 2 : ℝ) * ((if j = r then (1 : ℝ) else 0) * (if i = s then 1 else 0) *
            l2Inner3 φ (B.entry r s)) := by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, sum_kron2, B.symm j i]
  ring

theorem l2InnerSym3_symBasis_right (A : SymTensor3Field) (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    l2InnerSym3 A (SymTensor3Field.symBasis i j φ) = l2Inner3 (A.entry i j) φ := by
  rw [l2InnerSym3_comm, l2InnerSym3_symBasis_left, l2Inner3_comm]

theorem l2InnerSym3_symBasis_symBasis (i j a b : Fin 3) (φ ψ : 𝓢(Space3, ℝ)) :
    l2InnerSym3 (SymTensor3Field.symBasis i j φ) (SymTensor3Field.symBasis a b ψ) =
      (1 / 2 : ℝ) * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) +
        (if j = a then 1 else 0) * (if i = b then 1 else 0)) * l2Inner3 φ ψ := by
  rw [l2InnerSym3_symBasis_left, SymTensor3Field.symBasis_entry, l2Inner3_smul_right]
  simp only [eq_comm (a := a) (b := i), eq_comm (a := b) (b := j),
    eq_comm (a := b) (b := i), eq_comm (a := a) (b := j)]
  ring

theorem l2InnerSym3_idSmul_left (φ : 𝓢(Space3, ℝ)) (B : SymTensor3Field) :
    l2InnerSym3 (SymTensor3Field.idSmul φ) B = l2Inner3 φ B.trace := by
  simp only [l2InnerSym3_def, SymTensor3Field.idSmul_entry, SymTensor3Field.trace_apply,
    l2Inner3_sum_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i))

theorem l2InnerSym3_partial3Op_left (k : Fin 3) (A B : SymTensor3Field) :
    l2InnerSym3 (SymTensor3Field.partial3Op k A) B =
      -l2InnerSym3 A (SymTensor3Field.partial3Op k B) := by
  simp only [l2InnerSym3_def, SymTensor3Field.partial3Op_entry, l2Inner3_partial3_left,
    Finset.sum_neg_distrib]

theorem l2InnerSym3_laplacianOp_right (A B : SymTensor3Field) :
    l2InnerSym3 A (SymTensor3Field.laplacianOp B) =
      l2InnerSym3 (SymTensor3Field.laplacianOp A) B := by
  simp only [l2InnerSym3_def, SymTensor3Field.laplacianOp_entry, l2Inner3_laplacian3_right]

/-- Spatial field configuration (or momentum) tuple `(K_{ab}, h_{ab}, h_{0a}, h_{00}, λ^{ab})` on
`Space3`. -/
@[ext]
public structure FieldConfig3 where
  /-- Extrinsic-curvature field `K_{ab}` (or conjugate momentum `Π^{ab}`). -/
  k : SymTensor3Field
  /-- Spatial metric perturbation field `h_{ab}` (or conjugate momentum `π^{ab}`). -/
  h : SymTensor3Field
  /-- Shift perturbation field `h_{0a}` (or conjugate momentum `π^{0a}`). -/
  h0 : Fin 3 → 𝓢(Space3, ℝ)
  /-- Lapse perturbation field `h_{00}` (or conjugate momentum `π^{00}`). -/
  h00 : 𝓢(Space3, ℝ)
  /-- Lagrange multiplier field `λ^{ab}` (or conjugate momentum `Υ_{ab}`). -/
  lam : SymTensor3Field

instance : Zero FieldConfig3 where zero := ⟨0, 0, 0, 0, 0⟩
instance : Add FieldConfig3 where
  add A B := ⟨A.k + B.k, A.h + B.h, A.h0 + B.h0, A.h00 + B.h00, A.lam + B.lam⟩
instance : Neg FieldConfig3 where neg A := ⟨-A.k, -A.h, -A.h0, -A.h00, -A.lam⟩
instance : Sub FieldConfig3 where
  sub A B := ⟨A.k - B.k, A.h - B.h, A.h0 - B.h0, A.h00 - B.h00, A.lam - B.lam⟩
instance : SMul ℝ FieldConfig3 where
  smul c A := ⟨c • A.k, c • A.h, c • A.h0, c • A.h00, c • A.lam⟩

@[simp] theorem FieldConfig3.zero_k : (0 : FieldConfig3).k = 0 := by rfl
@[simp] theorem FieldConfig3.zero_h : (0 : FieldConfig3).h = 0 := by rfl
@[simp] theorem FieldConfig3.zero_h0 : (0 : FieldConfig3).h0 = 0 := by rfl
@[simp] theorem FieldConfig3.zero_h00 : (0 : FieldConfig3).h00 = 0 := by rfl
@[simp] theorem FieldConfig3.zero_lam : (0 : FieldConfig3).lam = 0 := by rfl

@[simp] theorem FieldConfig3.add_k (A B : FieldConfig3) : (A + B).k = A.k + B.k := by rfl
@[simp] theorem FieldConfig3.add_h (A B : FieldConfig3) : (A + B).h = A.h + B.h := by rfl
@[simp] theorem FieldConfig3.add_h0 (A B : FieldConfig3) : (A + B).h0 = A.h0 + B.h0 := by rfl
@[simp] theorem FieldConfig3.add_h00 (A B : FieldConfig3) : (A + B).h00 = A.h00 + B.h00 := by rfl
@[simp] theorem FieldConfig3.add_lam (A B : FieldConfig3) : (A + B).lam = A.lam + B.lam := by rfl

@[simp] theorem FieldConfig3.neg_k (A : FieldConfig3) : (-A).k = -A.k := by rfl
@[simp] theorem FieldConfig3.neg_h (A : FieldConfig3) : (-A).h = -A.h := by rfl
@[simp] theorem FieldConfig3.neg_h0 (A : FieldConfig3) : (-A).h0 = -A.h0 := by rfl
@[simp] theorem FieldConfig3.neg_h00 (A : FieldConfig3) : (-A).h00 = -A.h00 := by rfl
@[simp] theorem FieldConfig3.neg_lam (A : FieldConfig3) : (-A).lam = -A.lam := by rfl

@[simp] theorem FieldConfig3.sub_k (A B : FieldConfig3) : (A - B).k = A.k - B.k := by rfl
@[simp] theorem FieldConfig3.sub_h (A B : FieldConfig3) : (A - B).h = A.h - B.h := by rfl
@[simp] theorem FieldConfig3.sub_h0 (A B : FieldConfig3) : (A - B).h0 = A.h0 - B.h0 := by rfl
@[simp] theorem FieldConfig3.sub_h00 (A B : FieldConfig3) : (A - B).h00 = A.h00 - B.h00 := by rfl
@[simp] theorem FieldConfig3.sub_lam (A B : FieldConfig3) : (A - B).lam = A.lam - B.lam := by rfl

@[simp] theorem FieldConfig3.smul_k (c : ℝ) (A : FieldConfig3) : (c • A).k = c • A.k := by rfl
@[simp] theorem FieldConfig3.smul_h (c : ℝ) (A : FieldConfig3) : (c • A).h = c • A.h := by rfl
@[simp] theorem FieldConfig3.smul_h0 (c : ℝ) (A : FieldConfig3) : (c • A).h0 = c • A.h0 := by rfl
@[simp] theorem FieldConfig3.smul_h00 (c : ℝ) (A : FieldConfig3) :
    (c • A).h00 = c • A.h00 := by rfl
@[simp] theorem FieldConfig3.smul_lam (c : ℝ) (A : FieldConfig3) :
    (c • A).lam = c • A.lam := by rfl

instance : AddCommGroup FieldConfig3 where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ FieldConfig3 where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_smul]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add]
  add_smul c d a := by ext <;> simp [add_smul]
  zero_smul a := by ext <;> simp

/-- Pointwise evaluation `A(x) : VelConfig` of a spatial field configuration. -/
def FieldConfig3.eval (A : FieldConfig3) (x : Space3) : VelConfig :=
  ⟨A.k.eval x, A.h.eval x, WithLp.toLp 2 (fun i ↦ A.h0 i x), A.h00 x, A.lam.eval x⟩

lemma FieldConfig3.eval_def (A : FieldConfig3) (x : Space3) :
    A.eval x = ⟨A.k.eval x, A.h.eval x, WithLp.toLp 2 (fun i ↦ A.h0 i x),
      A.h00 x, A.lam.eval x⟩ := by rfl

@[simp] theorem FieldConfig3.eval_k (A : FieldConfig3) (x : Space3) :
    (A.eval x).k = A.k.eval x := by rfl
@[simp] theorem FieldConfig3.eval_h (A : FieldConfig3) (x : Space3) :
    (A.eval x).h = A.h.eval x := by rfl
@[simp] theorem FieldConfig3.eval_h0 (A : FieldConfig3) (x : Space3) (i : Fin 3) :
    (A.eval x).h0 i = A.h0 i x := by rfl
@[simp] theorem FieldConfig3.eval_h00 (A : FieldConfig3) (x : Space3) :
    (A.eval x).h00 = A.h00 x := by rfl
@[simp] theorem FieldConfig3.eval_lam (A : FieldConfig3) (x : Space3) :
    (A.eval x).lam = A.lam.eval x := by rfl

/-- Canonical spatial phase space `PhaseSpace = FieldConfig3 × FieldConfig3` of `(𝒬, 𝒫)`. -/
public abbrev PhaseSpace := FieldConfig3 × FieldConfig3

/-- `L²` inner product on `FieldConfig3`. -/
def l2InnerFieldConfig3 (A B : FieldConfig3) : ℝ :=
  l2InnerSym3 A.k B.k + l2InnerSym3 A.h B.h + (∑ i : Fin 3, l2Inner3 (A.h0 i) (B.h0 i)) +
    l2Inner3 A.h00 B.h00 + l2InnerSym3 A.lam B.lam

lemma l2InnerFieldConfig3_def (A B : FieldConfig3) :
    l2InnerFieldConfig3 A B = l2InnerSym3 A.k B.k + l2InnerSym3 A.h B.h +
      (∑ i : Fin 3, l2Inner3 (A.h0 i) (B.h0 i)) + l2Inner3 A.h00 B.h00 +
      l2InnerSym3 A.lam B.lam := by rfl

theorem l2InnerFieldConfig3_comm (A B : FieldConfig3) :
    l2InnerFieldConfig3 A B = l2InnerFieldConfig3 B A := by
  simp only [l2InnerFieldConfig3_def, l2InnerSym3_comm, l2Inner3_comm]

@[simp] theorem l2InnerFieldConfig3_zero_left (B : FieldConfig3) :
    l2InnerFieldConfig3 0 B = 0 := by simp [l2InnerFieldConfig3_def]
@[simp] theorem l2InnerFieldConfig3_zero_right (A : FieldConfig3) :
    l2InnerFieldConfig3 A 0 = 0 := by simp [l2InnerFieldConfig3_def]

theorem l2InnerFieldConfig3_add_left (A₁ A₂ B : FieldConfig3) :
    l2InnerFieldConfig3 (A₁ + A₂) B = l2InnerFieldConfig3 A₁ B + l2InnerFieldConfig3 A₂ B := by
  simp only [l2InnerFieldConfig3_def, FieldConfig3.add_k, FieldConfig3.add_h, FieldConfig3.add_h0,
    FieldConfig3.add_h00, FieldConfig3.add_lam, Pi.add_apply, l2InnerSym3_add_left,
    l2Inner3_add_left, Finset.sum_add_distrib]
  ring

theorem l2InnerFieldConfig3_add_right (A B₁ B₂ : FieldConfig3) :
    l2InnerFieldConfig3 A (B₁ + B₂) = l2InnerFieldConfig3 A B₁ + l2InnerFieldConfig3 A B₂ := by
  rw [l2InnerFieldConfig3_comm, l2InnerFieldConfig3_add_left, l2InnerFieldConfig3_comm B₁,
    l2InnerFieldConfig3_comm B₂]

theorem l2InnerFieldConfig3_smul_left (c : ℝ) (A B : FieldConfig3) :
    l2InnerFieldConfig3 (c • A) B = c * l2InnerFieldConfig3 A B := by
  simp only [l2InnerFieldConfig3_def, FieldConfig3.smul_k, FieldConfig3.smul_h,
    FieldConfig3.smul_h0, FieldConfig3.smul_h00, FieldConfig3.smul_lam, Pi.smul_apply,
    l2InnerSym3_smul_left, l2Inner3_smul_left]
  rw [← Finset.mul_sum]
  ring

theorem l2InnerFieldConfig3_smul_right (c : ℝ) (A B : FieldConfig3) :
    l2InnerFieldConfig3 A (c • B) = c * l2InnerFieldConfig3 A B := by
  rw [l2InnerFieldConfig3_comm, l2InnerFieldConfig3_smul_left, l2InnerFieldConfig3_comm]

theorem l2InnerFieldConfig3_neg_left (A B : FieldConfig3) :
    l2InnerFieldConfig3 (-A) B = -l2InnerFieldConfig3 A B := by
  rw [← neg_one_smul ℝ A, l2InnerFieldConfig3_smul_left]; ring

theorem l2InnerFieldConfig3_neg_right (A B : FieldConfig3) :
    l2InnerFieldConfig3 A (-B) = -l2InnerFieldConfig3 A B := by
  rw [← neg_one_smul ℝ B, l2InnerFieldConfig3_smul_right]; ring

theorem l2InnerFieldConfig3_sub_left (A₁ A₂ B : FieldConfig3) :
    l2InnerFieldConfig3 (A₁ - A₂) B = l2InnerFieldConfig3 A₁ B - l2InnerFieldConfig3 A₂ B := by
  simp only [sub_eq_add_neg, l2InnerFieldConfig3_add_left, l2InnerFieldConfig3_neg_left]

theorem l2InnerFieldConfig3_sub_right (A B₁ B₂ : FieldConfig3) :
    l2InnerFieldConfig3 A (B₁ - B₂) = l2InnerFieldConfig3 A B₁ - l2InnerFieldConfig3 A B₂ := by
  simp only [sub_eq_add_neg, l2InnerFieldConfig3_add_right, l2InnerFieldConfig3_neg_right]

theorem l2InnerFieldConfig3_self_nonneg (A : FieldConfig3) : 0 ≤ l2InnerFieldConfig3 A A := by
  have h1 := l2InnerSym3_self_nonneg A.k
  have h2 := l2InnerSym3_self_nonneg A.h
  have h3 : 0 ≤ ∑ i : Fin 3, l2Inner3 (A.h0 i) (A.h0 i) :=
    Finset.sum_nonneg fun _ _ ↦ l2Inner3_self_nonneg _
  have h4 := l2Inner3_self_nonneg A.h00
  have h5 := l2InnerSym3_self_nonneg A.lam
  linarith [l2InnerFieldConfig3_def A A]

theorem l2InnerFieldConfig3_self_eq_zero_iff (A : FieldConfig3) :
    l2InnerFieldConfig3 A A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hk := l2InnerSym3_self_nonneg A.k
    have hh := l2InnerSym3_self_nonneg A.h
    have hh0 : 0 ≤ ∑ i : Fin 3, l2Inner3 (A.h0 i) (A.h0 i) :=
      Finset.sum_nonneg fun _ _ ↦ l2Inner3_self_nonneg _
    have hh00 := l2Inner3_self_nonneg A.h00
    have hlam := l2InnerSym3_self_nonneg A.lam
    rw [l2InnerFieldConfig3_def] at h
    have hk0 : A.k = 0 := (l2InnerSym3_self_eq_zero_iff A.k).mp (by linarith)
    have hh0_eq : A.h = 0 := (l2InnerSym3_self_eq_zero_iff A.h).mp (by linarith)
    have hh0s : (∑ i : Fin 3, l2Inner3 (A.h0 i) (A.h0 i)) = 0 := by linarith
    have hh00_eq : A.h00 = 0 := (l2Inner3_self_eq_zero_iff A.h00).mp (by linarith)
    have hlam0 : A.lam = 0 := (l2InnerSym3_self_eq_zero_iff A.lam).mp (by linarith)
    ext i j x
    · simp [hk0]
    · simp [hh0_eq]
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ l2Inner3_self_nonneg _).mp hh0s
        i (Finset.mem_univ i)
      simp [(l2Inner3_self_eq_zero_iff _).mp hi]
    · simp [hh00_eq]
    · simp [hlam0]
  · rintro rfl; simp

end

end Papers.arxiv_2302_07997

end
