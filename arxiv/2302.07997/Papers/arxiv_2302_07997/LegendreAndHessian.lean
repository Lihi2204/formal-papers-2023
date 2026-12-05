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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange
public import Papers.arxiv_2302_07997.Perturbation4D

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Pointwise First-Order Weyl Lagrangian, Legendre Map, Hessian Rank, and Hamiltonian (`eq05`–`eq18`)

This module constructs the finite-dimensional spatial tensor space `SymTensor3` (6-dimensional) and
pointwise configuration/velocity space `VelConfig` (22-dimensional), defines the pointwise
first-order linearized Weyl Lagrangian (`eq05`), computes the canonical momenta (`eq06`–`eq11`) via
`TauCeti.linearLegendreMap`, proves that the Hessian matrix has rank `5` and nullity `17` with
null vector `v^μ = (η_{ij}, 0, 0, 0, 0)` yielding `Ω_{(0)} = tr Π = 0` (`eq19`), and establishes
the exact pointwise relation between `TauCeti.legendreHamiltonian` and the canonical Hamiltonian
density (`eq17`–`eq18`) up to the spatial divergence `(1/8)(‖hessH00‖² - (∇² h_{00})²)`.

## Main declarations

- `Papers.arxiv_2302_07997.SymTensor3`, `symTensor3Basis`, `finrank_symTensor3`: 6-dimensional
  Frobenius inner product space of symmetric `3 × 3` real tensors.
- `Papers.arxiv_2302_07997.VelConfig`, `velConfigBasis`, `finrank_velConfig`: 22-dimensional
  configuration/velocity space `𝒬^{(μ)} = {K_{ab}, h_{ab}, h_{0a}, h_{00}, λ^{ab}}`.
- `Papers.arxiv_2302_07997.pointwiseFirstOrderLag`, `pointwiseMomentum`: first-order Lagrangian
  (`eq05`) and Legendre momenta (`eq06`–`eq11`, `eq19`).
- `Papers.arxiv_2302_07997.hessianLinearOp`, `hessianMatrix`, `rank_hessianMatrix`,
  `finrank_ker_hessianLinearOp`, `hessianNullVec0`: Hessian rank `5`, nullity `17`, null vector.
- `Papers.arxiv_2302_07997.canonicalHamDensity`, `legendreHamiltonian_pointwiseFirstOrderLag`,
  `integral_hessian_norm_sq_sub_trace_sq`: canonical Hamiltonian (`eq17`–`eq18`) and spatial
  divergence identity.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Section 2:
- `\label{eq05}`: `pointwiseFirstOrderLag`.
- `\label{eq06}`–`\label{eq11}`: `pointwiseMomentum`, `pointwiseMomentum_k`, `pointwiseMomentum_h`,
  `pointwiseMomentum_h0`, `pointwiseMomentum_h00`, `pointwiseMomentum_lam`.
- Hessian rank/nullity and `v^μ = (η_{ij}, 0, 0, 0, 0)` (line 100), `\label{eq19}` (`Ω_{(0)}`):
  `hessianLinearOp`, `hessianMatrix`, `rank_hessianMatrix`, `finrank_ker_hessianLinearOp`,
  `hessianNullVec0`, `pointwiseMomentum_k_trace`.
- `\label{eq17}`–`\label{eq18}`: `canonicalHamDensity`,
  `legendreHamiltonian_pointwiseFirstOrderLag`, `integral_hessian_norm_sq_sub_trace_sq`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open InnerProductSpace MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Symmetric `3 × 3` Tensor Space (`SymTensor3`, Dimension 6) -/

/-- Symmetric `3 × 3` real spatial tensor `A_{ij} = A_{ji}`. -/
@[ext]
public structure SymTensor3 where
  /-- Matrix entry `A_{ij}` for spatial indices `i, j : Fin 3`. -/
  entry : Fin 3 → Fin 3 → ℝ
  /-- Symmetry `A_{ij} = A_{ji}`. -/
  symm : ∀ i j : Fin 3, entry i j = entry j i

instance : Zero SymTensor3 where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩

instance : Add SymTensor3 where
  add A B := ⟨fun i j ↦ A.entry i j + B.entry i j, fun i j ↦ by rw [A.symm, B.symm]⟩

instance : Neg SymTensor3 where
  neg A := ⟨fun i j ↦ -A.entry i j, fun i j ↦ by rw [A.symm]⟩

instance : Sub SymTensor3 where
  sub A B := ⟨fun i j ↦ A.entry i j - B.entry i j, fun i j ↦ by rw [A.symm, B.symm]⟩

instance : SMul ℝ SymTensor3 where
  smul c A := ⟨fun i j ↦ c * A.entry i j, fun i j ↦ by rw [A.symm]⟩

@[simp]
theorem SymTensor3.zero_entry (i j : Fin 3) : (0 : SymTensor3).entry i j = 0 := rfl

@[simp]
theorem SymTensor3.add_entry (A B : SymTensor3) (i j : Fin 3) :
    (A + B).entry i j = A.entry i j + B.entry i j := rfl

@[simp]
theorem SymTensor3.neg_entry (A : SymTensor3) (i j : Fin 3) :
    (-A).entry i j = -A.entry i j := rfl

@[simp]
theorem SymTensor3.sub_entry (A B : SymTensor3) (i j : Fin 3) :
    (A - B).entry i j = A.entry i j - B.entry i j := rfl

@[simp]
theorem SymTensor3.smul_entry (c : ℝ) (A : SymTensor3) (i j : Fin 3) :
    (c • A).entry i j = c * A.entry i j := rfl

instance : AddCommGroup SymTensor3 where
  add_assoc A B C := by ext i j; simp [add_assoc]
  zero_add A := by ext i j; simp
  add_zero A := by ext i j; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel A := by ext i j; simp
  add_comm A B := by ext i j; simp [add_comm]
  sub_eq_add_neg A B := by ext i j; simp [sub_eq_add_neg]

instance : Module ℝ SymTensor3 where
  one_smul A := by ext i j; simp
  mul_smul c d A := by ext i j; simp [mul_assoc]
  smul_zero c := by ext i j; simp
  smul_add c A B := by ext i j; simp [mul_add]
  add_smul c d A := by ext i j; simp [add_mul]
  zero_smul A := by ext i j; simp

@[simp]
theorem SymTensor3.sum_entry {ι : Type*} (s : Finset ι) (f : ι → SymTensor3) (i j : Fin 3) :
    (∑ k ∈ s, f k).entry i j = ∑ k ∈ s, (f k).entry i j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- `InnerProductSpace.Core` on `SymTensor3` given by the Frobenius inner product. -/
@[instance_reducible]
def symTensor3Core : InnerProductSpace.Core ℝ SymTensor3 where
  inner A B := ∑ i : Fin 3, ∑ j : Fin 3, A.entry i j * B.entry i j
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  re_inner_nonneg A := by
    simp only [RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  definite A hA := by
    ext i j
    have h1 : ∀ a ∈ Finset.univ, ∑ b : Fin 3, A.entry a b * A.entry a b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _).mp hA
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg _).mp
      (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp h2
  add_left A B C := by
    simp only [SymTensor3.add_entry, add_mul, Finset.sum_add_distrib]
  smul_left A B r := by
    simp only [starRingEnd_apply, star_trivial, SymTensor3.smul_entry, mul_assoc, Finset.mul_sum]

instance : NormedAddCommGroup SymTensor3 :=
  symTensor3Core.toNormedAddCommGroup

instance : InnerProductSpace ℝ SymTensor3 :=
  InnerProductSpace.ofCore symTensor3Core.toCore

theorem SymTensor3.inner_def (A B : SymTensor3) :
    ⟪A, B⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3, A.entry i j * B.entry i j := by rfl

theorem SymTensor3.norm_sq_eq (A : SymTensor3) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, A.entry i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SymTensor3.inner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Spatial trace linear functional `tr A = ∑ i, A_{ii}` on `SymTensor3`. -/
def SymTensor3.trace : SymTensor3 →ₗ[ℝ] ℝ where
  toFun A := ∑ i : Fin 3, A.entry i i
  map_add' A B := by simp [Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.mul_sum]

lemma SymTensor3.trace_def (A : SymTensor3) :
    A.trace = ∑ i : Fin 3, A.entry i i := by rfl

theorem SymTensor3.trace_apply (A : SymTensor3) :
    A.trace = ∑ i : Fin 3, A.entry i i := by rfl

/-- Spatial identity tensor `δ_{ij}` (`η_{ij}`) in `SymTensor3`. -/
def SymTensor3.id : SymTensor3 where
  entry i j := if i = j then 1 else 0
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]

lemma SymTensor3.id_def :
    SymTensor3.id = ⟨fun i j ↦ if i = j then 1 else 0,
      fun i j ↦ by by_cases h : i = j <;> simp [h, eq_comm]⟩ := by rfl

@[simp]
theorem SymTensor3.id_entry (i j : Fin 3) :
    SymTensor3.id.entry i j = if i = j then 1 else 0 := by rfl

@[simp]
theorem SymTensor3.trace_id : SymTensor3.id.trace = 3 := by
  simp [SymTensor3.trace_def]

@[simp]
theorem SymTensor3.inner_id_left (A : SymTensor3) :
    ⟪SymTensor3.id, A⟫_ℝ = A.trace := by
  simp [SymTensor3.inner_def, SymTensor3.trace_def]

@[simp]
theorem SymTensor3.inner_id_right (A : SymTensor3) :
    ⟪A, SymTensor3.id⟫_ℝ = A.trace := by
  rw [real_inner_comm, SymTensor3.inner_id_left]

/-- Traceless part `A - (1/3) (tr A) I₃` on `SymTensor3`. -/
def SymTensor3.tracelessPart (A : SymTensor3) : SymTensor3 :=
  A - (1 / 3 : ℝ) • A.trace • SymTensor3.id

lemma SymTensor3.tracelessPart_def (A : SymTensor3) :
    A.tracelessPart = A - (1 / 3 : ℝ) • A.trace • SymTensor3.id := by rfl

@[simp]
theorem SymTensor3.tracelessPart_entry (A : SymTensor3) (i j : Fin 3) :
    A.tracelessPart.entry i j =
      A.entry i j - (1 / 3 : ℝ) * A.trace * (if i = j then 1 else 0) := by
  simp only [SymTensor3.tracelessPart_def, SymTensor3.sub_entry, SymTensor3.smul_entry,
    SymTensor3.id_entry]
  ring

@[simp]
theorem SymTensor3.trace_tracelessPart (A : SymTensor3) : A.tracelessPart.trace = 0 := by
  rw [SymTensor3.tracelessPart_def, map_sub, map_smul, map_smul, SymTensor3.trace_id]
  simp only [smul_eq_mul]
  ring

@[simp]
theorem SymTensor3.tracelessPart_id : SymTensor3.id.tracelessPart = 0 := by
  rw [SymTensor3.tracelessPart_def, SymTensor3.trace_id]
  ext i j
  simp

@[simp]
theorem SymTensor3.tracelessPart_zero : (0 : SymTensor3).tracelessPart = 0 := by
  simp [SymTensor3.tracelessPart_def]

@[simp]
theorem SymTensor3.tracelessPart_add (A B : SymTensor3) :
    (A + B).tracelessPart = A.tracelessPart + B.tracelessPart := by
  simp only [SymTensor3.tracelessPart_def, map_add, add_smul, smul_add]
  abel

@[simp]
theorem SymTensor3.tracelessPart_sub (A B : SymTensor3) :
    (A - B).tracelessPart = A.tracelessPart - B.tracelessPart := by
  simp only [SymTensor3.tracelessPart_def, map_sub, sub_smul, smul_sub]
  abel

@[simp]
theorem SymTensor3.tracelessPart_neg (A : SymTensor3) :
    (-A).tracelessPart = -A.tracelessPart := by
  simp only [SymTensor3.tracelessPart_def, map_neg, neg_smul, smul_neg]
  abel

@[simp]
theorem SymTensor3.tracelessPart_smul (c : ℝ) (A : SymTensor3) :
    (c • A).tracelessPart = c • A.tracelessPart := by
  simp only [SymTensor3.tracelessPart_def, map_smul, smul_sub, smul_eq_mul]
  congr 1
  rw [smul_smul, smul_smul, smul_smul]
  ring_nf

theorem SymTensor3.tracelessPart_eq_self_iff (A : SymTensor3) :
    A.tracelessPart = A ↔ A.trace = 0 := by
  constructor
  · intro h
    rw [← h, SymTensor3.trace_tracelessPart]
  · intro h
    simp [SymTensor3.tracelessPart_def, h]

theorem SymTensor3.tracelessPart_eq_zero_iff (A : SymTensor3) :
    A.tracelessPart = 0 ↔ ∃ c : ℝ, A = c • SymTensor3.id := by
  constructor
  · intro h
    refine ⟨(1 / 3 : ℝ) * A.trace, ?_⟩
    have hsub : A - (1 / 3 : ℝ) • A.trace • SymTensor3.id = 0 := h
    rw [sub_eq_zero] at hsub
    simpa [smul_smul] using hsub
  · rintro ⟨c, rfl⟩
    simp

theorem SymTensor3.inner_tracelessPart_left (A B : SymTensor3) :
    ⟪A.tracelessPart, B⟫_ℝ = ⟪A, B⟫_ℝ - (1 / 3 : ℝ) * A.trace * B.trace := by
  rw [SymTensor3.tracelessPart_def, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    SymTensor3.inner_id_left]
  ring

theorem SymTensor3.inner_tracelessPart_right (A B : SymTensor3) :
    ⟪A, B.tracelessPart⟫_ℝ = ⟪A, B⟫_ℝ - (1 / 3 : ℝ) * A.trace * B.trace := by
  rw [real_inner_comm, SymTensor3.inner_tracelessPart_left, real_inner_comm]
  ring

theorem SymTensor3.inner_tracelessPart_self (A B : SymTensor3) :
    ⟪A.tracelessPart, B.tracelessPart⟫_ℝ = ⟪A, B⟫_ℝ - (1 / 3 : ℝ) * A.trace * B.trace := by
  rw [SymTensor3.inner_tracelessPart_left, SymTensor3.trace_tracelessPart,
    SymTensor3.inner_tracelessPart_right]
  ring

private def symTensor3ToFun (A : SymTensor3) : Fin 6 → ℝ :=
  ![A.entry 0 0, A.entry 1 1, A.entry 2 2, A.entry 0 1, A.entry 0 2, A.entry 1 2]

private def symTensor3InvEntry (v : Fin 6 → ℝ) : Fin 3 → Fin 3 → ℝ
  | 0, 0 => v 0
  | 1, 1 => v 1
  | 2, 2 => v 2
  | 0, 1 => v 3
  | 1, 0 => v 3
  | 0, 2 => v 4
  | 2, 0 => v 4
  | 1, 2 => v 5
  | 2, 1 => v 5

private lemma symTensor3InvEntry_symm (v : Fin 6 → ℝ) (i j : Fin 3) :
    symTensor3InvEntry v i j = symTensor3InvEntry v j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Linear equivalence between `SymTensor3` and `Fin 6 → ℝ`. -/
def symTensor3Equiv : SymTensor3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun := symTensor3ToFun
  invFun v := ⟨symTensor3InvEntry v, symTensor3InvEntry_symm v⟩
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact A.symm _ _
  right_inv v := by
    ext k
    fin_cases k <;> rfl
  map_add' A B := by
    ext k
    fin_cases k <;> simp [symTensor3ToFun]
  map_smul' c A := by
    ext k
    fin_cases k <;> simp [symTensor3ToFun]

/-- Standard 6-element basis of `SymTensor3` (diagonal `0..2` and off-diagonal `3..5`). -/
def symTensor3Basis : Module.Basis (Fin 6) ℝ SymTensor3 :=
  Module.Basis.ofEquivFun symTensor3Equiv

lemma symTensor3Basis_def :
    symTensor3Basis = Module.Basis.ofEquivFun symTensor3Equiv := by rfl

@[simp]
theorem symTensor3Basis_repr_apply (A : SymTensor3) (k : Fin 6) :
    symTensor3Basis.repr A k = symTensor3Equiv A k := by
  rw [symTensor3Basis_def, Module.Basis.ofEquivFun_repr_apply]

instance : FiniteDimensional ℝ SymTensor3 :=
  Module.Finite.of_basis symTensor3Basis

instance : CompleteSpace SymTensor3 :=
  FiniteDimensional.completeSpace ℝ SymTensor3

theorem finrank_symTensor3 : Module.finrank ℝ SymTensor3 = 6 := by
  rw [Module.finrank_eq_card_basis symTensor3Basis, Fintype.card_fin]

/-! ### 2. 22-Dimensional Configuration/Velocity Space (`VelConfig`) -/

/-- Pointwise configuration/velocity variables `𝒬^{(μ)} = {K_{ab}, h_{ab}, h_{0a}, h_{00}, λ^{ab}}`
(dimension `6 + 6 + 3 + 1 + 6 = 22`). -/
@[ext]
public structure VelConfig where
  /-- Extrinsic-curvature-like variable `K_{ab}` (or velocity `K̇_{ab}`). -/
  k : SymTensor3
  /-- Spatial metric perturbation `h_{ab}` (or velocity `ḣ_{ab}`). -/
  h : SymTensor3
  /-- Shift perturbation `h_{0a}` (or velocity `ḣ_{0a}`). -/
  h0 : Space3
  /-- Lapse perturbation `h_{00}` (or velocity `ḣ_{00}`). -/
  h00 : ℝ
  /-- Lagrange multiplier `λ^{ab}` (or velocity `λ̇^{ab}`). -/
  lam : SymTensor3

instance : Zero VelConfig where
  zero := ⟨0, 0, 0, 0, 0⟩

instance : Add VelConfig where
  add u v := ⟨u.k + v.k, u.h + v.h, u.h0 + v.h0, u.h00 + v.h00, u.lam + v.lam⟩

instance : Neg VelConfig where
  neg u := ⟨-u.k, -u.h, -u.h0, -u.h00, -u.lam⟩

instance : Sub VelConfig where
  sub u v := ⟨u.k - v.k, u.h - v.h, u.h0 - v.h0, u.h00 - v.h00, u.lam - v.lam⟩

instance : SMul ℝ VelConfig where
  smul c u := ⟨c • u.k, c • u.h, c • u.h0, c * u.h00, c • u.lam⟩

@[simp] theorem VelConfig.zero_k : (0 : VelConfig).k = 0 := rfl
@[simp] theorem VelConfig.zero_h : (0 : VelConfig).h = 0 := rfl
@[simp] theorem VelConfig.zero_h0 : (0 : VelConfig).h0 = 0 := rfl
@[simp] theorem VelConfig.zero_h00 : (0 : VelConfig).h00 = 0 := rfl
@[simp] theorem VelConfig.zero_lam : (0 : VelConfig).lam = 0 := rfl

@[simp] theorem VelConfig.add_k (u v : VelConfig) : (u + v).k = u.k + v.k := rfl
@[simp] theorem VelConfig.add_h (u v : VelConfig) : (u + v).h = u.h + v.h := rfl
@[simp] theorem VelConfig.add_h0 (u v : VelConfig) : (u + v).h0 = u.h0 + v.h0 := rfl
@[simp] theorem VelConfig.add_h00 (u v : VelConfig) : (u + v).h00 = u.h00 + v.h00 := rfl
@[simp] theorem VelConfig.add_lam (u v : VelConfig) : (u + v).lam = u.lam + v.lam := rfl

@[simp] theorem VelConfig.neg_k (u : VelConfig) : (-u).k = -u.k := rfl
@[simp] theorem VelConfig.neg_h (u : VelConfig) : (-u).h = -u.h := rfl
@[simp] theorem VelConfig.neg_h0 (u : VelConfig) : (-u).h0 = -u.h0 := rfl
@[simp] theorem VelConfig.neg_h00 (u : VelConfig) : (-u).h00 = -u.h00 := rfl
@[simp] theorem VelConfig.neg_lam (u : VelConfig) : (-u).lam = -u.lam := rfl

@[simp] theorem VelConfig.sub_k (u v : VelConfig) : (u - v).k = u.k - v.k := rfl
@[simp] theorem VelConfig.sub_h (u v : VelConfig) : (u - v).h = u.h - v.h := rfl
@[simp] theorem VelConfig.sub_h0 (u v : VelConfig) : (u - v).h0 = u.h0 - v.h0 := rfl
@[simp] theorem VelConfig.sub_h00 (u v : VelConfig) : (u - v).h00 = u.h00 - v.h00 := rfl
@[simp] theorem VelConfig.sub_lam (u v : VelConfig) : (u - v).lam = u.lam - v.lam := rfl

@[simp] theorem VelConfig.smul_k (c : ℝ) (u : VelConfig) : (c • u).k = c • u.k := rfl
@[simp] theorem VelConfig.smul_h (c : ℝ) (u : VelConfig) : (c • u).h = c • u.h := rfl
@[simp] theorem VelConfig.smul_h0 (c : ℝ) (u : VelConfig) : (c • u).h0 = c • u.h0 := rfl
@[simp] theorem VelConfig.smul_h00 (c : ℝ) (u : VelConfig) : (c • u).h00 = c * u.h00 := rfl
@[simp] theorem VelConfig.smul_lam (c : ℝ) (u : VelConfig) : (c • u).lam = c • u.lam := rfl

instance : AddCommGroup VelConfig where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module ℝ VelConfig where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [smul_add, mul_add]
  add_smul c d a := by ext <;> simp [add_smul, add_mul]
  zero_smul a := by ext <;> simp

/-- `InnerProductSpace.Core` on `VelConfig`. -/
@[instance_reducible]
def velConfigCore : InnerProductSpace.Core ℝ VelConfig where
  inner u v := ⟪u.k, v.k⟫_ℝ + ⟪u.h, v.h⟫_ℝ + ⟪u.h0, v.h0⟫_ℝ + u.h00 * v.h00 + ⟪u.lam, v.lam⟫_ℝ
  conj_inner_symm u v := by
    simp only [starRingEnd_apply, star_trivial]
    rw [real_inner_comm v.k u.k, real_inner_comm v.h u.h, real_inner_comm v.h0 u.h0,
      mul_comm v.h00 u.h00, real_inner_comm v.lam u.lam]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    have h1 : 0 ≤ ⟪u.k, u.k⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ⟪u.h, u.h⟫_ℝ := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪u.h0, u.h0⟫_ℝ := real_inner_self_nonneg
    have h4 : 0 ≤ u.h00 * u.h00 := mul_self_nonneg _
    have h5 : 0 ≤ ⟪u.lam, u.lam⟫_ℝ := real_inner_self_nonneg
    linarith
  definite u hu := by
    have hk : 0 ≤ ⟪u.k, u.k⟫_ℝ := real_inner_self_nonneg
    have hh : 0 ≤ ⟪u.h, u.h⟫_ℝ := real_inner_self_nonneg
    have hh0 : 0 ≤ ⟪u.h0, u.h0⟫_ℝ := real_inner_self_nonneg
    have hh00 : 0 ≤ u.h00 * u.h00 := mul_self_nonneg _
    have hlam : 0 ≤ ⟪u.lam, u.lam⟫_ℝ := real_inner_self_nonneg
    have hk0 : ⟪u.k, u.k⟫_ℝ = 0 := by linarith
    have hh0' : ⟪u.h, u.h⟫_ℝ = 0 := by linarith
    have hh00' : ⟪u.h0, u.h0⟫_ℝ = 0 := by linarith
    have hh00'' : u.h00 * u.h00 = 0 := by linarith
    have hlam0 : ⟪u.lam, u.lam⟫_ℝ = 0 := by linarith
    ext
    · exact congrArg (fun x : SymTensor3 ↦ x.entry _ _) (inner_self_eq_zero.mp hk0)
    · exact congrArg (fun x : SymTensor3 ↦ x.entry _ _) (inner_self_eq_zero.mp hh0')
    · exact congrArg (fun x : Space3 ↦ x _) (inner_self_eq_zero.mp hh00')
    · exact mul_self_eq_zero.mp hh00''
    · exact congrArg (fun x : SymTensor3 ↦ x.entry _ _) (inner_self_eq_zero.mp hlam0)
  add_left u v w := by
    simp only [VelConfig.add_k, VelConfig.add_h, VelConfig.add_h0, VelConfig.add_h00,
      VelConfig.add_lam, inner_add_left, add_mul]
    ring
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial, VelConfig.smul_k, VelConfig.smul_h,
      VelConfig.smul_h0, VelConfig.smul_h00, VelConfig.smul_lam, real_inner_smul_left]
    ring

instance : NormedAddCommGroup VelConfig :=
  velConfigCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ VelConfig :=
  InnerProductSpace.ofCore velConfigCore.toCore

theorem VelConfig.inner_def (u v : VelConfig) :
    ⟪u, v⟫_ℝ = ⟪u.k, v.k⟫_ℝ + ⟪u.h, v.h⟫_ℝ + ⟪u.h0, v.h0⟫_ℝ + u.h00 * v.h00 + ⟪u.lam, v.lam⟫_ℝ :=
  by rfl

/-- Disjoint sum index type for the 22 components of `VelConfig`. -/
abbrev VelIdxSum := Fin 6 ⊕ (Fin 6 ⊕ (Fin 3 ⊕ (Fin 1 ⊕ Fin 6)))

/-- Index equivalence from `VelIdxSum` to `Fin 22`. -/
def velIdxEquiv : VelIdxSum ≃ Fin 22 :=
  (Equiv.sumCongr (Equiv.refl (Fin 6))
    (Equiv.sumCongr (Equiv.refl (Fin 6))
      (Equiv.sumCongr (Equiv.refl (Fin 3)) finSumFinEquiv))).trans
    ((Equiv.sumCongr (Equiv.refl (Fin 6))
      (Equiv.sumCongr (Equiv.refl (Fin 6)) finSumFinEquiv)).trans
      ((Equiv.sumCongr (Equiv.refl (Fin 6)) finSumFinEquiv).trans finSumFinEquiv))

/-- Linear equivalence from `VelConfig` to functions on `VelIdxSum`. -/
def velConfigSumEquiv : VelConfig ≃ₗ[ℝ] (VelIdxSum → ℝ) where
  toFun u :=
    Sum.elim (symTensor3Equiv u.k)
      (Sum.elim (symTensor3Equiv u.h)
        (Sum.elim (fun i ↦ u.h0 i)
          (Sum.elim (fun _ ↦ u.h00) (symTensor3Equiv u.lam))))
  invFun f :=
    ⟨symTensor3Equiv.symm (fun i ↦ f (.inl i)),
      symTensor3Equiv.symm (fun i ↦ f (.inr (.inl i))),
      WithLp.toLp 2 (fun i ↦ f (.inr (.inr (.inl i)))),
      f (.inr (.inr (.inr (.inl 0)))),
      symTensor3Equiv.symm (fun i ↦ f (.inr (.inr (.inr (.inr i)))))⟩
  left_inv u := by
    ext <;> simp
  right_inv f := by
    funext x
    rcases x with i | (i | (i | (i | i)))
    · change symTensor3Equiv (symTensor3Equiv.symm (fun j ↦ f (.inl j))) i = f (.inl i)
      simp
    · change symTensor3Equiv (symTensor3Equiv.symm (fun j ↦ f (.inr (.inl j)))) i =
        f (.inr (.inl i))
      simp
    · rfl
    · simp [Fin.eq_zero i]
    · change symTensor3Equiv
        (symTensor3Equiv.symm (fun j ↦ f (.inr (.inr (.inr (.inr j)))))) i =
        f (.inr (.inr (.inr (.inr i))))
      simp
  map_add' u v := by
    funext x
    rcases x with i | (i | (i | (i | i))) <;> simp
  map_smul' c u := by
    funext x
    rcases x with i | (i | (i | (i | i))) <;> simp

/-- Explicit 22-element basis of `VelConfig` matching `𝒬^{(μ)} = {K_{ab}, h_{ab}, h_{0a}, h_{00},
λ^{ab}}`. -/
def velConfigBasis : Module.Basis (Fin 22) ℝ VelConfig :=
  (Module.Basis.ofEquivFun velConfigSumEquiv).reindex velIdxEquiv

lemma velConfigBasis_def :
    velConfigBasis = (Module.Basis.ofEquivFun velConfigSumEquiv).reindex velIdxEquiv := by rfl

instance : FiniteDimensional ℝ VelConfig :=
  Module.Finite.of_basis velConfigBasis

instance : CompleteSpace VelConfig :=
  FiniteDimensional.completeSpace ℝ VelConfig

theorem finrank_velConfig : Module.finrank ℝ VelConfig = 22 := by
  rw [Module.finrank_eq_card_basis velConfigBasis, Fintype.card_fin]

/-! ### 3. Pointwise First-Order Lagrangian (`eq05`) and Legendre Momenta (`eq06`–`eq11`) -/

/-- Pointwise first-order linearized Weyl Lagrangian density `ℒ(q, v)` (`eq05`). -/
def pointwiseFirstOrderLag (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) : ℝ :=
  (1 / 2 : ℝ) * (⟪v.k, v.k⟫_ℝ + ⟪Rtilde, Rtilde⟫_ℝ + ⟪v.k, hessH00⟫_ℝ -
      2 * ⟪v.k, Rtilde⟫_ℝ - ⟪hessH00, Rtilde⟫_ℝ) -
    (1 / 6 : ℝ) * (v.k.trace ^ 2 + Rtilde.trace ^ 2 + v.k.trace * hessH00.trace -
      2 * v.k.trace * Rtilde.trace - Rtilde.trace * hessH00.trace) +
    (1 / 12 : ℝ) * hessH00.trace ^ 2 -
    2 * ∑ j : Fin 3, ⟪gradK j, gradK j⟫_ℝ +
    3 * ∑ j : Fin 3, (∑ i : Fin 3, (gradK i).entry i j) * (∑ k : Fin 3, (gradK k).entry k j) -
    2 * ∑ i : Fin 3, (gradK i).trace * (∑ j : Fin 3, (gradK j).entry j i) +
    ∑ i : Fin 3, (gradK i).trace ^ 2 -
    ∑ i : Fin 3, ∑ j : Fin 3,
      q.lam.entry i j * (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j))

lemma pointwiseFirstOrderLag_def (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q v =
      (1 / 2 : ℝ) * (⟪v.k, v.k⟫_ℝ + ⟪Rtilde, Rtilde⟫_ℝ + ⟪v.k, hessH00⟫_ℝ -
          2 * ⟪v.k, Rtilde⟫_ℝ - ⟪hessH00, Rtilde⟫_ℝ) -
        (1 / 6 : ℝ) * (v.k.trace ^ 2 + Rtilde.trace ^ 2 + v.k.trace * hessH00.trace -
          2 * v.k.trace * Rtilde.trace - Rtilde.trace * hessH00.trace) +
        (1 / 12 : ℝ) * hessH00.trace ^ 2 -
        2 * ∑ j : Fin 3, ⟪gradK j, gradK j⟫_ℝ +
        3 * ∑ j : Fin 3,
          (∑ i : Fin 3, (gradK i).entry i j) * (∑ k : Fin 3, (gradK k).entry k j) -
        2 * ∑ i : Fin 3, (gradK i).trace * (∑ j : Fin 3, (gradK j).entry j i) +
        ∑ i : Fin 3, (gradK i).trace ^ 2 -
        ∑ i : Fin 3, ∑ j : Fin 3,
          q.lam.entry i j *
            (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j)) := by rfl

/-- Hessian linear operator `v ↦ (v.k.tracelessPart, 0, 0, 0, 0)` on `VelConfig`. -/
def hessianLinearOp : VelConfig →ₗ[ℝ] VelConfig where
  toFun v := ⟨v.k.tracelessPart, 0, 0, 0, 0⟩
  map_add' u v := by ext <;> simp
  map_smul' c u := by ext <;> simp

lemma hessianLinearOp_def (v : VelConfig) :
    hessianLinearOp v = ⟨v.k.tracelessPart, 0, 0, 0, 0⟩ := by rfl

@[simp]
theorem hessianLinearOp_apply (v : VelConfig) :
    hessianLinearOp v = ⟨v.k.tracelessPart, 0, 0, 0, 0⟩ := by rfl

theorem hessianLinearOp_symm (u v : VelConfig) :
    ⟪hessianLinearOp u, v⟫_ℝ = ⟪u, hessianLinearOp v⟫_ℝ := by
  simp only [VelConfig.inner_def, hessianLinearOp_apply, inner_zero_left, inner_zero_right,
    mul_zero, zero_mul, add_zero]
  rw [SymTensor3.inner_tracelessPart_left, SymTensor3.inner_tracelessPart_right]

/-- Affine momentum shift in the quadratic expansion of `pointwiseFirstOrderLag`. -/
def momentumShift (Rtilde hessH00 : SymTensor3) (q : VelConfig) : VelConfig :=
  ⟨(1 / 2 : ℝ) • hessH00.tracelessPart - Rtilde.tracelessPart, (1 / 2 : ℝ) • q.lam, 0, 0, 0⟩

private def lagConstTerm (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q : VelConfig) : ℝ :=
  (1 / 2 : ℝ) * (⟪Rtilde, Rtilde⟫_ℝ - ⟪hessH00, Rtilde⟫_ℝ) -
    (1 / 6 : ℝ) * (Rtilde.trace ^ 2 - Rtilde.trace * hessH00.trace) +
    (1 / 12 : ℝ) * hessH00.trace ^ 2 -
    2 * ∑ j : Fin 3, ⟪gradK j, gradK j⟫_ℝ +
    3 * ∑ j : Fin 3, (∑ i : Fin 3, (gradK i).entry i j) * (∑ k : Fin 3, (gradK k).entry k j) -
    2 * ∑ i : Fin 3, (gradK i).trace * (∑ j : Fin 3, (gradK j).entry j i) +
    ∑ i : Fin 3, (gradK i).trace ^ 2 -
    ⟪q.lam, q.k⟫_ℝ -
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, q.lam.entry i j * (gradH0 j i + gradH0 i j)

private lemma pointwiseFirstOrderLag_eq_quad (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q v =
      (1 / 2 : ℝ) * ⟪hessianLinearOp v, v⟫_ℝ + ⟪momentumShift Rtilde hessH00 q, v⟫_ℝ +
        lagConstTerm Rtilde hessH00 gradH0 gradK q := by
  have hquad : ⟪hessianLinearOp v, v⟫_ℝ = ⟪v.k, v.k⟫_ℝ - (1 / 3 : ℝ) * v.k.trace ^ 2 := by
    simp only [VelConfig.inner_def, hessianLinearOp_apply, inner_zero_left, zero_mul, add_zero]
    rw [SymTensor3.inner_tracelessPart_left]
    ring
  have hlin : ⟪momentumShift Rtilde hessH00 q, v⟫_ℝ =
      (1 / 2 : ℝ) * ⟪hessH00, v.k⟫_ℝ - (1 / 6 : ℝ) * hessH00.trace * v.k.trace -
        ⟪Rtilde, v.k⟫_ℝ + (1 / 3 : ℝ) * Rtilde.trace * v.k.trace +
        (1 / 2 : ℝ) * ⟪q.lam, v.h⟫_ℝ := by
    simp only [VelConfig.inner_def, momentumShift, inner_sub_left, real_inner_smul_left,
      inner_zero_left, zero_mul, add_zero, SymTensor3.inner_tracelessPart_left]
    ring
  have hlam : ∑ i : Fin 3, ∑ j : Fin 3,
      q.lam.entry i j * (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j)) =
      ⟪q.lam, q.k⟫_ℝ - (1 / 2 : ℝ) * ⟪q.lam, v.h⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, q.lam.entry i j * (gradH0 j i + gradH0 i j) := by
    simp only [SymTensor3.inner_def, Finset.mul_sum]
    have hpt (i j : Fin 3) :
        q.lam.entry i j *
          (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j)) =
          q.lam.entry i j * q.k.entry i j - (1 / 2 : ℝ) * (q.lam.entry i j * v.h.entry i j) +
            (1 / 2 : ℝ) * (q.lam.entry i j * (gradH0 j i + gradH0 i j)) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [pointwiseFirstOrderLag_def, lagConstTerm, hquad, hlin, hlam]
  rw [real_inner_comm v.k hessH00, real_inner_comm v.k Rtilde]
  ring

/-- Canonical momentum vector `𝒫^{(μ)} = (∂ℒ/∂𝒬̇^{(μ)})^♯` defined via `TauCeti.linearLegendreMap`
(`eq06`). -/
def pointwiseMomentum (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) : VelConfig :=
  (InnerProductSpace.toDual ℝ VelConfig).symm
    (TauCeti.linearLegendreMap
      (fun qv : VelConfig × VelConfig ↦
        pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK qv.1 qv.2)
      (q, v)).2

lemma pointwiseMomentum_def (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    pointwiseMomentum Rtilde hessH00 gradH0 gradK q v =
      (InnerProductSpace.toDual ℝ VelConfig).symm
        (TauCeti.linearLegendreMap
          (fun qv : VelConfig × VelConfig ↦
            pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK qv.1 qv.2) (q, v)).2 := by rfl

theorem hasFDerivAt_pointwiseFirstOrderLag (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    HasFDerivAt (fun w ↦ pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q w)
      (InnerProductSpace.toDual ℝ VelConfig
        (hessianLinearOp v + momentumShift Rtilde hessH00 q)) v := by
  have hfun : (fun w ↦ pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q w) =
      fun w ↦ (1 / 2 : ℝ) * ⟪hessianLinearOp w, w⟫_ℝ +
        ⟪momentumShift Rtilde hessH00 q, w⟫_ℝ +
        lagConstTerm Rtilde hessH00 gradH0 gradK q := by
    funext w
    exact pointwiseFirstOrderLag_eq_quad Rtilde hessH00 gradH0 gradK q w
  rw [hfun]
  let T : VelConfig →L[ℝ] VelConfig := hessianLinearOp.toContinuousLinearMap
  have hT : HasFDerivAt (fun w ↦ T w) T v := T.hasFDerivAt
  have hquad : HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * ⟪T w, w⟫_ℝ)
      (InnerProductSpace.toDual ℝ VelConfig (hessianLinearOp v)) v := by
    refine ((hT.inner ℝ (hasFDerivAt_id v)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext δ
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      toDual_apply_apply, smul_eq_mul, id_eq, T, LinearMap.coe_toContinuousLinearMap']
    have hsymm : ⟪hessianLinearOp δ, v⟫_ℝ = ⟪hessianLinearOp v, δ⟫_ℝ := by
      rw [hessianLinearOp_symm, real_inner_comm]
    rw [hsymm]
    ring
  have hlin : HasFDerivAt (fun w ↦ ⟪momentumShift Rtilde hessH00 q, w⟫_ℝ)
      (InnerProductSpace.toDual ℝ VelConfig (momentumShift Rtilde hessH00 q)) v :=
    (InnerProductSpace.toDual ℝ VelConfig (momentumShift Rtilde hessH00 q)).hasFDerivAt
  refine ((hquad.add hlin).add_const _).congr_fderiv ?_
  ext δ
  simp

theorem pointwiseMomentum_eq (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    pointwiseMomentum Rtilde hessH00 gradH0 gradK q v =
      hessianLinearOp v + momentumShift Rtilde hessH00 q := by
  rw [pointwiseMomentum_def, TauCeti.linearLegendreMap_snd,
    (hasFDerivAt_pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q v).fderiv]
  exact (InnerProductSpace.toDual ℝ VelConfig).symm_apply_apply _

/-- Momentum `Π^{ab}` conjugate to `K_{ab}` (`eq07`). -/
theorem pointwiseMomentum_k (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).k =
      v.k - (1 / 3 : ℝ) • v.k.trace • SymTensor3.id + (1 / 2 : ℝ) • hessH00 - Rtilde -
        (1 / 6 : ℝ) • hessH00.trace • SymTensor3.id +
        (1 / 3 : ℝ) • Rtilde.trace • SymTensor3.id := by
  rw [pointwiseMomentum_eq]
  simp only [VelConfig.add_k, hessianLinearOp_apply, momentumShift,
    SymTensor3.tracelessPart_def]
  ext i j
  simp only [SymTensor3.add_entry, SymTensor3.sub_entry, SymTensor3.smul_entry,
    SymTensor3.id_entry]
  ring

theorem pointwiseMomentum_k_traceless (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).k =
      v.k.tracelessPart + (1 / 2 : ℝ) • hessH00.tracelessPart - Rtilde.tracelessPart := by
  rw [pointwiseMomentum_eq]
  simp [momentumShift, sub_eq_add_neg, add_assoc]

/-- Momentum `π^{ab} = (1/2) λ^{ab}` conjugate to `h_{ab}` (`eq08`). -/
@[simp]
theorem pointwiseMomentum_h (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).h = (1 / 2 : ℝ) • q.lam := by
  rw [pointwiseMomentum_eq]
  simp [momentumShift]

/-- Momentum `π^{0a} = 0` conjugate to `h_{0a}` (`eq09`). -/
@[simp]
theorem pointwiseMomentum_h0 (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).h0 = 0 := by
  rw [pointwiseMomentum_eq]
  simp [momentumShift]

/-- Momentum `π^{00} = 0` conjugate to `h_{00}` (`eq10`). -/
@[simp]
theorem pointwiseMomentum_h00 (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).h00 = 0 := by
  rw [pointwiseMomentum_eq]
  simp [momentumShift]

/-- Momentum `Υ_{ab} = 0` conjugate to `λ^{ab}` (`eq11`). -/
@[simp]
theorem pointwiseMomentum_lam (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).lam = 0 := by
  rw [pointwiseMomentum_eq]
  simp [momentumShift]

/-- Primary tracelessness constraint `Ω_{(0)} = tr Π = 0` (`eq19`). -/
@[simp]
theorem pointwiseMomentum_k_trace (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v).k.trace = 0 := by
  rw [pointwiseMomentum_k_traceless, map_sub, map_add, map_smul]
  simp

/-! ### 4. Hessian Matrix, Rank `5`, Nullity `17`, and Null Vector `v^μ = (η_{ij}, 0, 0, 0, 0)` -/

theorem hasFDerivAt_pointwiseMomentum (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    HasFDerivAt (fun w ↦ pointwiseMomentum Rtilde hessH00 gradH0 gradK q w)
      hessianLinearOp.toContinuousLinearMap v := by
  have hfun : (fun w ↦ pointwiseMomentum Rtilde hessH00 gradH0 gradK q w) =
      fun w ↦ hessianLinearOp.toContinuousLinearMap w + momentumShift Rtilde hessH00 q := by
    funext w
    exact pointwiseMomentum_eq Rtilde hessH00 gradH0 gradK q w
  rw [hfun]
  exact hessianLinearOp.toContinuousLinearMap.hasFDerivAt.add_const _

/-- Matrix representation of the `22 × 22` velocity Hessian in `velConfigBasis`. -/
def hessianMatrix : Matrix (Fin 22) (Fin 22) ℝ :=
  LinearMap.toMatrix velConfigBasis velConfigBasis hessianLinearOp

lemma hessianMatrix_def :
    hessianMatrix = LinearMap.toMatrix velConfigBasis velConfigBasis hessianLinearOp := by rfl

theorem mem_ker_hessianLinearOp_iff (v : VelConfig) :
    v ∈ LinearMap.ker hessianLinearOp ↔ ∃ c : ℝ, v.k = c • SymTensor3.id := by
  rw [LinearMap.mem_ker, hessianLinearOp_apply, VelConfig.ext_iff]
  simp [SymTensor3.tracelessPart_eq_zero_iff]

theorem mem_range_hessianLinearOp_iff (w : VelConfig) :
    w ∈ LinearMap.range hessianLinearOp ↔
      w.k.trace = 0 ∧ w.h = 0 ∧ w.h0 = 0 ∧ w.h00 = 0 ∧ w.lam = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    simp
  · rintro ⟨htr, hh, hh0, hh00, hlam⟩
    refine ⟨w, VelConfig.ext ?_ hh.symm hh0.symm hh00.symm hlam.symm⟩
    exact (SymTensor3.tracelessPart_eq_self_iff w.k).mpr htr

private def symTraceKerEquivRange :
    LinearMap.ker SymTensor3.trace ≃ₗ[ℝ] LinearMap.range hessianLinearOp where
  toFun A := ⟨⟨A.1, 0, 0, 0, 0⟩, (mem_range_hessianLinearOp_iff _).mpr ⟨A.2, rfl, rfl, rfl, rfl⟩⟩
  invFun w := ⟨w.1.k, ((mem_range_hessianLinearOp_iff w.1).mp w.2).1⟩
  left_inv A := by ext i j; rfl
  right_inv w := by
    have hw := (mem_range_hessianLinearOp_iff w.1).mp w.2
    ext <;> simp [hw]
  map_add' A B := by ext <;> simp
  map_smul' c A := by ext <;> simp

private theorem finrank_ker_symTrace :
    Module.finrank ℝ (LinearMap.ker SymTensor3.trace) = 5 := by
  have hsurj : LinearMap.range SymTensor3.trace = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / 3 : ℝ) • SymTensor3.id, ?_⟩
    simp only [map_smul, SymTensor3.trace_id, smul_eq_mul]
    ring
  have hr : Module.finrank ℝ (LinearMap.range SymTensor3.trace) = 1 := by
    rw [hsurj, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker SymTensor3.trace
  rw [hr, finrank_symTensor3] at hrn
  omega

theorem finrank_range_hessianLinearOp :
    Module.finrank ℝ (LinearMap.range hessianLinearOp) = 5 := by
  rw [← symTraceKerEquivRange.finrank_eq]
  exact finrank_ker_symTrace

theorem finrank_ker_hessianLinearOp :
    Module.finrank ℝ (LinearMap.ker hessianLinearOp) = 17 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker hessianLinearOp
  rw [finrank_range_hessianLinearOp, finrank_velConfig] at hrn
  omega

theorem rank_hessianMatrix : hessianMatrix.rank = 5 := by
  rw [hessianMatrix_def, LinearMap.rank_toMatrix, finrank_range_hessianLinearOp]

/-- Null vector `v^μ = (η_{ij}, 0, 0, 0, 0)` of the Hessian matrix (line 100). -/
def hessianNullVec0 : VelConfig :=
  ⟨SymTensor3.id, 0, 0, 0, 0⟩

lemma hessianNullVec0_def : hessianNullVec0 = ⟨SymTensor3.id, 0, 0, 0, 0⟩ := by rfl

@[simp] theorem hessianNullVec0_k : hessianNullVec0.k = SymTensor3.id := by rfl
@[simp] theorem hessianNullVec0_h : hessianNullVec0.h = 0 := by rfl
@[simp] theorem hessianNullVec0_h0 : hessianNullVec0.h0 = 0 := by rfl
@[simp] theorem hessianNullVec0_h00 : hessianNullVec0.h00 = 0 := by rfl
@[simp] theorem hessianNullVec0_lam : hessianNullVec0.lam = 0 := by rfl

theorem hessianLinearOp_hessianNullVec0 : hessianLinearOp hessianNullVec0 = 0 := by
  ext <;> simp

theorem hessianNullVec0_mem_ker : hessianNullVec0 ∈ LinearMap.ker hessianLinearOp :=
  hessianLinearOp_hessianNullVec0

theorem inner_pointwiseMomentum_hessianNullVec0 (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    ⟪pointwiseMomentum Rtilde hessH00 gradH0 gradK q v, hessianNullVec0⟫_ℝ = 0 := by
  simp [VelConfig.inner_def]

/-! ### 5. Canonical Hamiltonian Density (`eq17`–`eq18`) via `TauCeti.legendreHamiltonian` -/

/-- Canonical Hamiltonian density `ℋ_c(q, p)` (`eq18`). -/
def canonicalHamDensity (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q p : VelConfig) : ℝ :=
  (1 / 2 : ℝ) * ⟪p.k, p.k⟫_ℝ - (1 / 2 : ℝ) * ⟪p.k, hessH00⟫_ℝ + ⟪p.k, Rtilde⟫_ℝ +
    2 * ∑ j : Fin 3, ⟪gradK j, gradK j⟫_ℝ -
    3 * ∑ j : Fin 3, (∑ i : Fin 3, (gradK i).entry i j) * (∑ k : Fin 3, (gradK k).entry k j) +
    2 * ∑ i : Fin 3, (gradK i).trace * (∑ j : Fin 3, (gradK j).entry j i) -
    ∑ i : Fin 3, (gradK i).trace ^ 2 +
    2 * ∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * (q.k.entry i j + gradH0 i j)

lemma canonicalHamDensity_def (Rtilde hessH00 : SymTensor3) (gradH0 : Fin 3 → Space3)
    (gradK : Fin 3 → SymTensor3) (q p : VelConfig) :
    canonicalHamDensity Rtilde hessH00 gradH0 gradK q p =
      (1 / 2 : ℝ) * ⟪p.k, p.k⟫_ℝ - (1 / 2 : ℝ) * ⟪p.k, hessH00⟫_ℝ + ⟪p.k, Rtilde⟫_ℝ +
        2 * ∑ j : Fin 3, ⟪gradK j, gradK j⟫_ℝ -
        3 * ∑ j : Fin 3,
          (∑ i : Fin 3, (gradK i).entry i j) * (∑ k : Fin 3, (gradK k).entry k j) +
        2 * ∑ i : Fin 3, (gradK i).trace * (∑ j : Fin 3, (gradK j).entry j i) -
        ∑ i : Fin 3, (gradK i).trace ^ 2 +
        2 * ∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * (q.k.entry i j + gradH0 i j) := by rfl

private lemma inner_sym_gradH0_symm (S : SymTensor3) (gradH0 : Fin 3 → Space3) :
    (∑ i : Fin 3, ∑ j : Fin 3, S.entry i j * (gradH0 j i + gradH0 i j)) =
      2 * ∑ i : Fin 3, ∑ j : Fin 3, S.entry i j * gradH0 i j := by
  have hswap : (∑ i : Fin 3, ∑ j : Fin 3, S.entry i j * gradH0 j i) =
      ∑ i : Fin 3, ∑ j : Fin 3, S.entry i j * gradH0 i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [S.symm j i]
  have hsplit (i j : Fin 3) :
      S.entry i j * (gradH0 j i + gradH0 i j) =
        S.entry i j * gradH0 j i + S.entry i j * gradH0 i j := by ring
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]
  ring

theorem inner_pointwiseMomentum_sub_lag_eq (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q v : VelConfig) :
    ⟪pointwiseMomentum Rtilde hessH00 gradH0 gradK q v, v⟫_ℝ -
        pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q v =
      canonicalHamDensity Rtilde hessH00 gradH0 gradK q
          (pointwiseMomentum Rtilde hessH00 gradH0 gradK q v) +
        (1 / 8 : ℝ) * (‖hessH00‖ ^ 2 - hessH00.trace ^ 2) := by
  set p := pointwiseMomentum Rtilde hessH00 gradH0 gradK q v
  have hp_k :
      p.k = v.k.tracelessPart + (1 / 2 : ℝ) • hessH00.tracelessPart - Rtilde.tracelessPart :=
    pointwiseMomentum_k_traceless Rtilde hessH00 gradH0 gradK q v
  have hp_h : p.h = (1 / 2 : ℝ) • q.lam := pointwiseMomentum_h Rtilde hessH00 gradH0 gradK q v
  have hp_tr : p.k.trace = 0 := pointwiseMomentum_k_trace Rtilde hessH00 gradH0 gradK q v
  have hlag_tr : ⟪v.k.tracelessPart, v.k.tracelessPart⟫_ℝ =
      ⟪v.k, v.k⟫_ℝ - (1 / 3 : ℝ) * v.k.trace ^ 2 := by
    rw [SymTensor3.inner_tracelessPart_self]; ring
  have hR_tr : ⟪Rtilde.tracelessPart, Rtilde.tracelessPart⟫_ℝ =
      ⟪Rtilde, Rtilde⟫_ℝ - (1 / 3 : ℝ) * Rtilde.trace ^ 2 := by
    rw [SymTensor3.inner_tracelessPart_self]; ring
  have hvB_tr : ⟪v.k.tracelessPart, hessH00.tracelessPart⟫_ℝ =
      ⟪v.k, hessH00⟫_ℝ - (1 / 3 : ℝ) * v.k.trace * hessH00.trace :=
    SymTensor3.inner_tracelessPart_self v.k hessH00
  have hvR_tr : ⟪v.k.tracelessPart, Rtilde.tracelessPart⟫_ℝ =
      ⟪v.k, Rtilde⟫_ℝ - (1 / 3 : ℝ) * v.k.trace * Rtilde.trace :=
    SymTensor3.inner_tracelessPart_self v.k Rtilde
  have hBR_tr : ⟪hessH00.tracelessPart, Rtilde.tracelessPart⟫_ℝ =
      ⟪hessH00, Rtilde⟫_ℝ - (1 / 3 : ℝ) * hessH00.trace * Rtilde.trace :=
    SymTensor3.inner_tracelessPart_self hessH00 Rtilde
  have hBB_tr : ⟪hessH00.tracelessPart, hessH00.tracelessPart⟫_ℝ =
      ‖hessH00‖ ^ 2 - (1 / 3 : ℝ) * hessH00.trace ^ 2 := by
    rw [SymTensor3.inner_tracelessPart_self, real_inner_self_eq_norm_sq]; ring
  have hpv_k : ⟪p.k, v.k⟫_ℝ = ⟪p.k, v.k.tracelessPart⟫_ℝ := by
    rw [SymTensor3.inner_tracelessPart_right, hp_tr]; ring
  have hpB : ⟪p.k, hessH00⟫_ℝ = ⟪p.k, hessH00.tracelessPart⟫_ℝ := by
    rw [SymTensor3.inner_tracelessPart_right, hp_tr]; ring
  have hpR : ⟪p.k, Rtilde⟫_ℝ = ⟪p.k, Rtilde.tracelessPart⟫_ℝ := by
    rw [SymTensor3.inner_tracelessPart_right, hp_tr]; ring
  have hpk_norm : ⟪p.k, p.k⟫_ℝ =
      ⟪v.k.tracelessPart, v.k.tracelessPart⟫_ℝ +
        (1 / 4 : ℝ) * ⟪hessH00.tracelessPart, hessH00.tracelessPart⟫_ℝ +
        ⟪Rtilde.tracelessPart, Rtilde.tracelessPart⟫_ℝ +
        ⟪v.k.tracelessPart, hessH00.tracelessPart⟫_ℝ -
        2 * ⟪v.k.tracelessPart, Rtilde.tracelessPart⟫_ℝ -
        ⟪hessH00.tracelessPart, Rtilde.tracelessPart⟫_ℝ := by
    rw [hp_k]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm hessH00.tracelessPart v.k.tracelessPart,
      real_inner_comm Rtilde.tracelessPart v.k.tracelessPart,
      real_inner_comm Rtilde.tracelessPart hessH00.tracelessPart]
    ring
  have hpv_expand : ⟪p.k, v.k⟫_ℝ =
      ⟪v.k.tracelessPart, v.k.tracelessPart⟫_ℝ +
        (1 / 2 : ℝ) * ⟪v.k.tracelessPart, hessH00.tracelessPart⟫_ℝ -
        ⟪v.k.tracelessPart, Rtilde.tracelessPart⟫_ℝ := by
    rw [hpv_k, hp_k]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm hessH00.tracelessPart v.k.tracelessPart,
      real_inner_comm Rtilde.tracelessPart v.k.tracelessPart]
  have hpB_expand : ⟪p.k, hessH00⟫_ℝ =
      ⟪v.k.tracelessPart, hessH00.tracelessPart⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessH00.tracelessPart, hessH00.tracelessPart⟫_ℝ -
        ⟪hessH00.tracelessPart, Rtilde.tracelessPart⟫_ℝ := by
    rw [hpB, hp_k]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
    rw [real_inner_comm Rtilde.tracelessPart hessH00.tracelessPart]
  have hpR_expand : ⟪p.k, Rtilde⟫_ℝ =
      ⟪v.k.tracelessPart, Rtilde.tracelessPart⟫_ℝ +
        (1 / 2 : ℝ) * ⟪hessH00.tracelessPart, Rtilde.tracelessPart⟫_ℝ -
        ⟪Rtilde.tracelessPart, Rtilde.tracelessPart⟫_ℝ := by
    rw [hpR, hp_k]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left]
  have hquad_id : ⟪p.k, v.k⟫_ℝ -
      ((1 / 2 : ℝ) * (⟪v.k, v.k⟫_ℝ + ⟪Rtilde, Rtilde⟫_ℝ + ⟪v.k, hessH00⟫_ℝ -
        2 * ⟪v.k, Rtilde⟫_ℝ - ⟪hessH00, Rtilde⟫_ℝ) -
      (1 / 6 : ℝ) * (v.k.trace ^ 2 + Rtilde.trace ^ 2 + v.k.trace * hessH00.trace -
        2 * v.k.trace * Rtilde.trace - Rtilde.trace * hessH00.trace) +
      (1 / 12 : ℝ) * hessH00.trace ^ 2) =
      (1 / 2 : ℝ) * ⟪p.k, p.k⟫_ℝ - (1 / 2 : ℝ) * ⟪p.k, hessH00⟫_ℝ + ⟪p.k, Rtilde⟫_ℝ +
        (1 / 8 : ℝ) * (‖hessH00‖ ^ 2 - hessH00.trace ^ 2) := by
    rw [hpv_expand, hpk_norm, hpB_expand, hpR_expand, hlag_tr, hR_tr, hvB_tr, hvR_tr, hBR_tr,
      hBB_tr]
    ring
  have hp_h0 : p.h0 = 0 := pointwiseMomentum_h0 Rtilde hessH00 gradH0 gradK q v
  have hp_h00 : p.h00 = 0 := pointwiseMomentum_h00 Rtilde hessH00 gradH0 gradK q v
  have hp_lam : p.lam = 0 := pointwiseMomentum_lam Rtilde hessH00 gradH0 gradK q v
  have hp_inner : ⟪p, v⟫_ℝ = ⟪p.k, v.k⟫_ℝ + (1 / 2 : ℝ) * ⟪q.lam, v.h⟫_ℝ := by
    simp only [VelConfig.inner_def, hp_h, hp_h0, hp_h00, hp_lam, inner_zero_left, zero_mul,
      add_zero, real_inner_smul_left]
  have hlam_eq : ∑ i : Fin 3, ∑ j : Fin 3,
      q.lam.entry i j * (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j)) =
      2 * (∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * (q.k.entry i j + gradH0 i j)) -
        (1 / 2 : ℝ) * ⟪q.lam, v.h⟫_ℝ := by
    have hq_lam : q.lam = (2 : ℝ) • p.h := by
      rw [hp_h, smul_smul]; norm_num
    have h1 : ∀ i j : Fin 3,
        q.lam.entry i j *
          (q.k.entry i j - (1 / 2 : ℝ) * (v.h.entry i j - gradH0 j i - gradH0 i j)) =
          (2 : ℝ) * (p.h.entry i j * q.k.entry i j) -
            (1 / 2 : ℝ) * (q.lam.entry i j * v.h.entry i j) +
            p.h.entry i j * (gradH0 j i + gradH0 i j) := by
      intro i j
      have he : q.lam.entry i j = 2 * p.h.entry i j := by rw [hq_lam]; rfl
      rw [he]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      inner_sym_gradH0_symm, SymTensor3.inner_def]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * (q.k.entry i j + gradH0 i j)) =
        (∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * q.k.entry i j) +
          ∑ i : Fin 3, ∑ j : Fin 3, p.h.entry i j * gradH0 i j := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsum]
    ring
  rw [hp_inner, pointwiseFirstOrderLag_def, canonicalHamDensity_def, hlam_eq]
  linarith [hquad_id]

/-- Velocity selection inverting the Legendre map on the primary constraint surface. -/
def velSolution (hessH00 Rtilde : SymTensor3)
    (z : VelConfig × StrongDual ℝ VelConfig) : VelConfig :=
  ⟨((InnerProductSpace.toDual ℝ VelConfig).symm z.2).k - (1 / 2 : ℝ) • hessH00 + Rtilde,
    0, 0, 0, 0⟩

theorem linearLegendreMap_pointwiseFirstOrderLag (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q p : VelConfig)
    (hp_tr : p.k.trace = 0) (hp_h : p.h = (1 / 2 : ℝ) • q.lam) (hp_h0 : p.h0 = 0)
    (hp_h00 : p.h00 = 0) (hp_lam : p.lam = 0) :
    TauCeti.linearLegendreMap
        (fun qv : VelConfig × VelConfig ↦
          pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK qv.1 qv.2)
        (q, velSolution hessH00 Rtilde (q, InnerProductSpace.toDual ℝ VelConfig p)) =
      (q, InnerProductSpace.toDual ℝ VelConfig p) := by
  set v := velSolution hessH00 Rtilde (q, InnerProductSpace.toDual ℝ VelConfig p)
  have hmom : pointwiseMomentum Rtilde hessH00 gradH0 gradK q v = p := by
    ext
    · rw [pointwiseMomentum_k_traceless]
      have hvk : v.k = p.k - (1 / 2 : ℝ) • hessH00 + Rtilde := by
        simp [v, velSolution]
      rw [hvk]
      simp only [SymTensor3.tracelessPart_add, SymTensor3.tracelessPart_sub,
        SymTensor3.tracelessPart_smul, (SymTensor3.tracelessPart_eq_self_iff p.k).mpr hp_tr]
      abel
    · rw [pointwiseMomentum_h, hp_h]
    · rw [pointwiseMomentum_h0, hp_h0]
    · rw [pointwiseMomentum_h00, hp_h00]
    · rw [pointwiseMomentum_lam, hp_lam]
  refine Prod.ext (TauCeti.linearLegendreMap_fst _ _) ?_
  have hdual := congrArg (InnerProductSpace.toDual ℝ VelConfig) hmom
  rw [pointwiseMomentum_def, LinearIsometryEquiv.apply_symm_apply] at hdual
  simpa [TauCeti.linearLegendreMap_snd] using hdual

/-- Exact relation between `TauCeti.legendreHamiltonian` (`eq17`) and `canonicalHamDensity`
(`eq18`) on the primary constraint surface: they differ solely by the spatial divergence
`(1/8) * (‖hessH00‖² - (∇² h_{00})²)`. -/
theorem legendreHamiltonian_pointwiseFirstOrderLag (Rtilde hessH00 : SymTensor3)
    (gradH0 : Fin 3 → Space3) (gradK : Fin 3 → SymTensor3) (q p : VelConfig)
    (hp_tr : p.k.trace = 0) (hp_h : p.h = (1 / 2 : ℝ) • q.lam) (hp_h0 : p.h0 = 0)
    (hp_h00 : p.h00 = 0) (hp_lam : p.lam = 0) :
    TauCeti.legendreHamiltonian
        (fun qv : VelConfig × VelConfig ↦
          pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK qv.1 qv.2)
        (velSolution hessH00 Rtilde) (q, InnerProductSpace.toDual ℝ VelConfig p) =
      canonicalHamDensity Rtilde hessH00 gradH0 gradK q p +
        (1 / 8 : ℝ) * (‖hessH00‖ ^ 2 - hessH00.trace ^ 2) := by
  set L : VelConfig × VelConfig → ℝ :=
    fun qv ↦ pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK qv.1 qv.2
  set v := velSolution hessH00 Rtilde (q, InnerProductSpace.toDual ℝ VelConfig p)
  have hleg := linearLegendreMap_pointwiseFirstOrderLag Rtilde hessH00 gradH0 gradK q p
    hp_tr hp_h hp_h0 hp_h00 hp_lam
  have hmom : pointwiseMomentum Rtilde hessH00 gradH0 gradK q v = p := by
    rw [pointwiseMomentum_def, hleg]
    exact (InnerProductSpace.toDual ℝ VelConfig).symm_apply_apply p
  rw [TauCeti.legendreHamiltonian_apply]
  change (InnerProductSpace.toDual ℝ VelConfig p) v - L (q, v) = _
  rw [toDual_apply_apply, ← hmom]
  exact inner_pointwiseMomentum_sub_lag_eq Rtilde hessH00 gradH0 gradK q v

/-- Coordinate partial derivative `∂_i` on 3D spatial Schwartz functions. -/
def partial3 (i : Fin 3) (φ : 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) :=
  LineDeriv.lineDerivOpCLM ℝ 𝓢(Space3, ℝ) (space3Basis i) φ

lemma partial3_def (i : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    partial3 i φ = ∂_{space3Basis i} φ := by rfl

@[simp]
theorem partial3_apply (i : Fin 3) (φ : 𝓢(Space3, ℝ)) (x : Space3) :
    partial3 i φ x = ∂_{space3Basis i} φ x := by rfl

@[simp]
theorem partial3_add (i : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    partial3 i (f + g) = partial3 i f + partial3 i g :=
  map_add _ f g

@[simp]
theorem partial3_smul (i : Fin 3) (c : ℝ) (f : 𝓢(Space3, ℝ)) :
    partial3 i (c • f) = c • partial3 i f :=
  map_smul _ c f

@[simp]
theorem partial3_sub (i : Fin 3) (f g : 𝓢(Space3, ℝ)) :
    partial3 i (f - g) = partial3 i f - partial3 i g :=
  map_sub _ f g

@[simp]
theorem partial3_neg (i : Fin 3) (f : 𝓢(Space3, ℝ)) :
    partial3 i (-f) = -partial3 i f :=
  map_neg _ f

@[simp]
theorem partial3_zero (i : Fin 3) : partial3 i 0 = 0 :=
  map_zero _

theorem partial3_sum {ι : Type*} (s : Finset ι) (i : Fin 3) (f : ι → 𝓢(Space3, ℝ)) :
    partial3 i (∑ k ∈ s, f k) = ∑ k ∈ s, partial3 i (f k) :=
  map_sum _ f s

theorem partial3_comm (i j : Fin 3) (φ : 𝓢(Space3, ℝ)) :
    partial3 i (partial3 j φ) = partial3 j (partial3 i φ) :=
  SchwartzMap.lineDerivOp_comm φ (space3Basis i) (space3Basis j)

/-- Spatial Hessian tensor `(∂_i ∂_j φ)(x)` of a 3D Schwartz function `φ : 𝓢(Space3, ℝ)`. -/
def hessMat3 (φ : 𝓢(Space3, ℝ)) (x : Space3) : SymTensor3 where
  entry i j := partial3 i (partial3 j φ) x
  symm i j := by rw [partial3_comm i j φ]

@[simp]
theorem hessMat3_entry (φ : 𝓢(Space3, ℝ)) (x : Space3) (i j : Fin 3) :
    (hessMat3 φ x).entry i j = partial3 i (partial3 j φ) x := by rfl

/-- The difference `(‖hessH00‖² - (∇² h_{00})²)` is a pure spatial divergence on `Space3` and
integrates to `0` for every Schwartz field `φ : 𝓢(Space3, ℝ)`. -/
theorem integral_hessian_norm_sq_sub_trace_sq (φ : 𝓢(Space3, ℝ)) :
    (∫ x : Space3, (‖hessMat3 φ x‖ ^ 2 - (hessMat3 φ x).trace ^ 2)) = 0 := by
  have hint (i j : Fin 3) :
      (∫ x : Space3, partial3 i (partial3 j φ) x * partial3 i (partial3 j φ) x) =
        ∫ x : Space3, partial3 i (partial3 i φ) x * partial3 j (partial3 j φ) x := by
    have h1 : (∫ x : Space3, partial3 i (partial3 j φ) x * partial3 i (partial3 j φ) x) =
        -∫ x : Space3, partial3 i (partial3 i (partial3 j φ)) x * partial3 j φ x := by
      simp only [partial3_def]
      exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
        (∂_{space3Basis i} (∂_{space3Basis j} φ)) (∂_{space3Basis j} φ) (space3Basis i)
    have h2 : (∫ x : Space3, partial3 i (partial3 i φ) x * partial3 j (partial3 j φ) x) =
        -∫ x : Space3, partial3 j (partial3 i (partial3 i φ)) x * partial3 j φ x := by
      simp only [partial3_def]
      exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
        (∂_{space3Basis i} (∂_{space3Basis i} φ)) (∂_{space3Basis j} φ) (space3Basis j)
    rw [h1, h2, partial3_comm i j φ, partial3_comm i j (partial3 i φ)]
  have hpt (x : Space3) :
      ‖hessMat3 φ x‖ ^ 2 - (hessMat3 φ x).trace ^ 2 =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
              (partial3 i (partial3 j φ)) (partial3 i (partial3 j φ)) x -
            SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
              (partial3 i (partial3 i φ)) (partial3 j (partial3 j φ)) x) := by
    rw [SymTensor3.norm_sq_eq, SymTensor3.trace_def]
    simp only [hessMat3, SchwartzMap.pairing_apply, ContinuousLinearMap.mul_apply', sq]
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hsum_int :
      (∫ x : Space3, ∑ i : Fin 3, ∑ j : Fin 3,
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 j φ)) (partial3 i (partial3 j φ)) x -
          SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 i φ)) (partial3 j (partial3 j φ)) x)) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((∫ x : Space3, partial3 i (partial3 j φ) x * partial3 i (partial3 j φ) x) -
            ∫ x : Space3, partial3 i (partial3 i φ) x * partial3 j (partial3 j φ) x) := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ ?_]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact integral_sub
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 j φ)) (partial3 i (partial3 j φ))).integrable
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 i φ)) (partial3 j (partial3 j φ))).integrable
      · exact ((SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 j φ)) (partial3 i (partial3 j φ))) -
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 i φ)) (partial3 j (partial3 j φ)))).integrable
    · exact (Finset.univ.sum fun j : Fin 3 ↦
        (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 j φ)) (partial3 i (partial3 j φ)) -
          SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ)
            (partial3 i (partial3 i φ)) (partial3 j (partial3 j φ)))).integrable
  simp_rw [hpt, hsum_int, hint, sub_self, Finset.sum_const_zero]

end

end Papers.arxiv_2302_07997

end
