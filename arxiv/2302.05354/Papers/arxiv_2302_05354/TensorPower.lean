module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import TauCeti.LinearAlgebra.PiTensorProduct.Fin

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Completed Hilbert Tensor Powers and Symmetric-Group Action

For an arbitrary complex Hilbert space $H$ (without finite-dimensionality assumptions) and $n \in
\mathbb{N}$, this module constructs the completed $n$-fold Hilbert tensor power
`HilbertTensorPower H n` as the uniform metric completion of the algebraic `Fin n`-indexed tensor
product $\bigotimes_{i=0}^{n-1} H$, establishes pure-tensor calculus, norm density, extensionality,
the unitary permutation representation of $S_n = \mathrm{Perm}(\mathrm{Fin}\;n)$, tensor products
of bounded operators with their permutation-conjugation and positivity laws, and recursive
factor-splitting isometric equivalences.

## Main declarations

* `instInnerPiTensorPower`, `instNormedAddCommGroupPiTensorPower`,
  `instInnerProductSpacePiTensorPower`, `piTensor_inner_tprod`, `piTensor_norm_tprod`,
  `piTensor_inner_add_left`, `piTensor_inner_smul_left`, `piTensor_inner_conj_symm`,
  `piTensor_inner_pos_definite`: canonical inner product and normed structure on
  `⨂[ℂ] (_ : Fin n), H`.
* `HilbertTensorPower`, `HilbertTensorPower.tprod`, `HilbertTensorPower.inner_tprod`,
  `HilbertTensorPower.norm_tprod`, `HilbertTensorPower.dense_span_tprod`,
  `HilbertTensorPower.hom_ext`, `HilbertTensorPower.ext_inner_tprod`: completed $n$-fold Hilbert
  tensor power, pure tensors, norm density, and continuous-linear / inner-product extensionality.
* `HilbertTensorPower.reindexEquiv`, `HilbertTensorPower.reindexEquiv_tprod`,
  `HilbertTensorPower.permRep`: unitary permutation action of `Equiv.Perm (Fin n)` on
  `HilbertTensorPower H n`.
* `HilbertTensorPower.opProd`, `HilbertTensorPower.opProd_tprod`,
  `HilbertTensorPower.norm_opProd_le`, `HilbertTensorPower.opProd_one`,
  `HilbertTensorPower.opProd_comp`, `HilbertTensorPower.star_opProd`,
  `HilbertTensorPower.opProd_nonneg`, `HilbertTensorPower.conj_permRep_opProd`: bounded tensor
  product operators on `HilbertTensorPower H n`, adjoint/positivity compatibility, and
  permutation conjugation covariance.
* `HilbertTensorPower.zeroEquiv`, `HilbertTensorPower.oneEquiv`,
  `HilbertTensorPower.succEquiv`, `HilbertTensorPower.initLastEquiv`,
  `HilbertTensorPower.permCastSuccHom`, `HilbertTensorPower.permCastSucc_stabilizer`,
  `HilbertTensorPower.permCastSuccEquivStabilizer`,
  `HilbertTensorPower.initLastEquiv_conj_opProd`,
  `HilbertTensorPower.initLastEquiv_conj_permRep_castSucc`,
  `HilbertTensorPower.initLastEquiv_conj_permRep_stabilizer`: base-case identifications and
  recursive factor-splitting isometric equivalences compatible with `opProd` and `permRep`.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 3.5 ("Example:
  Permutations"): models $\mathcal{H}^{\otimes n}$, the $S_n$-action permuting tensor factors,
  product operators $A_1 \otimes \cdots \otimes A_n \in B(\mathcal{H})^{\otimes n} \cong
  B(\mathcal{H}^{\otimes n})$, and the splitting $B(\mathcal{H}^{\otimes n})^{S_{n-1}} \cong
  B(\mathcal{H}^{\otimes (n-1)})^{S_{n-1}} \otimes B(\mathcal{H})$ under standard Lean axioms.
-/

public section

open scoped ComplexConjugate InnerProductSpace TensorProduct
open UniformSpace

namespace Papers.arxiv_2302_05354

/-! ### Inner product and normed structure on `⨂[ℂ] (_ : Fin n), H` -/

section PiTensorInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Auxiliary bra functional `(⨂[ℂ] (_ : Fin n), H) →ₗ[ℂ] ℂ` pairing against a pure tensor `x`. -/
noncomputable def piTensorBra {n : ℕ} (x : Fin n → H) :
    (⨂[ℂ] (_ : Fin n), H) →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun i => (innerSL ℂ (x i)).toLinearMap)

private theorem piTensorBra_tprod {n : ℕ} (x y : Fin n → H) :
    piTensorBra x (PiTensorProduct.tprod ℂ y) = ∏ i, inner ℂ (x i) (y i) := by
  simp [piTensorBra]

private theorem piTensorBra_update_add_aux {n : ℕ} (v : ⨂[ℂ] (_ : Fin n), H)
    [DecidableEq (Fin n)] (x : Fin n → H) (i : Fin n) (a b : H) :
    starRingEnd ℂ (piTensorBra (@Function.update _ _ ‹_› x i (a + b)) v) =
      starRingEnd ℂ (piTensorBra (@Function.update _ _ ‹_› x i a) v) +
        starRingEnd ℂ (piTensorBra (@Function.update _ _ ‹_› x i b) v) := by
  have hlin : piTensorBra (@Function.update _ _ ‹_› x i (a + b)) =
      piTensorBra (@Function.update _ _ ‹_› x i a) +
        piTensorBra (@Function.update _ _ ‹_› x i b) := by
    ext y
    simp only [LinearMap.compMultilinearMap_apply, piTensorBra_tprod, LinearMap.add_apply]
    have h1 : ∀ j, inner ℂ (@Function.update _ _ ‹_› x i (a + b) j) (y j) =
        @Function.update _ _ ‹_› (fun k => inner ℂ (x k) (y k)) i
          (inner ℂ a (y i) + inner ℂ b (y i)) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [inner_add_left]
      · simp [hj]
    have h2 : ∀ j, inner ℂ (@Function.update _ _ ‹_› x i a j) (y j) =
        @Function.update _ _ ‹_› (fun k => inner ℂ (x k) (y k)) i (inner ℂ a (y i)) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have h3 : ∀ j, inner ℂ (@Function.update _ _ ‹_› x i b j) (y j) =
        @Function.update _ _ ‹_› (fun k => inner ℂ (x k) (y k)) i (inner ℂ b (y i)) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [h1, h2, h3]
    exact (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).map_update_add
      (fun k => inner ℂ (x k) (y k)) i (inner ℂ a (y i)) (inner ℂ b (y i))
  rw [LinearMap.congr_fun hlin v, LinearMap.add_apply, map_add]

private theorem piTensorBra_update_smul_aux {n : ℕ} (v : ⨂[ℂ] (_ : Fin n), H)
    [DecidableEq (Fin n)] (x : Fin n → H) (i : Fin n) (c : ℂ) (a : H) :
    starRingEnd ℂ (piTensorBra (@Function.update _ _ ‹_› x i (c • a)) v) =
      c • starRingEnd ℂ (piTensorBra (@Function.update _ _ ‹_› x i a) v) := by
  have hlin : piTensorBra (@Function.update _ _ ‹_› x i (c • a)) =
      starRingEnd ℂ c • piTensorBra (@Function.update _ _ ‹_› x i a) := by
    ext y
    simp only [LinearMap.compMultilinearMap_apply, piTensorBra_tprod, LinearMap.smul_apply,
      smul_eq_mul]
    have h1 : ∀ j, inner ℂ (@Function.update _ _ ‹_› x i (c • a) j) (y j) =
        @Function.update _ _ ‹_› (fun k => inner ℂ (x k) (y k)) i
          (starRingEnd ℂ c * inner ℂ a (y i)) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [inner_smul_left]
      · simp [hj]
    have h2 : ∀ j, inner ℂ (@Function.update _ _ ‹_› x i a j) (y j) =
        @Function.update _ _ ‹_› (fun k => inner ℂ (x k) (y k)) i (inner ℂ a (y i)) j := by
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [h1, h2]
    exact (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).map_update_smul
      (fun k => inner ℂ (x k) (y k)) i (starRingEnd ℂ c) (inner ℂ a (y i))
  rw [LinearMap.congr_fun hlin v]
  simp

/-- Auxiliary sesquilinear inner product function on `⨂[ℂ] (_ : Fin n), H`. -/
noncomputable def piTensorInnerAux {n : ℕ} (u v : ⨂[ℂ] (_ : Fin n), H) : ℂ :=
  starRingEnd ℂ (PiTensorProduct.lift
    { toFun := fun x => starRingEnd ℂ (piTensorBra x v)
      map_update_add' := piTensorBra_update_add_aux v
      map_update_smul' := piTensorBra_update_smul_aux v } u)

/-- Canonical complex inner product on `⨂[ℂ] (_ : Fin n), H`. -/
noncomputable scoped instance instInnerPiTensorPower (n : ℕ) :
    Inner ℂ (⨂[ℂ] (_ : Fin n), H) where
  inner := piTensorInnerAux

private theorem piTensorInner_eq_aux {n : ℕ} (u v : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ u v = piTensorInnerAux u v := by
  rfl

private theorem piTensorInner_tprod_left {n : ℕ} (x : Fin n → H) (v : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ (PiTensorProduct.tprod ℂ x) v = piTensorBra x v := by
  rw [piTensorInner_eq_aux, piTensorInnerAux, PiTensorProduct.lift.tprod]
  exact starRingEnd_self_apply _

/-- On algebraic pure tensors in `⨂[ℂ] (_ : Fin n), H`, the inner product is the product of the
factor inner products. -/
@[scoped simp] theorem piTensor_inner_tprod {n : ℕ} (x y : Fin n → H) :
    inner ℂ (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) =
      ∏ i, inner ℂ (x i) (y i) := by
  rw [piTensorInner_tprod_left, piTensorBra_tprod]

/-- Additivity of the tensor-product inner product in the left argument. -/
theorem piTensor_inner_add_left {n : ℕ} (u₁ u₂ v : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ (u₁ + u₂) v = inner ℂ u₁ v + inner ℂ u₂ v := by
  simp only [piTensorInner_eq_aux, piTensorInnerAux, map_add]

/-- Conjugate-linearity of the tensor-product inner product in the left argument. -/
theorem piTensor_inner_smul_left {n : ℕ} (u v : ⨂[ℂ] (_ : Fin n), H) (c : ℂ) :
    inner ℂ (c • u) v = starRingEnd ℂ c * inner ℂ u v := by
  simp only [piTensorInner_eq_aux, piTensorInnerAux, map_smul, smul_eq_mul, map_mul]

private theorem piTensorInner_add_right {n : ℕ} (u v₁ v₂ : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ u (v₁ + v₂) = inner ℂ u v₁ + inner ℂ u v₂ := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff c x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensor_inner_smul_left,
      piTensor_inner_smul_left, piTensor_inner_smul_left, ← mul_add]
    congr 1
    simp only [piTensorInner_tprod_left, map_add]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [piTensor_inner_add_left, piTensor_inner_add_left, piTensor_inner_add_left, ih₁, ih₂]
    abel

private theorem piTensorInner_smul_right {n : ℕ} (c : ℂ) (u v : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ u (c • v) = c * inner ℂ u v := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff d x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensor_inner_smul_left,
      piTensor_inner_smul_left]
    simp only [piTensorInner_tprod_left, map_smul, smul_eq_mul]
    ring
  | add u₁ u₂ ih₁ ih₂ =>
    rw [piTensor_inner_add_left, piTensor_inner_add_left, ih₁, ih₂, mul_add]

/-- Conjugate symmetry of the tensor-product inner product on `⨂[ℂ] (_ : Fin n), H`. -/
theorem piTensor_inner_conj_symm {n : ℕ} (u v : ⨂[ℂ] (_ : Fin n), H) :
    starRingEnd ℂ (inner ℂ v u) = inner ℂ u v := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff c x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensorInner_smul_right,
      piTensor_inner_smul_left, map_mul]
    congr 1
    induction v using PiTensorProduct.induction_on' with
    | tprodCoeff d y =>
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensor_inner_smul_left,
        piTensorInner_smul_right, map_mul, starRingEnd_self_apply]
      congr 1
      rw [piTensor_inner_tprod, piTensor_inner_tprod, map_prod]
      exact Finset.prod_congr rfl fun i _ => inner_conj_symm (x i) (y i)
    | add v₁ v₂ ih₁ ih₂ =>
      rw [piTensor_inner_add_left, piTensorInner_add_right, map_add, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [piTensorInner_add_right, piTensor_inner_add_left, map_add, ih₁, ih₂]

private theorem piTensor_step_pos_definite {n : ℕ} {M : Type*}
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (eM : M ≃ₗ[ℂ] (⨂[ℂ] (_ : Fin n), H))
    (hinnerM : ∀ a b : M, inner ℂ a b = inner ℂ (eM a) (eM b))
    (u : ⨂[ℂ] (_ : Fin (n + 1)), H) :
    0 ≤ RCLike.re (inner ℂ u u) ∧ (inner ℂ u u = 0 → u = 0) := by
  let e : H ⊗[ℂ] M ≃ₗ[ℂ] (⨂[ℂ] (_ : Fin (n + 1)), H) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ H) eM).trans
      (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H))
  have hinner : ∀ a b : H ⊗[ℂ] M, inner ℂ (e a) (e b) = inner ℂ a b := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul x₀ u₀ =>
      induction b using TensorProduct.inductionOn with
      | tmul y₀ v₀ =>
        rw [TensorProduct.inner_tmul, hinnerM u₀ v₀]
        let t : ⨂[ℂ] (_ : Fin n), H := eM u₀
        let s : ⨂[ℂ] (_ : Fin n), H := eM v₀
        have hu₀ : u₀ = eM.symm t := (eM.symm_apply_apply u₀).symm
        have hv₀ : v₀ = eM.symm s := (eM.symm_apply_apply v₀).symm
        change inner ℂ (e (x₀ ⊗ₜ[ℂ] u₀)) (e (y₀ ⊗ₜ[ℂ] v₀)) = inner ℂ x₀ y₀ * inner ℂ t s
        rw [hu₀, hv₀]
        induction t using PiTensorProduct.induction_on' with
        | tprodCoeff c x =>
          rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, TensorProduct.tmul_smul,
            map_smul, piTensor_inner_smul_left, piTensor_inner_smul_left, mul_left_comm]
          congr 1
          induction s using PiTensorProduct.induction_on' with
          | tprodCoeff d y =>
            rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, TensorProduct.tmul_smul,
              map_smul, piTensorInner_smul_right, piTensorInner_smul_right, mul_left_comm]
            congr 1
            have he_tprod : ∀ (z : H) (w : Fin n → H),
                e (z ⊗ₜ[ℂ] eM.symm (PiTensorProduct.tprod ℂ w)) =
                  PiTensorProduct.tprod ℂ (Fin.cons z w) := fun z w => by
              simp [e]
            rw [he_tprod, he_tprod, piTensor_inner_tprod, piTensor_inner_tprod,
              Fin.prod_univ_succ]
            simp
          | add s₁ s₂ ih₁ ih₂ =>
            rw [map_add, TensorProduct.tmul_add, map_add, piTensorInner_add_right,
              piTensorInner_add_right, mul_add, ih₁, ih₂]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [map_add, TensorProduct.tmul_add, map_add, piTensor_inner_add_left,
            piTensor_inner_add_left, mul_add, ih₁, ih₂]
      | add b₁ b₂ ih₁ ih₂ =>
        rw [map_add, piTensorInner_add_right, inner_add_right (𝕜 := ℂ), ih₁, ih₂]
    | add a₁ a₂ ih₁ ih₂ =>
      rw [map_add, piTensor_inner_add_left, inner_add_left (𝕜 := ℂ), ih₁, ih₂]
  have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
  rw [hu, hinner (e.symm u) (e.symm u)]
  refine ⟨inner_self_nonneg (𝕜 := ℂ) (x := e.symm u), fun h0 => ?_⟩
  rw [(inner_self_eq_zero (𝕜 := ℂ) (x := e.symm u)).mp h0, map_zero]

/-- Positive-definiteness of the tensor-product inner product on `⨂[ℂ] (_ : Fin n), H`. -/
theorem piTensor_inner_pos_definite :
    ∀ (n : ℕ) (u : ⨂[ℂ] (_ : Fin n), H),
      0 ≤ RCLike.re (inner ℂ u u) ∧ (inner ℂ u u = 0 → u = 0)
  | 0, u => by
    let e : (⨂[ℂ] (_ : Fin 0), H) ≃ₗ[ℂ] ℂ := PiTensorProduct.isEmptyEquiv (Fin 0)
    have he : ∀ a b : ⨂[ℂ] (_ : Fin 0), H, inner ℂ a b = inner ℂ (e a) (e b) := by
      intro a b
      induction a using PiTensorProduct.induction_on' with
      | tprodCoeff c x =>
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensor_inner_smul_left, map_smul]
        simp only [inner_smul_left]
        congr 1
        induction b using PiTensorProduct.induction_on' with
        | tprodCoeff d y =>
          rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, piTensorInner_smul_right, map_smul]
          simp [e]
        | add b₁ b₂ ih₁ ih₂ =>
          rw [piTensorInner_add_right, map_add, inner_add_right, ih₁, ih₂]
      | add a₁ a₂ ih₁ ih₂ =>
        rw [piTensor_inner_add_left, map_add, inner_add_left, ih₁, ih₂]
    rw [he u u]
    refine ⟨inner_self_nonneg, fun h0 => e.injective ?_⟩
    rw [map_zero]
    exact inner_self_eq_zero.mp h0
  | n + 1, u => by
    let coreN : InnerProductSpace.Core ℂ (⨂[ℂ] (_ : Fin n), H) :=
      { conj_inner_symm := piTensor_inner_conj_symm
        re_inner_nonneg := fun x => (piTensor_inner_pos_definite n x).1
        add_left := piTensor_inner_add_left
        smul_left := piTensor_inner_smul_left
        definite := fun x => (piTensor_inner_pos_definite n x).2 }
    exact @piTensor_step_pos_definite H _ _ n (⨂[ℂ] (_ : Fin n), H)
      coreN.toNormedAddCommGroup (InnerProductSpace.ofCore coreN.toCore)
      { toFun := id, invFun := id, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      (fun _ _ => rfl) u

/-- Canonical normed additive commutative group structure on `⨂[ℂ] (_ : Fin n), H` induced by
the tensor-product inner product. -/
noncomputable scoped instance instNormedAddCommGroupPiTensorPower (n : ℕ) :
    NormedAddCommGroup (⨂[ℂ] (_ : Fin n), H) :=
  let core : InnerProductSpace.Core ℂ (⨂[ℂ] (_ : Fin n), H) :=
    { conj_inner_symm := piTensor_inner_conj_symm
      re_inner_nonneg := fun x => (piTensor_inner_pos_definite n x).1
      add_left := piTensor_inner_add_left
      smul_left := piTensor_inner_smul_left
      definite := fun x => (piTensor_inner_pos_definite n x).2 }
  core.toNormedAddCommGroup

/-- Canonical complex inner product space structure on `⨂[ℂ] (_ : Fin n), H` satisfying
`⟪⨂ₜ i, x i, ⨂ₜ i, y i⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ`. -/
noncomputable scoped instance instInnerProductSpacePiTensorPower (n : ℕ) :
    InnerProductSpace ℂ (⨂[ℂ] (_ : Fin n), H) :=
  .ofCore _

/-- The norm of an algebraic pure tensor in `⨂[ℂ] (_ : Fin n), H` is the product of the norms of
its factors. -/
@[scoped simp] theorem piTensor_norm_tprod {n : ℕ} (x : Fin n → H) :
    ‖PiTensorProduct.tprod ℂ x‖ = ∏ i, ‖x i‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), piTensor_inner_tprod]
  have hprod : (∏ i, inner ℂ (x i) (x i) : ℂ) = (((∏ i, ‖x i‖) ^ 2 : ℝ) : ℂ) := by
    simp only [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), Finset.prod_pow, Complex.ofReal_pow,
      Complex.ofReal_prod]
    rfl
  rw [hprod]
  exact Complex.ofReal_re _

private theorem piTensor_finCons_inner {n : ℕ} (a b : H ⊗[ℂ] (⨂[ℂ] (_ : Fin n), H)) :
    inner ℂ (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H) a)
      (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H) b) = inner ℂ a b := by
  induction a using TensorProduct.inductionOn with
  | tmul x₀ u₀ =>
    induction b using TensorProduct.inductionOn with
    | tmul y₀ v₀ =>
      rw [TensorProduct.inner_tmul]
      induction u₀ using PiTensorProduct.induction_on' with
      | tprodCoeff c x =>
        rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, TensorProduct.tmul_smul, map_smul,
          piTensor_inner_smul_left, piTensor_inner_smul_left, mul_left_comm]
        congr 1
        induction v₀ using PiTensorProduct.induction_on' with
        | tprodCoeff d y =>
          rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, TensorProduct.tmul_smul, map_smul,
            piTensorInner_smul_right, piTensorInner_smul_right, mul_left_comm]
          congr 1
          simp [Fin.prod_univ_succ]
        | add v₁ v₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, map_add, piTensorInner_add_right,
            piTensorInner_add_right, mul_add, ih₁, ih₂]
      | add u₁ u₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add, piTensor_inner_add_left,
          piTensor_inner_add_left, mul_add, ih₁, ih₂]
    | add b₁ b₂ ih₁ ih₂ =>
      rw [map_add, piTensorInner_add_right, inner_add_right (𝕜 := ℂ), ih₁, ih₂]
  | add a₁ a₂ ih₁ ih₂ =>
    rw [map_add, piTensor_inner_add_left, inner_add_left (𝕜 := ℂ), ih₁, ih₂]

variable (H) in
private noncomputable def finConsIsometry (n : ℕ) :
    H ⊗[ℂ] (⨂[ℂ] (_ : Fin n), H) ≃ₗᵢ[ℂ] (⨂[ℂ] (_ : Fin (n + 1)), H) :=
  (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H)).isometryOfInner
    piTensor_finCons_inner

private theorem piTensor_map_norm_le :
    ∀ (n : ℕ) (A : Fin n → (H →L[ℂ] H)) (x : ⨂[ℂ] (_ : Fin n), H),
      ‖PiTensorProduct.map (fun i => (A i).toLinearMap) x‖ ≤ (∏ i, ‖A i‖) * ‖x‖
  | 0, A, x => by
    have hid : PiTensorProduct.map (fun i : Fin 0 => (A i).toLinearMap) = LinearMap.id := by
      ext v
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.id_apply]
      congr 1
      ext i
      exact Fin.elim0 i
    rw [hid, LinearMap.id_apply]
    simp
  | n + 1, A, x => by
    let B : (⨂[ℂ] (_ : Fin n), H) →L[ℂ] (⨂[ℂ] (_ : Fin n), H) :=
      (PiTensorProduct.map (fun j : Fin n => (A j.succ).toLinearMap)).mkContinuous
        (∏ j : Fin n, ‖A j.succ‖) (piTensor_map_norm_le n (fun j => A j.succ))
    have hcomm : (PiTensorProduct.map (fun i : Fin (n + 1) => (A i).toLinearMap)).comp
        (finConsIsometry H n).toLinearEquiv.toLinearMap =
        (finConsIsometry H n).toLinearEquiv.toLinearMap.comp
          (TensorProduct.mapL (A 0) B).toLinearMap := by
      apply TensorProduct.ext
      apply LinearMap.ext
      intro x₀
      apply PiTensorProduct.ext
      ext v
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply,
        TensorProduct.mk_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toLinearEquiv, Function.comp_apply,
        ContinuousLinearMap.coe_coe, TensorProduct.mapL_tmul]
      change PiTensorProduct.map (fun i => (A i).toLinearMap)
        (PiTensorProduct.finConsEquiv ℂ (fun _ => H) (x₀ ⊗ₜ PiTensorProduct.tprod ℂ v)) =
        PiTensorProduct.finConsEquiv ℂ (fun _ => H) (A 0 x₀ ⊗ₜ B (PiTensorProduct.tprod ℂ v))
      rw [PiTensorProduct.finConsEquiv_tmul, PiTensorProduct.map_tprod]
      have hB : B (PiTensorProduct.tprod ℂ v) =
          PiTensorProduct.tprod ℂ (fun j => A j.succ (v j)) := by
        simp [B]
      rw [hB, PiTensorProduct.finConsEquiv_tmul]
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i <;> simp
    have hx : x = (finConsIsometry H n) ((finConsIsometry H n).symm x) :=
      ((finConsIsometry H n).apply_symm_apply x).symm
    have hmap : PiTensorProduct.map (fun i => (A i).toLinearMap) x =
        (finConsIsometry H n) (TensorProduct.mapL (A 0) B ((finConsIsometry H n).symm x)) := by
      conv_lhs => rw [hx]
      exact LinearMap.congr_fun hcomm ((finConsIsometry H n).symm x)
    rw [hmap, LinearIsometryEquiv.norm_map]
    have hB_norm : ‖B‖ ≤ ∏ j : Fin n, ‖A j.succ‖ :=
      LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) _
    calc ‖TensorProduct.mapL (A 0) B ((finConsIsometry H n).symm x)‖
        ≤ ‖TensorProduct.mapL (A 0) B‖ * ‖(finConsIsometry H n).symm x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖A 0‖ * ‖B‖) * ‖x‖ := by
          rw [LinearIsometryEquiv.norm_map]
          exact mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le _ _) (norm_nonneg _)
      _ ≤ (‖A 0‖ * ∏ j : Fin n, ‖A j.succ‖) * ‖x‖ := by
          gcongr
      _ = (∏ i : Fin (n + 1), ‖A i‖) * ‖x‖ := by
          rw [Fin.prod_univ_succ]

end PiTensorInner

/-! ### Completed `n`-fold Hilbert tensor power and pure-tensor calculus -/

/-- The completed $n$-fold Hilbert tensor power $\mathcal{H}^{\otimes n}$, defined as the uniform
metric completion of the algebraic `Fin n`-indexed tensor power $\bigotimes_{i=0}^{n-1} H$. -/
abbrev HilbertTensorPower (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) :
    Type _ :=
  Completion (⨂[ℂ] (_ : Fin n), H)

namespace HilbertTensorPower

section PureTensors

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- Completed pure tensor $\bigotimes_{i=0}^{n-1} v_i \in \mathcal{H}^{\otimes n}$. -/
noncomputable def tprod (v : Fin n → H) : HilbertTensorPower H n :=
  ((PiTensorProduct.tprod ℂ v : ⨂[ℂ] (_ : Fin n), H) : HilbertTensorPower H n)

/-- Definitional unfolding of `tprod v` as the completion embedding of
`PiTensorProduct.tprod ℂ v`. -/
theorem tprod_def (v : Fin n → H) :
    tprod v = ((PiTensorProduct.tprod ℂ v : ⨂[ℂ] (_ : Fin n), H) : HilbertTensorPower H n) := by
  rfl

/-- On completed pure tensors, the inner product is the product of the factor inner products. -/
@[simp, grind =] theorem inner_tprod (v w : Fin n → H) :
    inner ℂ (tprod v) (tprod w) = ∏ i, inner ℂ (v i) (w i) := by
  rw [tprod_def, tprod_def, Completion.inner_coe, piTensor_inner_tprod]

/-- The norm of a completed pure tensor is the product of the norms of its factors. -/
@[simp, grind =] theorem norm_tprod (v : Fin n → H) :
    ‖tprod v‖ = ∏ i, ‖v i‖ := by
  rw [tprod_def, Completion.norm_coe, piTensor_norm_tprod]

/-- If any factor of a completed pure tensor vanishes, the pure tensor is `0`. -/
theorem tprod_eq_zero_of_exists (v : Fin n → H) (i : Fin n) (hi : v i = 0) :
    tprod v = 0 := by
  rw [tprod_def, MultilinearMap.map_coord_zero _ i hi, Completion.coe_zero]

/-- Additivity of completed pure tensors in the `i`-th slot. -/
theorem tprod_update_add (v : Fin n → H) (i : Fin n) (x y : H) :
    tprod (Function.update v i (x + y)) =
      tprod (Function.update v i x) + tprod (Function.update v i y) := by
  rw [tprod_def, MultilinearMap.map_update_add, Completion.coe_add, ← tprod_def, ← tprod_def]

/-- Scalar homogeneity of completed pure tensors in the `i`-th slot. -/
theorem tprod_update_smul (v : Fin n → H) (i : Fin n) (c : ℂ) (x : H) :
    tprod (Function.update v i (c • x)) = c • tprod (Function.update v i x) := by
  rw [tprod_def, MultilinearMap.map_update_smul, Completion.coe_smul, ← tprod_def]
  rfl

variable (H) in
/-- Completed pure tensors as a continuous multilinear map
`(Fin n → H) [×n]→L[ℂ] HilbertTensorPower H n`. -/
noncomputable def tprodContinuousMultilinear (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => H) (HilbertTensorPower H n) :=
  ((Completion.toComplₗᵢ.toLinearMap).compMultilinearMap
    (PiTensorProduct.tprod ℂ (s := fun _ : Fin n => H))).mkContinuous 1 fun v => by
      simpa only [LinearMap.compMultilinearMap_apply, LinearIsometry.coe_toLinearMap,
        Completion.coe_toComplₗᵢ, one_mul, ← tprod_def] using (norm_tprod v).le

/-- Evaluation of `tprodContinuousMultilinear H n` at `v` is `tprod v`. -/
@[simp, grind =] theorem tprodContinuousMultilinear_apply (v : Fin n → H) :
    tprodContinuousMultilinear H n v = tprod v := by
  rfl

/-- The pure-tensor map `tprod : (Fin n → H) → HilbertTensorPower H n` is continuous. -/
@[fun_prop] theorem continuous_tprod : Continuous (tprod : (Fin n → H) → HilbertTensorPower H n) :=
  (tprodContinuousMultilinear H n).cont

/-- `HilbertTensorPower H n` is nontrivial whenever `H` is nontrivial. -/
scoped instance instNontrivial [Nontrivial H] (n : ℕ) :
    Nontrivial (HilbertTensorPower H n) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  refine ⟨⟨tprod (fun _ => x), 0, fun h => ?_⟩⟩
  have hnorm : ‖tprod (fun _ : Fin n => x)‖ = 0 := by rw [h, norm_zero]
  rw [norm_tprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_eq_zero_iff',
    norm_eq_zero] at hnorm
  exact hx hnorm.1

/-- The topological closure of the `ℂ`-linear span of completed pure tensors is `⊤`. -/
theorem topologicalClosure_span_tprod :
    (Submodule.span ℂ
      (Set.range (tprod : (Fin n → H) → HilbertTensorPower H n))).topologicalClosure = ⊤ := by
  let K : Submodule ℂ (HilbertTensorPower H n) :=
    (Submodule.span ℂ (Set.range (tprod : (Fin n → H) → HilbertTensorPower H n))).topologicalClosure
  rw [eq_top_iff]
  intro w _
  refine Completion.induction_on w (Submodule.isClosed_topologicalClosure _) fun t => ?_
  refine PiTensorProduct.induction_on' t (fun c v => ?_) fun a b ha hb => ?_
  · rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, Completion.coe_smul]
    exact K.smul_mem c (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, rfl⟩))
  · rw [Completion.coe_add]
    exact K.add_mem ha hb

/-- The `ℂ`-linear span of completed pure tensors is norm-dense in `HilbertTensorPower H n`. -/
theorem dense_span_tprod :
    Dense (Submodule.span ℂ (Set.range (tprod : (Fin n → H) → HilbertTensorPower H n)) :
      Set (HilbertTensorPower H n)) := by
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, topologicalClosure_span_tprod,
    Submodule.top_coe]

/-- Two continuous semilinear maps out of `HilbertTensorPower H n` into a Hausdorff topological
module coincide when they agree on all completed pure tensors. -/
theorem hom_ext {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : ℂ →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensorPower H n →SL[σ] M}
    (h : ∀ v : Fin n → H, f (tprod v) = g (tprod v)) : f = g := by
  ext w
  refine Completion.induction_on w (isClosed_eq f.continuous g.continuous) fun t => ?_
  refine PiTensorProduct.induction_on' t (fun c v => ?_) fun a b ha hb => ?_
  · rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, Completion.coe_smul, map_smulₛₗ, map_smulₛₗ]
    exact congrArg (σ c • ·) (h v)
  · rw [Completion.coe_add, map_add, map_add, ha, hb]

/-- Equivalence form of `hom_ext`. -/
theorem hom_ext_iff {𝕜₂ M : Type*} [Semiring 𝕜₂] {σ : ℂ →+* 𝕜₂}
    [AddCommMonoid M] [Module 𝕜₂ M] [TopologicalSpace M] [T2Space M]
    {f g : HilbertTensorPower H n →SL[σ] M} :
    f = g ↔ ∀ v : Fin n → H, f (tprod v) = g (tprod v) :=
  ⟨fun h _ => h ▸ rfl, hom_ext⟩

/-- Two semilinear isometric equivalences out of `HilbertTensorPower H n` coincide when they agree
on all completed pure tensors. -/
theorem isometryEquiv_ext {𝕜₂ M : Type*} [NormedField 𝕜₂]
    {σ₁₂ : ℂ →+* 𝕜₂} {σ₂₁ : 𝕜₂ →+* ℂ} [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    [NormedAddCommGroup M] [NormedSpace 𝕜₂ M] {e₁ e₂ : HilbertTensorPower H n ≃ₛₗᵢ[σ₁₂] M}
    (h : ∀ v : Fin n → H, e₁ (tprod v) = e₂ (tprod v)) : e₁ = e₂ := by
  have hc :
      e₁.toLinearIsometry.toContinuousLinearMap = e₂.toLinearIsometry.toContinuousLinearMap :=
    hom_ext h
  ext w
  exact DFunLike.congr_fun hc w

/-- Right inner-product extensionality against completed pure tensors in
`HilbertTensorPower H n`. -/
theorem ext_inner_tprod_right {u w : HilbertTensorPower H n}
    (h : ∀ v : Fin n → H, inner ℂ u (tprod v) = inner ℂ w (tprod v)) : u = w := by
  have hSL : innerSL ℂ u = innerSL ℂ w := hom_ext h
  exact ext_inner_right ℂ fun z => DFunLike.congr_fun hSL z

/-- Left inner-product extensionality against completed pure tensors in `HilbertTensorPower H n`. -/
theorem ext_inner_tprod_left {u w : HilbertTensorPower H n}
    (h : ∀ v : Fin n → H, inner ℂ (tprod v) u = inner ℂ (tprod v) w) : u = w :=
  ext_inner_tprod_right fun v => by
    simpa only [← inner_conj_symm u, ← inner_conj_symm w, starRingEnd_apply, star_inj] using h v

/-- Inner-product extensionality against completed pure tensors in `HilbertTensorPower H n`. -/
theorem ext_inner_tprod {u w : HilbertTensorPower H n}
    (h : ∀ v : Fin n → H, inner ℂ (tprod v) u = inner ℂ (tprod v) w) : u = w :=
  ext_inner_tprod_left h

end PureTensors

/-! ### Unitary permutation representation of `Equiv.Perm (Fin n)` -/

section PermAction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

private theorem piTensor_reindex_inner (σ : Equiv.Perm (Fin n)) (u w : ⨂[ℂ] (_ : Fin n), H) :
    inner ℂ (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ u)
      (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ w) = inner ℂ u w := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff c x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_left, inner_smul_left]
    congr 1
    induction w using PiTensorProduct.induction_on' with
    | tprodCoeff d y =>
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_right, inner_smul_right]
      congr 1
      simp only [PiTensorProduct.reindex_tprod, piTensor_inner_tprod]
      exact Equiv.prod_comp σ.symm (fun i => inner ℂ (x i) (y i))
    | add w₁ w₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]

private theorem piTensor_reindex_extend_norm (σ : Equiv.Perm (Fin n))
    (t : ⨂[ℂ] (_ : Fin n), H) :
    ‖(Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
        (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ t)‖ =
      ‖(Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap t‖ := by
  simp only [LinearIsometry.coe_toLinearMap, Completion.toComplₗᵢ.norm_map]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), piTensor_reindex_inner σ t t]

/-- Linear isometric equivalence permuting the tensor factors of `HilbertTensorPower H n`
according to `σ : Equiv.Perm (Fin n)`, sending `tprod v` to `tprod (v ∘ σ.symm)`. -/
noncomputable def reindexEquiv (σ : Equiv.Perm (Fin n)) :
    HilbertTensorPower H n ≃ₗᵢ[ℂ] HilbertTensorPower H n :=
  (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ).extendOfIsometry
    (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    Completion.denseRange_coe Completion.denseRange_coe fun t => by
      exact piTensor_reindex_extend_norm σ t

/-- Definitional unfolding of `reindexEquiv σ`. -/
theorem reindexEquiv_def (σ : Equiv.Perm (Fin n)) :
    reindexEquiv (H := H) σ =
      (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ).extendOfIsometry
        (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
        Completion.denseRange_coe Completion.denseRange_coe fun t => by
          exact piTensor_reindex_extend_norm σ t := by
  rfl

/-- Action of `reindexEquiv σ` on completed pure tensors: `tprod v ↦ tprod (v ∘ σ.symm)`. -/
@[simp, grind =] theorem reindexEquiv_tprod (σ : Equiv.Perm (Fin n)) (v : Fin n → H) :
    reindexEquiv σ (tprod v) = tprod (v ∘ σ.symm) := by
  have h := LinearEquiv.extendOfIsometry_eq
    (PiTensorProduct.reindex ℂ (fun _ : Fin n => H) σ)
    (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    Completion.denseRange_coe Completion.denseRange_coe
    (fun t => by exact piTensor_reindex_extend_norm σ t)
    (PiTensorProduct.tprod ℂ v)
  rw [reindexEquiv_def, tprod_def, tprod_def]
  exact h.trans (congrArg ((↑) : (⨂[ℂ] (_ : Fin n), H) → HilbertTensorPower H n)
    (PiTensorProduct.reindex_tprod σ v))

/-- The inverse of `reindexEquiv σ` is `reindexEquiv σ.symm`. -/
@[simp, grind =] theorem reindexEquiv_symm (σ : Equiv.Perm (Fin n)) :
    (reindexEquiv (H := H) σ).symm = reindexEquiv σ.symm :=
  isometryEquiv_ext fun v => by
    apply (reindexEquiv σ).injective
    simp only [LinearIsometryEquiv.apply_symm_apply, reindexEquiv_tprod]
    congr 1
    ext i
    simp

/-- `reindexEquiv 1` is the identity isometric equivalence. -/
@[simp, grind =] theorem reindexEquiv_one :
    reindexEquiv (H := H) (1 : Equiv.Perm (Fin n)) = .refl ℂ (HilbertTensorPower H n) :=
  isometryEquiv_ext fun v => by
    rw [reindexEquiv_tprod]
    rfl

/-- Composition law `reindexEquiv (σ * τ) = (reindexEquiv τ).trans (reindexEquiv σ)`. -/
theorem reindexEquiv_mul (σ τ : Equiv.Perm (Fin n)) :
    reindexEquiv (H := H) (σ * τ) = (reindexEquiv τ).trans (reindexEquiv σ) :=
  isometryEquiv_ext fun v => by
    simp only [reindexEquiv_tprod, LinearIsometryEquiv.trans_apply]
    rfl

variable (H n) in
/-- Unitary representation of the symmetric group `Equiv.Perm (Fin n)` on `HilbertTensorPower H n`
permuting tensor factors. -/
noncomputable def permRep :
    Equiv.Perm (Fin n) →* unitary (HilbertTensorPower H n →L[ℂ] HilbertTensorPower H n) where
  toFun σ := Unitary.linearIsometryEquiv.symm (reindexEquiv σ)
  map_one' := by
    apply Unitary.linearIsometryEquiv.injective
    rw [MulEquiv.apply_symm_apply, map_one, reindexEquiv_one]
    rfl
  map_mul' σ τ := by
    apply Unitary.linearIsometryEquiv.injective
    ext x
    simp [reindexEquiv_mul]

/-- Definitional unfolding of `(permRep H n σ).1` as the continuous linear map of
`reindexEquiv σ`. -/
@[grind =] theorem permRep_coe_apply (σ : Equiv.Perm (Fin n)) :
    (permRep H n σ : HilbertTensorPower H n →L[ℂ] HilbertTensorPower H n) =
      (reindexEquiv (H := H) σ).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Action of `(permRep H n σ).1` on completed pure tensors. -/
@[simp, grind =] theorem permRep_tprod (σ : Equiv.Perm (Fin n)) (v : Fin n → H) :
    (permRep H n σ).1 (tprod v) = tprod (v ∘ σ.symm) :=
  reindexEquiv_tprod σ v

/-- `star` of `(permRep H n σ).1` equals `(permRep H n σ.symm).1`. -/
@[simp, grind =] theorem star_permRep_coe (σ : Equiv.Perm (Fin n)) :
    star (permRep H n σ).1 = (permRep H n σ.symm).1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, permRep_coe_apply, permRep_coe_apply]
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  have h := (reindexEquiv (H := H) σ).inner_map_map (reindexEquiv (H := H) σ.symm u) w
  rw [← reindexEquiv_symm (H := H) σ, LinearIsometryEquiv.apply_symm_apply,
    reindexEquiv_symm (H := H) σ] at h
  exact h

/-- Adjoint of `(permRep H n σ).1` equals `(permRep H n σ.symm).1`. -/
@[simp, grind =] theorem adjoint_permRep_coe (σ : Equiv.Perm (Fin n)) :
    (permRep H n σ).1.adjoint = (permRep H n σ.symm).1 := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_permRep_coe σ

end PermAction

/-! ### Tensor products of bounded operators and permutation conjugation -/

section OpProd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

/-- Tensor product $\bigotimes_{i=0}^{n-1} A_i$ of bounded linear operators $A_i \in B(H)$ acting
on the completed $n$-fold Hilbert tensor power `HilbertTensorPower H n`. -/
noncomputable def opProd (A : Fin n → (H →L[ℂ] H)) :
    HilbertTensorPower H n →L[ℂ] HilbertTensorPower H n :=
  ((PiTensorProduct.map (fun i => (A i).toLinearMap)).mkContinuous
    (∏ i, ‖A i‖) fun x => by exact piTensor_map_norm_le n A x).completion

/-- Definitional unfolding of `opProd A`. -/
theorem opProd_def (A : Fin n → (H →L[ℂ] H)) :
    opProd A = ((PiTensorProduct.map (fun i => (A i).toLinearMap)).mkContinuous
      (∏ i, ‖A i‖) fun x => by exact piTensor_map_norm_le n A x).completion := by
  rfl

/-- Evaluation of `opProd A` on a completed pure tensor `tprod v`. -/
@[simp, grind =] theorem opProd_tprod (A : Fin n → (H →L[ℂ] H)) (v : Fin n → H) :
    opProd A (tprod v) = tprod (fun i => A i (v i)) := by
  rw [opProd_def, tprod_def, ContinuousLinearMap.completion_apply_coe]
  exact congrArg ((↑) : (⨂[ℂ] (_ : Fin n), H) → HilbertTensorPower H n)
    (PiTensorProduct.map_tprod (fun i => (A i).toLinearMap) v)

/-- Submultiplicative operator-norm bound
$\|\bigotimes_{i=0}^{n-1} A_i\| \le \prod_{i=0}^{n-1} \|A_i\|$. -/
theorem norm_opProd_le (A : Fin n → (H →L[ℂ] H)) :
    ‖opProd A‖ ≤ ∏ i, ‖A i‖ := by
  rw [opProd_def, ContinuousLinearMap.norm_completion]
  exact LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) _

/-- Tensor product of identity operators is the identity operator `1`. -/
@[simp, grind =] theorem opProd_one :
    opProd (fun _ : Fin n => (1 : H →L[ℂ] H)) = 1 :=
  hom_ext fun v => by simp

/-- Composition functoriality of `opProd`:
`opProd (fun i => A i ∘L B i) = opProd A ∘L opProd B`. -/
theorem opProd_comp (A B : Fin n → (H →L[ℂ] H)) :
    opProd (fun i => A i ∘L B i) = opProd A ∘L opProd B :=
  hom_ext fun v => by simp

/-- Multiplicative form of `opProd_comp` for endomorphisms. -/
theorem opProd_mul (A B : Fin n → (H →L[ℂ] H)) :
    opProd (A * B) = opProd A * opProd B :=
  opProd_comp A B

/-- If any factor operator vanishes, `opProd A = 0`. -/
theorem opProd_zero_of_exists (A : Fin n → (H →L[ℂ] H)) (i : Fin n) (hi : A i = 0) :
    opProd A = 0 :=
  hom_ext fun v => by
    rw [opProd_tprod]
    exact tprod_eq_zero_of_exists _ i (by simp [hi])

/-- Additivity of `opProd` in the `i`-th operator slot. -/
theorem opProd_update_add (A : Fin n → (H →L[ℂ] H)) (i : Fin n) (T₁ T₂ : H →L[ℂ] H) :
    opProd (Function.update A i (T₁ + T₂)) =
      opProd (Function.update A i T₁) + opProd (Function.update A i T₂) :=
  hom_ext fun v => by
    rw [add_apply]
    simp only [opProd_tprod]
    have h1 : (fun j => Function.update A i (T₁ + T₂) j (v j)) =
        Function.update (fun j => A j (v j)) i (T₁ (v i) + T₂ (v i)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j => Function.update A i T₁ j (v j)) =
        Function.update (fun j => A j (v j)) i (T₁ (v i)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h3 : (fun j => Function.update A i T₂ j (v j)) =
        Function.update (fun j => A j (v j)) i (T₂ (v i)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h1, h2, h3, tprod_update_add]

/-- Scalar homogeneity of `opProd` in the `i`-th operator slot. -/
theorem opProd_update_smul (A : Fin n → (H →L[ℂ] H)) (i : Fin n) (c : ℂ) (T : H →L[ℂ] H) :
    opProd (Function.update A i (c • T)) = c • opProd (Function.update A i T) :=
  hom_ext fun v => by
    rw [smul_apply]
    simp only [opProd_tprod]
    have h1 : (fun j => Function.update A i (c • T) j (v j)) =
        Function.update (fun j => A j (v j)) i (c • T (v i)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    have h2 : (fun j => Function.update A i T j (v j)) =
        Function.update (fun j => A j (v j)) i (T (v i)) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h1, h2, tprod_update_smul]

/-- Involution (`star`) compatibility of `opProd` on a complex Hilbert space. -/
@[simp, grind =] theorem star_opProd [CompleteSpace H] (A : Fin n → (H →L[ℂ] H)) :
    star (opProd A) = opProd (fun i => star (A i)) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine hom_ext fun v => ext_inner_tprod_right fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [opProd_tprod, inner_tprod, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

/-- Hilbert-space adjoint compatibility of `opProd` on a complex Hilbert space. -/
@[simp, grind =] theorem adjoint_opProd [CompleteSpace H] (A : Fin n → (H →L[ℂ] H)) :
    (opProd A).adjoint = opProd (fun i => (A i).adjoint) := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_opProd A

/-- Tensor product of self-adjoint operators is self-adjoint. -/
theorem isSelfAdjoint_opProd [CompleteSpace H] {A : Fin n → (H →L[ℂ] H)}
    (hA : ∀ i, IsSelfAdjoint (A i)) : IsSelfAdjoint (opProd A) := by
  rw [IsSelfAdjoint, star_opProd]
  congr 1
  exact funext fun i => (hA i).star_eq

/-- Tensor product of orthogonal projections (`IsStarProjection`) is an orthogonal projection. -/
theorem isStarProjection_opProd [CompleteSpace H] {A : Fin n → (H →L[ℂ] H)}
    (hA : ∀ i, IsStarProjection (A i)) : IsStarProjection (opProd A) := by
  refine ⟨?_, isSelfAdjoint_opProd fun i => (hA i).isSelfAdjoint⟩
  rw [IsIdempotentElem, ← opProd_mul]
  congr 1
  exact funext fun i => (hA i).isIdempotentElem.eq

/-- Tensor product of positive operators (`0 ≤ A i`) is positive (`0 ≤ opProd A`). -/
theorem opProd_nonneg [CompleteSpace H] {A : Fin n → (H →L[ℂ] H)} (hA : ∀ i, 0 ≤ A i) :
    0 ≤ opProd A := by
  let B : Fin n → (H →L[ℂ] H) := fun i => CFC.sqrt (A i)
  have hB : star (opProd B) * opProd B = opProd A := by
    rw [star_opProd, ← opProd_mul]
    congr 1
    refine funext fun i => ?_
    simp only [Pi.mul_apply, B, (CFC.sqrt_nonneg (A i)).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self (A i) (hA i)
  rw [← hB]
  exact star_mul_self_nonneg (opProd B)

/-- `ContinuousLinearMap.IsPositive` form of `opProd_nonneg`. -/
theorem isPositive_opProd [CompleteSpace H] {A : Fin n → (H →L[ℂ] H)}
    (hA : ∀ i, (A i).IsPositive) : (opProd A).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp
    (opProd_nonneg fun i => ContinuousLinearMap.nonneg_iff_isPositive.mpr (hA i))

/-- Conjugation of `opProd A` by the unitary permutation representation `permRep H n σ` permutes
the operator factors according to `i ↦ A (σ.symm i)`. -/
theorem conj_permRep_opProd (σ : Equiv.Perm (Fin n)) (A : Fin n → (H →L[ℂ] H)) :
    (permRep H n σ).1 ∘L opProd A ∘L star (permRep H n σ).1 =
      opProd (fun i => A (σ.symm i)) := by
  refine hom_ext fun v => ?_
  simp only [ContinuousLinearMap.comp_apply, star_permRep_coe, permRep_tprod, opProd_tprod]
  congr 1
  ext i
  simp

end OpProd

/-! ### Base-case identifications and recursive factor-splitting equivalences -/

section Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem piTensor_isEmpty_inner (u v : ⨂[ℂ] (_ : Fin 0), H) :
    inner ℂ (PiTensorProduct.isEmptyEquiv (Fin 0) u)
      (PiTensorProduct.isEmptyEquiv (Fin 0) v) = inner ℂ u v := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff c x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_left,
      piTensor_inner_smul_left]
    congr 1
    induction v using PiTensorProduct.induction_on' with
    | tprodCoeff d y =>
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_right,
        piTensorInner_smul_right]
      simp
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, piTensorInner_add_right, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, piTensor_inner_add_left, ih₁, ih₂]

variable (H) in
/-- Canonical linear isometric equivalence `HilbertTensorPower H 0 ≃ₗᵢ[ℂ] ℂ`. -/
noncomputable def zeroEquiv : HilbertTensorPower H 0 ≃ₗᵢ[ℂ] ℂ :=
  (PiTensorProduct.isEmptyEquiv (Fin 0) (s := fun _ => H)).extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe denseRange_id fun t => by
      rw [LinearMap.id_apply, LinearIsometry.coe_toLinearMap, Completion.toComplₗᵢ.norm_map t,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), piTensor_isEmpty_inner t t]

/-- Action of `zeroEquiv H` on completed pure tensors `tprod v` (`v : Fin 0 → H`). -/
@[simp, grind =] theorem zeroEquiv_tprod (v : Fin 0 → H) :
    zeroEquiv H (tprod v) = 1 :=
  (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (PiTensorProduct.tprod ℂ v)).trans
    (PiTensorProduct.isEmptyEquiv_apply_tprod (Fin 0) v)

/-- Evaluation of `(zeroEquiv H).symm` at `c : ℂ` is `c • tprod Fin.elim0`. -/
@[simp, grind =] theorem zeroEquiv_symm_apply (c : ℂ) :
    (zeroEquiv H).symm c = c • tprod Fin.elim0 := by
  apply (zeroEquiv H).injective
  rw [LinearIsometryEquiv.apply_symm_apply, map_smul, zeroEquiv_tprod, smul_eq_mul, mul_one]

private theorem piTensor_subsingleton_inner (u v : ⨂[ℂ] (_ : Fin 1), H) :
    inner ℂ (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => H) 0 u)
      (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => H) 0 v) =
      inner ℂ u v := by
  induction u using PiTensorProduct.induction_on' with
  | tprodCoeff c x =>
    rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_left,
      piTensor_inner_smul_left]
    congr 1
    induction v using PiTensorProduct.induction_on' with
    | tprodCoeff d y =>
      rw [PiTensorProduct.tprodCoeff_eq_smul_tprod, map_smul, inner_smul_right,
        piTensorInner_smul_right]
      simp
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, piTensorInner_add_right, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [map_add, inner_add_left, piTensor_inner_add_left, ih₁, ih₂]

variable (H) in
/-- Canonical linear isometric equivalence `HilbertTensorPower H 1 ≃ₗᵢ[ℂ] H` when `H` is
complete. -/
noncomputable def oneEquiv [CompleteSpace H] : HilbertTensorPower H 1 ≃ₗᵢ[ℂ] H :=
  (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => H) 0).extendOfIsometry
    Completion.toComplₗᵢ.toLinearMap LinearMap.id
    Completion.denseRange_coe denseRange_id fun t => by
      rw [LinearMap.id_apply, LinearIsometry.coe_toLinearMap, Completion.toComplₗᵢ.norm_map t,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), piTensor_subsingleton_inner t t]

/-- Action of `oneEquiv H` on completed pure tensors `tprod v` (`v : Fin 1 → H`). -/
@[simp, grind =] theorem oneEquiv_tprod [CompleteSpace H] (v : Fin 1 → H) :
    oneEquiv H (tprod v) = v 0 :=
  (LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (PiTensorProduct.tprod ℂ v)).trans
    (PiTensorProduct.subsingletonEquiv_apply_tprod 0 v)

/-- Evaluation of `(oneEquiv H).symm` at `x : H` is `tprod (fun _ => x)`. -/
@[simp, grind =] theorem oneEquiv_symm_apply [CompleteSpace H] (x : H) :
    (oneEquiv H).symm x = tprod (fun _ => x) := by
  apply (oneEquiv H).injective
  simp

private theorem piTensor_finCons_extend_norm (n : ℕ) (t : H ⊗[ℂ] (⨂[ℂ] (_ : Fin n), H)) :
    ‖(Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
        (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H) t)‖ =
      ‖((Completion.toComplₗᵢ (𝕜 := ℂ)).comp
        (TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H)
          (Completion.toComplₗᵢ (𝕜 := ℂ)))).toLinearMap t‖ := by
  simp only [LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), piTensor_finCons_inner t t]

/-- Recursive head-splitting linear isometric equivalence
`HilbertTensor ℂ H (HilbertTensorPower H n) ≃ₗᵢ[ℂ] HilbertTensorPower H (n + 1)`
sending `HilbertTensor.tmul ℂ x (tprod v)` to `tprod (Fin.cons x v)`. -/
noncomputable def succEquiv (n : ℕ) :
    HilbertTensor ℂ H (HilbertTensorPower H n) ≃ₗᵢ[ℂ] HilbertTensorPower H (n + 1) :=
  (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H)).extendOfIsometry
    ((Completion.toComplₗᵢ (𝕜 := ℂ)).comp
      (TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H)
        (Completion.toComplₗᵢ (𝕜 := ℂ)))).toLinearMap
    (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    (HilbertTensor.denseRange_mapIsometry denseRange_id Completion.denseRange_coe)
    Completion.denseRange_coe fun t => by
      exact piTensor_finCons_extend_norm n t

/-- Definitional unfolding of `succEquiv n`. -/
theorem succEquiv_def (n : ℕ) :
    succEquiv (H := H) n =
      (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H)).extendOfIsometry
        ((Completion.toComplₗᵢ (𝕜 := ℂ)).comp
          (TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H)
            (Completion.toComplₗᵢ (𝕜 := ℂ)))).toLinearMap
        (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
        (HilbertTensor.denseRange_mapIsometry denseRange_id Completion.denseRange_coe)
        Completion.denseRange_coe fun t => by
          exact piTensor_finCons_extend_norm n t := by
  rfl

/-- Action of `succEquiv n` on pure tensors: `tmul ℂ x (tprod v) ↦ tprod (Fin.cons x v)`. -/
@[simp, grind =] theorem succEquiv_tmul (n : ℕ) (x : H) (v : Fin n → H) :
    succEquiv n (HilbertTensor.tmul ℂ x (tprod v)) = tprod (Fin.cons x v) := by
  have h := LinearEquiv.extendOfIsometry_eq
    (PiTensorProduct.finConsEquiv ℂ (fun _ : Fin (n + 1) => H))
    ((Completion.toComplₗᵢ (𝕜 := ℂ)).comp
      (TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H)
        (Completion.toComplₗᵢ (𝕜 := ℂ)))).toLinearMap
    (Completion.toComplₗᵢ (𝕜 := ℂ)).toLinearMap
    (HilbertTensor.denseRange_mapIsometry denseRange_id Completion.denseRange_coe)
    Completion.denseRange_coe (fun t => by exact piTensor_finCons_extend_norm n t)
    (x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ v)
  rw [succEquiv_def, HilbertTensor.tmul_def, tprod_def, tprod_def]
  exact h.trans (congrArg ((↑) : (⨂[ℂ] (_ : Fin (n + 1)), H) → HilbertTensorPower H (n + 1))
    (PiTensorProduct.finConsEquiv_tmul ℂ (fun _ => H) x v))

/-- Action of `(succEquiv n).symm` on pure tensors:
`tprod w ↦ tmul ℂ (w 0) (tprod (Fin.tail w))`. -/
@[simp, grind =] theorem succEquiv_symm_tprod (n : ℕ) (w : Fin (n + 1) → H) :
    (succEquiv n).symm (tprod w) = HilbertTensor.tmul ℂ (w 0) (tprod (Fin.tail w)) := by
  apply (succEquiv n).injective
  simp

/-- Recursive last-factor splitting linear isometric equivalence
`HilbertTensor ℂ (HilbertTensorPower H n) H ≃ₗᵢ[ℂ] HilbertTensorPower H (n + 1)`
sending `HilbertTensor.tmul ℂ (tprod v) x` to `tprod (Fin.snoc v x)`. -/
noncomputable def initLastEquiv (n : ℕ) :
    HilbertTensor ℂ (HilbertTensorPower H n) H ≃ₗᵢ[ℂ] HilbertTensorPower H (n + 1) :=
  (HilbertTensor.commIsometry ℂ (HilbertTensorPower H n) H).trans
    ((succEquiv n).trans (reindexEquiv (finRotate (n + 1)).symm))

/-- Definitional unfolding of `initLastEquiv n`. -/
theorem initLastEquiv_def (n : ℕ) :
    initLastEquiv (H := H) n =
      (HilbertTensor.commIsometry ℂ (HilbertTensorPower H n) H).trans
        ((succEquiv n).trans (reindexEquiv (finRotate (n + 1)).symm)) := by
  rfl

/-- Action of `initLastEquiv n` on pure tensors: `tmul ℂ (tprod v) x ↦ tprod (Fin.snoc v x)`. -/
@[simp, grind =] theorem initLastEquiv_tmul (n : ℕ) (v : Fin n → H) (x : H) :
    initLastEquiv n (HilbertTensor.tmul ℂ (tprod v) x) = tprod (Fin.snoc v x) := by
  rw [initLastEquiv_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    HilbertTensor.commIsometry_tmul, succEquiv_tmul, reindexEquiv_tprod, Equiv.symm_symm]
  congr 1
  exact (Fin.snoc_eq_cons_rotate v x).symm

/-- Action of `(initLastEquiv n).symm` on pure tensors:
`tprod w ↦ tmul ℂ (tprod (Fin.init w)) (w (Fin.last n))`. -/
@[simp, grind =] theorem initLastEquiv_symm_tprod (n : ℕ) (w : Fin (n + 1) → H) :
    (initLastEquiv n).symm (tprod w) =
      HilbertTensor.tmul ℂ (tprod (Fin.init w)) (w (Fin.last n)) := by
  apply (initLastEquiv n).injective
  simp

/-- Conjugating `opProd A` by `succEquiv n` splits off the initial factor `A 0` from
`opProd (Fin.tail A)`. -/
theorem succEquiv_conj_opProd (n : ℕ) (A : Fin (n + 1) → (H →L[ℂ] H)) :
    (succEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      opProd A ∘L
      (succEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (A 0) (opProd (Fin.tail A)) := by
  refine HilbertTensor.hom_ext fun x u => ?_
  have hinner :
      ((succEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L opProd A ∘L
        (succEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap)
        ∘L HilbertTensor.tmulRight ℂ x =
      HilbertTensor.mapL (A 0) (opProd (Fin.tail A)) ∘L HilbertTensor.tmulRight ℂ x := by
    refine hom_ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      succEquiv_tmul, opProd_tprod, succEquiv_symm_tprod, Fin.cons_zero, Fin.cons_succ,
      HilbertTensor.mapL_tmul, Fin.tail_def]
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply] using
    DFunLike.congr_fun hinner u

/-- Conjugating `opProd A` by `initLastEquiv n` splits off `opProd (Fin.init A)` from the last
factor `A (Fin.last n)`. -/
theorem initLastEquiv_conj_opProd (n : ℕ) (A : Fin (n + 1) → (H →L[ℂ] H)) :
    (initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      opProd A ∘L
      (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (opProd (Fin.init A)) (A (Fin.last n)) := by
  refine HilbertTensor.hom_ext fun u x => ?_
  have hinner :
      ((initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L opProd A ∘L
        (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap)
        ∘L HilbertTensor.tmulLeft ℂ x =
      HilbertTensor.mapL (opProd (Fin.init A)) (A (Fin.last n)) ∘L HilbertTensor.tmulLeft ℂ x := by
    refine hom_ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      initLastEquiv_tmul, opProd_tprod, initLastEquiv_symm_tprod, Fin.snoc_last,
      HilbertTensor.mapL_tmul]
    congr 2
    ext i
    simp [Fin.init_def]
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply] using
    DFunLike.congr_fun hinner u

/-- Specialization of `initLastEquiv_conj_opProd` to `Fin.snoc B T`. -/
theorem initLastEquiv_conj_opProd_snoc (n : ℕ) (B : Fin n → (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    (initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      opProd (Fin.snoc B T) ∘L
      (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (opProd B) T := by
  simpa using initLastEquiv_conj_opProd n (Fin.snoc B T)

/-- Canonical group embedding `Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))` acting on the
first `n` coordinates via `Fin.castSuccEmb` and fixing `Fin.last n`. -/
noncomputable def permCastSuccHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb

private theorem permCastSuccHom_apply_castSucc (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permCastSuccHom n σ (Fin.castSucc i) = Fin.castSucc (σ i) :=
  Equiv.Perm.viaEmbedding_apply σ Fin.castSuccEmb i

private theorem permCastSuccHom_apply_last (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permCastSuccHom n σ (Fin.last n) = Fin.last n := by
  refine Equiv.Perm.viaEmbedding_apply_of_notMem σ Fin.castSuccEmb (Fin.last n) ?_
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

/-- The range of `permCastSuccHom n` equals the stabilizer of `Fin.last n` in
`Equiv.Perm (Fin (n + 1))`. -/
theorem permCastSucc_stabilizer (n : ℕ) :
    (permCastSuccHom n).range = MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n) := by
  ext τ
  rw [MonoidHom.mem_range, MulAction.mem_stabilizer_iff]
  change (∃ σ, permCastSuccHom n σ = τ) ↔ τ (Fin.last n) = Fin.last n
  refine ⟨fun ⟨σ, hσ⟩ => hσ ▸ permCastSuccHom_apply_last n σ, fun hτ => ?_⟩
  have hcast : ∀ i : Fin n, τ (Fin.castSucc i) ≠ Fin.last n := by
    intro i hi
    exact Fin.castSucc_ne_last i (τ.injective (hi.trans hτ.symm))
  let f : Fin n → Fin n := fun i => (τ (Fin.castSucc i)).castLT (Fin.val_lt_last (hcast i))
  have hf_cast : ∀ i : Fin n, Fin.castSucc (f i) = τ (Fin.castSucc i) := fun i =>
    Fin.castSucc_castLT _ _
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.castSucc_injective
    apply τ.injective
    rw [← hf_cast i, ← hf_cast j, hij]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, ?_⟩
  ext j
  refine Fin.lastCases ?_ ?_ j
  · rw [permCastSuccHom_apply_last, hτ]
  · intro i
    rw [permCastSuccHom_apply_castSucc]
    dsimp only [σ, Equiv.ofBijective_apply]
    exact congrArg Fin.val (hf_cast i)

/-- Group isomorphism between `Equiv.Perm (Fin n)` and the stabilizer of `Fin.last n` in
`Equiv.Perm (Fin (n + 1))`. -/
noncomputable def permCastSuccEquivStabilizer (n : ℕ) :
    Equiv.Perm (Fin n) ≃* MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n) :=
  (MonoidHom.ofInjective (Equiv.Perm.viaEmbeddingHom_injective Fin.castSuccEmb)).trans
    (MulEquiv.subgroupCongr (permCastSucc_stabilizer n))

/-- Conjugating `(permRep H (n + 1) (permCastSuccHom n σ)).1` by `initLastEquiv n` yields
`HilbertTensor.mapL (permRep H n σ).1 1`. -/
theorem initLastEquiv_conj_permRep_castSucc (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (permRep H (n + 1) (permCastSuccHom n σ)).1 ∘L
      (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (permRep H n σ).1 (1 : H →L[ℂ] H) := by
  refine HilbertTensor.hom_ext fun u x => ?_
  have hinner :
      ((initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (permRep H (n + 1) (permCastSuccHom n σ)).1 ∘L
        (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap)
        ∘L HilbertTensor.tmulLeft ℂ x =
      HilbertTensor.mapL (permRep H n σ).1 (1 : H →L[ℂ] H) ∘L HilbertTensor.tmulLeft ℂ x := by
    refine hom_ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      initLastEquiv_tmul, permRep_tprod, initLastEquiv_symm_tprod, HilbertTensor.mapL_tmul,
      one_apply_eq_self]
    have hsymm : (permCastSuccHom n σ).symm = permCastSuccHom n σ.symm :=
      (map_inv (permCastSuccHom n) σ).symm
    have hsnoc : Fin.snoc v x ∘ (permCastSuccHom n σ).symm = Fin.snoc (v ∘ σ.symm) x := by
      ext j
      refine Fin.lastCases ?_ ?_ j
      · simp [hsymm, permCastSuccHom_apply_last]
      · intro i
        simp [hsymm, permCastSuccHom_apply_castSucc]
    rw [hsnoc, Fin.init_snoc, Fin.snoc_last]
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulLeft_apply] using
    DFunLike.congr_fun hinner u

/-- Conjugating `(permRep H (n + 1) τ.1).1` for any `τ` in the stabilizer of `Fin.last n` by
`initLastEquiv n` yields
`HilbertTensor.mapL (permRep H n ((permCastSuccEquivStabilizer n).symm τ)).1 1`. -/
theorem initLastEquiv_conj_permRep_stabilizer (n : ℕ)
    (τ : MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)) :
    (initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (permRep H (n + 1) τ.1).1 ∘L
      (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (permRep H n ((permCastSuccEquivStabilizer n).symm τ)).1
      (1 : H →L[ℂ] H) := by
  have hτ : τ.1 = permCastSuccHom n ((permCastSuccEquivStabilizer n).symm τ) := by
    have h := congrArg Subtype.val
      ((permCastSuccEquivStabilizer n).apply_symm_apply τ)
    exact h.symm
  rw [hτ]
  exact initLastEquiv_conj_permRep_castSucc n ((permCastSuccEquivStabilizer n).symm τ)

/-- Conjugating `(permRep H (n + 1) τ).1` for any `τ : Equiv.Perm (Fin (n + 1))` fixing
`Fin.last n` by `initLastEquiv n`. -/
theorem initLastEquiv_conj_permRep_of_fix_last (n : ℕ)
    (τ : Equiv.Perm (Fin (n + 1))) (hτ : τ (Fin.last n) = Fin.last n) :
    (initLastEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (permRep H (n + 1) τ).1 ∘L
      (initLastEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (permRep H n ((permCastSuccEquivStabilizer n).symm ⟨τ, hτ⟩)).1
      (1 : H →L[ℂ] H) :=
  initLastEquiv_conj_permRep_stabilizer n ⟨τ, hτ⟩

/-- Conjugating `(permRep H (n + 1) (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ)).1` by
`succEquiv n` yields `HilbertTensor.mapL 1 (permRep H n σ).1`. -/
theorem succEquiv_conj_permRep_succ (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (succEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (permRep H (n + 1) (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ)).1 ∘L
      (succEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap =
    HilbertTensor.mapL (1 : H →L[ℂ] H) (permRep H n σ).1 := by
  refine HilbertTensor.hom_ext fun x u => ?_
  have hinner :
      ((succEquiv (H := H) n).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (permRep H (n + 1) (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ)).1 ∘L
        (succEquiv (H := H) n).toLinearIsometry.toContinuousLinearMap)
        ∘L HilbertTensor.tmulRight ℂ x =
      HilbertTensor.mapL (1 : H →L[ℂ] H) (permRep H n σ).1 ∘L HilbertTensor.tmulRight ℂ x := by
    refine hom_ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      succEquiv_tmul, permRep_tprod, succEquiv_symm_tprod, HilbertTensor.mapL_tmul,
      one_apply_eq_self]
    have hsymm : (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ).symm =
        Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ.symm :=
      (map_inv (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n)) σ).symm
    have h0 : (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ.symm) 0 = 0 := by
      refine Equiv.Perm.viaEmbedding_apply_of_notMem σ.symm (Fin.succEmb n) 0 ?_
      rintro ⟨i, hi⟩
      exact Fin.succ_ne_zero i hi
    have hcons : @Fin.cons n (fun _ => H) x v ∘
        (Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ).symm =
        @Fin.cons n (fun _ => H) x (v ∘ σ.symm) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · simp [hsymm, h0]
      · intro i
        change (@Fin.cons n (fun _ => H) x v)
          ((Equiv.Perm.viaEmbeddingHom (Fin.succEmb n) σ).symm (Fin.succEmb n i)) = v (σ.symm i)
        rw [hsymm, Equiv.Perm.viaEmbeddingHom_apply, Equiv.Perm.viaEmbedding_apply]
        simp
    rw [hcons, Fin.cons_zero, Fin.tail_cons]
  simpa only [ContinuousLinearMap.comp_apply, HilbertTensor.tmulRight_apply] using
    DFunLike.congr_fun hinner u

end Splitting

end HilbertTensorPower

end Papers.arxiv_2302_05354
