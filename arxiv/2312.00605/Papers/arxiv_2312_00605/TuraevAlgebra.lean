module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v4),
   https://arxiv.org/abs/2312.00605v4, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.BundleVerlinde
public import PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Coalgebra.IsFrobenius

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Section 3: Global Equivariant Closed TQFT and Turaev Algebras

Formalization of Section 3 (`sec:global`) of Gabriel Wong's *"Edge modes, extended TQFT, and
measurement based quantum computation"* (`arXiv:2312.00605v4`) under standard Lean axioms:
1. **Sec. 3.1**: $\mathbb{Z}_n$ matter-field commutative Frobenius algebra on
   `AddMonoidAlgebra ℂ (ZMod n)`, pairing/copairing, adjoint, and $n=2$ vs. $n\ge 3$ comul.
2. **Sec. 3.2**: Closed $G$-equivariant TQFT as a Turaev algebra (`twistedMonoidAlgebra`,
   `innerDefectAct`, `CrossedGroupAlgebra`, discrete torsion, equivariant pairing/copairing).
3. **Sec. 3.3**: Single-qubit gate simulation on `TauCeti.KleinFour`, `turaevEquivMatrix`,
   unitary normalization, rotated flux basis, active-passive Born equivalence, and no-go.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped TensorProduct Matrix InnerProductSpace

/-! ### Section 3.1: Ordinary Closed TQFT and $\mathbb{Z}_n$ Matter Field -/

section MatterFieldTQFT
open AddMonoidAlgebra PaperLib

/-- Coherent basis ket $|q\rangle$ in `AddMonoidAlgebra ℂ (ZMod n)`. -/
@[expose] noncomputable def matterKet (n : ℕ) (q : ZMod n) : AddMonoidAlgebra ℂ (ZMod n) :=
  single q 1

theorem matterKet_def (n : ℕ) (q : ZMod n) : matterKet n q = single q (1 : ℂ) := rfl
@[simp] theorem matterKet_zero (n : ℕ) : matterKet n 0 = 1 := rfl
@[simp] theorem matterKet_mul_matterKet (n : ℕ) (q r : ZMod n) :
    matterKet n q * matterKet n r = matterKet n (q + r) := by simp [matterKet_def]
theorem matter_mul_comm (n : ℕ) (x y : AddMonoidAlgebra ℂ (ZMod n)) : x * y = y * x :=
  mul_comm x y

/-- Pair-of-pants multiplication $\mu$ on the $\mathbb{Z}_n$ matter field. -/
@[expose] noncomputable def matterMul (n : ℕ) :
    AddMonoidAlgebra ℂ (ZMod n) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ]
      AddMonoidAlgebra ℂ (ZMod n) := LinearMap.mul' ℂ _

@[simp] theorem matterMul_tmul (n : ℕ) (x y : AddMonoidAlgebra ℂ (ZMod n)) :
    matterMul n (x ⊗ₜ[ℂ] y) = x * y := rfl

/-- Unit map $\eta(1) = |0\rangle$ of the $\mathbb{Z}_n$ matter field. -/
@[expose] noncomputable def matterUnit (n : ℕ) : ℂ →ₗ[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  Algebra.linearMap ℂ _

@[simp] theorem matterUnit_one (n : ℕ) : matterUnit n 1 = matterKet n 0 := by
  simp [matterUnit, matterKet_def]

theorem matter_unit_mul (n : ℕ) (x : AddMonoidAlgebra ℂ (ZMod n)) :
    matterMul n (matterUnit n 1 ⊗ₜ[ℂ] x) = x := by simp

/-- Matter-field phase operator $e^{i\phi}|q\rangle = e^{2\pi i q / n}|q\rangle$. -/
@[expose, nolint unusedArguments] noncomputable def matterPhaseOp (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  (AddMonoidAlgebra.basis (ZMod n) ℂ).constr ℂ fun q ↦
    Complex.exp (2 * Real.pi * Complex.I * (q.val : ℂ) / (n : ℂ)) • matterKet n q

@[simp] theorem matterPhaseOp_matterKet (n : ℕ) [NeZero n] (q : ZMod n) :
    matterPhaseOp n (matterKet n q) =
      Complex.exp (2 * Real.pi * Complex.I * (q.val : ℂ) / (n : ℂ)) • matterKet n q := by
  conv_lhs =>
    rw [matterPhaseOp, matterKet_def, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- Counit $\epsilon = \langle 0|$ extracting the neutral coefficient. -/
@[expose] noncomputable def matterCounit (n : ℕ) : AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] ℂ :=
  (Finsupp.lapply (0 : ZMod n)).comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem matterCounit_def (n : ℕ) (x : AddMonoidAlgebra ℂ (ZMod n)) :
    matterCounit n x = x.coeff 0 := rfl

@[simp] theorem matterCounit_matterKet (n : ℕ) (q : ZMod n) :
    matterCounit n (matterKet n q) = if q = 0 then 1 else 0 := by
  classical rw [matterCounit_def, matterKet_def, coeff_single]; simp [Finsupp.single_apply]

/-- Frobenius comultiplication $\delta_{\mathrm{Frob}}(|q\rangle) =
\sum_r |q - r\rangle \otimes |r\rangle$. -/
@[expose] noncomputable def matterComul (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ]
      AddMonoidAlgebra ℂ (ZMod n) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  (AddMonoidAlgebra.basis (ZMod n) ℂ).constr ℂ fun q ↦
    ∑ r : ZMod n, matterKet n (q - r) ⊗ₜ[ℂ] matterKet n r

@[simp] theorem matterComul_matterKet (n : ℕ) [NeZero n] (q : ZMod n) :
    matterComul n (matterKet n q) = ∑ r : ZMod n, matterKet n (q - r) ⊗ₜ[ℂ] matterKet n r := by
  conv_lhs =>
    rw [matterComul, matterKet_def, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- Coalgebra structure on `AddMonoidAlgebra ℂ (ZMod n)`. -/
@[expose, instance_reducible] noncomputable def znMatterCoalgebra (n : ℕ) [NeZero n] :
    Coalgebra ℂ (AddMonoidAlgebra ℂ (ZMod n)) where
  comul := matterComul n
  counit := matterCounit n
  coassoc := (AddMonoidAlgebra.basis (ZMod n) ℂ).ext fun q ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AddMonoidAlgebra.basis_apply,
      ← matterKet_def, matterComul_matterKet, map_sum, LinearMap.rTensor_tmul,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      TensorProduct.tmul_sum]
    rw [Finset.sum_sigma' (s := Finset.univ) (t := fun _ ↦ Finset.univ)]
    conv_rhs => rw [Finset.sum_sigma' (s := Finset.univ) (t := fun _ ↦ Finset.univ)]
    refine Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun ⟨a, b⟩ _ ⟨c, d⟩ _ h ↦ by
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        obtain ⟨h1, rfl⟩ := h; obtain rfl := add_left_cancel h1; rfl)
      (fun b _ ↦ ⟨⟨b.2, b.1 - b.2⟩, Finset.mem_univ _,
        Sigma.ext (by ring) (by simp)⟩)
      (fun _ _ ↦ by simp [sub_add_eq_sub_sub])
  rTensor_counit_comp_comul := (AddMonoidAlgebra.basis (ZMod n) ℂ).ext fun q ↦ by
    simp only [LinearMap.comp_apply, AddMonoidAlgebra.basis_apply, ← matterKet_def,
      matterComul_matterKet, map_sum, LinearMap.rTensor_tmul, matterCounit_matterKet,
      TensorProduct.mk_apply]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hr; simp [sub_ne_zero.mpr hr.symm]
    · simp
  lTensor_counit_comp_comul := (AddMonoidAlgebra.basis (ZMod n) ℂ).ext fun q ↦ by
    simp only [LinearMap.comp_apply, AddMonoidAlgebra.basis_apply, ← matterKet_def,
      matterComul_matterKet, map_sum, LinearMap.lTensor_tmul, matterCounit_matterKet,
      LinearMap.flip_apply, TensorProduct.mk_apply]
    rw [Finset.sum_eq_single 0] <;> simp +contextual

theorem znMatter_isFrobenius (n : ℕ) [NeZero n] :
    let := (znMatterCoalgebra n).toCoalgebraStruct
    Coalgebra.IsFrobenius ℂ (AddMonoidAlgebra ℂ (ZMod n)) := by
  let := (znMatterCoalgebra n).toCoalgebraStruct
  have hcomul : CoalgebraStruct.comul (R := ℂ) (A := AddMonoidAlgebra ℂ (ZMod n)) =
      matterComul n := rfl
  have hl : Coalgebra.IsFrobenius.left ℂ (AddMonoidAlgebra ℂ (ZMod n)) =
      matterComul n ∘ₗ matterMul n := by
    refine (AddMonoidAlgebra.basis (ZMod n) ℂ).tensorProduct
      (AddMonoidAlgebra.basis (ZMod n) ℂ) |>.ext fun ⟨q, p⟩ ↦ ?_
    simp only [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, ← matterKet_def,
      Coalgebra.IsFrobenius.left_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.rTensor_tmul, hcomul, matterComul_matterKet, TensorProduct.sum_tmul, map_sum,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, matterMul_tmul,
      matterKet_mul_matterKet]
    refine Fintype.sum_equiv (Equiv.addRight p) _ _ fun r ↦ ?_
    simp [add_sub_add_right_eq_sub]
  have hr : Coalgebra.IsFrobenius.right ℂ (AddMonoidAlgebra ℂ (ZMod n)) =
      matterComul n ∘ₗ matterMul n := by
    refine (AddMonoidAlgebra.basis (ZMod n) ℂ).tensorProduct
      (AddMonoidAlgebra.basis (ZMod n) ℂ) |>.ext fun ⟨q, p⟩ ↦ ?_
    simp only [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply, ← matterKet_def,
      Coalgebra.IsFrobenius.right_def, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.lTensor_tmul, hcomul, matterComul_matterKet, TensorProduct.tmul_sum, map_sum,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      matterMul_tmul, matterKet_mul_matterKet]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← add_sub_assoc]
  exact ⟨hl.trans hr.symm⟩

/-- Extended Frobenius algebra realization of the $\mathbb{Z}_n$ matter field. -/
@[expose] noncomputable def znMatterExtendedFrobenius (n : ℕ) [NeZero n] :
    ExtendedFrobeniusAlgebra ℂ (AddMonoidAlgebra ℂ (ZMod n)) (ZMod n) where
  counit := matterCounit n
  leftBasis q := matterKet n q
  rightBasis q := matterKet n (-q)
  involution := AlgHom.id ℂ _
  mobius := (Real.sqrt n : ℂ) • 1
  dual_basis a := by
    rw [← (AddMonoidAlgebra.basis (ZMod n) ℂ).sum_repr a]
    simp only [AddMonoidAlgebra.basis_apply, ← matterKet_def, Finset.sum_mul, map_sum,
      LinearMap.map_smul_of_tower, smul_mul_assoc, matterKet_mul_matterKet,
      matterCounit_matterKet, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single (-q)]
    · simp
    · intro r _ hr; simp [show q + r ≠ 0 from fun h ↦ hr (eq_neg_of_add_eq_zero_right h)]
    · simp
  involution_involutive _ := rfl
  counit_involution _ := rfl
  involution_mobius_mul _ := rfl
  mobius_sq := by
    have hsum : ∑ q : ZMod n, matterKet n q * matterKet n (-q) = ∑ _q : ZMod n, (1 : _) :=
      Finset.sum_congr rfl fun q _ ↦ by
        rw [matterKet_mul_matterKet, add_neg_cancel, matterKet_zero]
    simp only [AlgHom.coe_id, id_eq]
    rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_pow, one_pow]
    congr 1
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

theorem isSymmetricFrobeniusFunctional_matterCounit (n : ℕ) [NeZero n] :
    (matterCounit n).IsSymmetricFrobeniusFunctional :=
  (znMatterExtendedFrobenius n).isSymmetricFrobeniusFunctional_counit

/-- Frobenius pairing $\eta_{\mathrm{Frob}} = \epsilon \circ \mu$. -/
@[expose] noncomputable def matterFrobPair (n : ℕ) :
    AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ (AddMonoidAlgebra ℂ (ZMod n))).compr₂ (matterCounit n)

@[simp] theorem matterFrobPair_apply (n : ℕ) (x y : AddMonoidAlgebra ℂ (ZMod n)) :
    matterFrobPair n x y = matterCounit n (x * y) := rfl
theorem matterFrobPair_matterKet (n : ℕ) (q r : ZMod n) :
    matterFrobPair n (matterKet n q) (matterKet n r) = if q + r = 0 then 1 else 0 := by simp

/-- Frobenius copairing $\delta_{\mathrm{Frob}}(|0\rangle) =
\sum_r |-r\rangle \otimes |r\rangle$. -/
@[expose] noncomputable def matterFrobCopair (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  ∑ r : ZMod n, matterKet n (-r) ⊗ₜ[ℂ] matterKet n r

theorem matterFrobCopair_eq_comul_zero (n : ℕ) [NeZero n] :
    matterFrobCopair n = matterComul n (matterKet n 0) := by
  rw [matterComul_matterKet]; simp [matterFrobCopair]

theorem matterFrob_snake (n : ℕ) [NeZero n] (x : AddMonoidAlgebra ℂ (ZMod n)) :
    ∑ r : ZMod n, matterFrobPair n x (matterKet n (-r)) • matterKet n r = x := by
  simpa using (Equiv.sum_comp (Equiv.neg (ZMod n))
    (fun r ↦ matterFrobPair n x (matterKet n r) • matterKet n (-r))).trans
    ((znMatterExtendedFrobenius n).dual_basis x)

/-- Orthonormal coherent-state pairing $\langle q | r \rangle = \delta_{q, r}$. -/
@[expose, nolint unusedArguments] noncomputable def matterInnerPair (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ] ℂ :=
  (AddMonoidAlgebra.basis (ZMod n) ℂ).constr ℂ fun q ↦
    (AddMonoidAlgebra.basis (ZMod n) ℂ).constr ℂ fun r ↦ if q = r then 1 else 0

@[simp] theorem matterInnerPair_matterKet (n : ℕ) [NeZero n] (q r : ZMod n) :
    matterInnerPair n (matterKet n q) (matterKet n r) = if q = r then 1 else 0 := by
  rw [matterInnerPair, matterKet_def, matterKet_def, ← AddMonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- Copairing $\sum_{r \in \mathbb{Z}_n} |r\rangle \otimes |r\rangle$. -/
@[expose] noncomputable def matterCopair (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  ∑ r : ZMod n, matterKet n r ⊗ₜ[ℂ] matterKet n r

theorem matterInner_snake (n : ℕ) [NeZero n] (x : AddMonoidAlgebra ℂ (ZMod n)) :
    ∑ r : ZMod n, matterInnerPair n x (matterKet n r) • matterKet n r = x := by
  rw [← (AddMonoidAlgebra.basis (ZMod n) ℂ).sum_repr x]
  simp only [AddMonoidAlgebra.basis_apply, ← matterKet_def, map_sum,
    LinearMap.map_smul_of_tower, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    matterInnerPair_matterKet, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ ↦ by
    rw [Finset.sum_eq_single q] <;> simp +contextual [eq_comm]

/-- Antilinear adjoint $|r\rangle \mapsto \langle r|$. -/
@[expose] noncomputable def matterAdjoint (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) →ₛₗ[starRingEnd ℂ]
      Module.Dual ℂ (AddMonoidAlgebra ℂ (ZMod n)) where
  toFun x := ∑ r : ZMod n, starRingEnd ℂ (x.coeff r) • matterInnerPair n (matterKet n r)
  map_add' x y := by ext z; simp [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by ext z; simp [map_mul, mul_smul, Finset.smul_sum]

@[simp] theorem matterAdjoint_matterKet (n : ℕ) [NeZero n] (r q : ZMod n) :
    matterAdjoint n (matterKet n r) (matterKet n q) = if r = q then 1 else 0 := by
  classical
  simp only [matterAdjoint, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, matterKet_def, coeff_single]
  rw [Finset.sum_eq_single r]
  · simp [← matterKet_def]
  · intro s _ hs; simp [hs.symm]
  · simp

/-- Naive Eq. (612) comultiplication $\delta_{\mathrm{raw}}(|q\rangle) =
\sum_r |q+r\rangle \otimes |r\rangle$. -/
@[expose] noncomputable def naiveMatterComul (n : ℕ) [NeZero n] :
    AddMonoidAlgebra ℂ (ZMod n) →ₗ[ℂ]
      AddMonoidAlgebra ℂ (ZMod n) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod n) :=
  (AddMonoidAlgebra.basis (ZMod n) ℂ).constr ℂ fun q ↦
    ∑ r : ZMod n, matterKet n (q + r) ⊗ₜ[ℂ] matterKet n r

@[simp] theorem naiveMatterComul_matterKet (n : ℕ) [NeZero n] (q : ZMod n) :
    naiveMatterComul n (matterKet n q) =
      ∑ r : ZMod n, matterKet n (q + r) ⊗ₜ[ℂ] matterKet n r := by
  conv_lhs =>
    rw [naiveMatterComul, matterKet_def, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

theorem naiveMatterComul_eq_matterComul_two : naiveMatterComul 2 = matterComul 2 := by
  refine (AddMonoidAlgebra.basis (ZMod 2) ℂ).ext fun q ↦ ?_
  simp only [AddMonoidAlgebra.basis_apply, ← matterKet_def, naiveMatterComul_matterKet,
    matterComul_matterKet]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [show q + r = q - r by fin_cases q <;> fin_cases r <;> decide]

theorem naiveMatterComul_three_fails_counit_and_frobenius :
    (matterCounit 3).rTensor (AddMonoidAlgebra ℂ (ZMod 3)) (naiveMatterComul 3 (matterKet 3 1)) ≠
        1 ⊗ₜ[ℂ] matterKet 3 1 ∧
      (LinearMap.lTensor (AddMonoidAlgebra ℂ (ZMod 3)) (matterMul 3) ∘ₗ
          (TensorProduct.assoc ℂ _ _ _).toLinearMap ∘ₗ
            (naiveMatterComul 3).rTensor (AddMonoidAlgebra ℂ (ZMod 3)))
          (matterKet 3 0 ⊗ₜ[ℂ] matterKet 3 1) ≠
        naiveMatterComul 3 (matterMul 3 (matterKet 3 0 ⊗ₜ[ℂ] matterKet 3 1)) := by
  have huniv3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  constructor
  · intro h
    have he := congrArg (fun t ↦ (TensorProduct.lid ℂ _ t).coeff 1) h
    simp only [LinearMap.rTensor_tmul, naiveMatterComul_matterKet, map_sum,
      matterCounit_matterKet, TensorProduct.lid_tmul] at he
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at he
    simp [matterKet_def, coeff_single, show (1 : ZMod 3) + 1 ≠ 0 by decide,
      show (1 : ZMod 3) + 2 = 0 by decide, show (2 : ZMod 3) ≠ 1 by decide] at he
  · intro h
    let proj : AddMonoidAlgebra ℂ (ZMod 3) ⊗[ℂ] AddMonoidAlgebra ℂ (ZMod 3) →ₗ[ℂ] ℂ :=
      TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b ↦ a.coeff 0 * b.coeff 1)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [mul_left_comm]))
    have he := congrArg proj h
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, naiveMatterComul_matterKet, map_sum,
      TensorProduct.sum_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, matterMul_tmul, matterKet_mul_matterKet, zero_add] at he
    rw [huniv3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at he
    have h0 : (1 : ZMod 3) + 1 = 0 := by
      simpa [proj, matterKet_def, coeff_single, Finsupp.single_apply,
        show (2 : ZMod 3) ≠ 0 by decide] using he
    exact absurd h0 (by decide)

end MatterFieldTQFT

/-! ### Section 3.2: Closed $G$-Equivariant TQFT as a Turaev Algebra -/

section EquivariantTuraevAlgebra
open TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

private lemma coeff_sum {K G ι : Type*} [CommSemiring K] [Monoid G] (b : G → G → Kˣ)
    [IsFactorSet b] (s : Finset ι) (f : ι → twistedMonoidAlgebra K G b) (g : G) :
    coeff (∑ i ∈ s, f i) g = ∑ i ∈ s, coeff (f i) g := by
  classical induction s using Finset.induction_on <;> simp [*, coeff_zero, coeff_add]

section GeneralFactorSet
variable {K G : Type*} [CommRing K] [Group G] (b : G → G → Kˣ) [IsFactorSet b]

/-- Cap basis state $|V_g\rangle = \mathrm{of}\, g$ in `TauCeti.twistedMonoidAlgebra K G b`. -/
@[expose] noncomputable def capKet (g : G) : twistedMonoidAlgebra K G b := of g
theorem capKet_def (g : G) : capKet b g = of g := rfl
@[simp] theorem capKet_one : capKet b (1 : G) = 1 := of_one
@[simp] theorem capKet_mul (g₁ g₂ : G) :
    capKet b g₁ * capKet b g₂ = (b g₁ g₂ : K) • capKet b (g₁ * g₂) := of_mul_of g₁ g₂
theorem turaev_iSup_sectorGrade : ⨆ g : G, sectorGrade K G b g = ⊤ := iSup_sectorGrade K G b

/-- Inner-conjugation Wilson-line defect action $\alpha_h(x) = |V_h\rangle x |V_h\rangle^{-1}$
for arbitrary factor sets `b`. -/
@[expose] noncomputable def innerDefectAct :
    G →* (twistedMonoidAlgebra K G b →ₐ[K] twistedMonoidAlgebra K G b) where
  toFun h :=
    { toFun x := of h * x * dualOf b h
      map_one' := by rw [mul_one, of_mul_dualOf_self]
      map_mul' x y := by
        calc of h * (x * y) * dualOf b h
            = of h * x * 1 * y * dualOf b h := by
              rw [← mul_one (of h * x)]; simp only [mul_assoc, one_mul]
          _ = of h * x * (dualOf b h * of h) * y * dualOf b h := by rw [dualOf_mul_of_self]
          _ = (of h * x * dualOf b h) * (of h * y * dualOf b h) := by simp only [mul_assoc]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' x y := by rw [mul_add, add_mul]
      commutes' r := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
          of_mul_dualOf_self] }
  map_one' := AlgHom.ext fun x ↦ by
    have hd : dualOf b (1 : G) = 1 := by simp [dualOf_def, IsFactorSet.one_left (α := b)]
    simp [of_one, hd]
  map_mul' h₁ h₂ := AlgHom.ext fun x ↦ by
    have hprod : (of h₁ * of h₂) * (dualOf b h₂ * dualOf b h₁) =
        (1 : twistedMonoidAlgebra K G b) := by
      rw [mul_assoc (of h₁) (of h₂), ← mul_assoc (of h₂), of_mul_dualOf_self, one_mul,
        of_mul_dualOf_self]
    have hinv : dualOf b h₂ * dualOf b h₁ = (((b h₁ h₂)⁻¹ : Kˣ) : K) • dualOf b (h₁ * h₂) := by
      calc dualOf b h₂ * dualOf b h₁
          = dualOf b (h₁ * h₂) * (of (h₁ * h₂) * (dualOf b h₂ * dualOf b h₁)) := by
              rw [← mul_assoc, dualOf_mul_of_self, one_mul]
        _ = dualOf b (h₁ * h₂) * ((((b h₁ h₂)⁻¹ : Kˣ) : K) •
              ((of h₁ * of h₂) * (dualOf b h₂ * dualOf b h₁))) := by
              rw [of_mul_of, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
        _ = (((b h₁ h₂)⁻¹ : Kˣ) : K) • dualOf b (h₁ * h₂) := by
              rw [hprod, mul_smul_comm, mul_one]
    have hsl : (((b h₁ h₂ : Kˣ) : K) • of (h₁ * h₂)) = of h₁ * of h₂ := (of_mul_of h₁ h₂).symm
    calc of (h₁ * h₂) * x * dualOf b (h₁ * h₂)
        = (((b h₁ h₂ : Kˣ) : K) * (((b h₁ h₂)⁻¹ : Kˣ) : K)) •
            (of (h₁ * h₂) * x * dualOf b (h₁ * h₂)) := by rw [Units.mul_inv, one_smul]
      _ = (((b h₁ h₂ : Kˣ) : K) • of (h₁ * h₂)) * x *
            ((((b h₁ h₂)⁻¹ : Kˣ) : K) • dualOf b (h₁ * h₂)) := by
            rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (of h₁ * of h₂) * x * (dualOf b h₂ * dualOf b h₁) := by rw [hsl, hinv]
      _ = of h₁ * (of h₂ * x * dualOf b h₂) * dualOf b h₁ := by simp only [mul_assoc]

theorem innerDefectAct_apply (h : G) (x : twistedMonoidAlgebra K G b) :
    innerDefectAct b h x = of h * x * dualOf b h := rfl

theorem innerDefectAct_of (h g : G) :
    innerDefectAct b h (capKet b g) =
      ((b h g * (b (h * g * h⁻¹) h)⁻¹ : Kˣ) : K) • capKet b (h * g * h⁻¹) := by
  have hrel : (of (h * g * h⁻¹) : twistedMonoidAlgebra K G b) * of h =
      (b (h * g * h⁻¹) h : K) • of (h * g) := by
    rw [of_mul_of, inv_mul_cancel_right]
  have hdual : (of (h * g) : twistedMonoidAlgebra K G b) * dualOf b h =
      (((b (h * g * h⁻¹) h)⁻¹ : Kˣ) : K) • of (h * g * h⁻¹) := by
    calc (of (h * g) : twistedMonoidAlgebra K G b) * dualOf b h
        = (((b (h * g * h⁻¹) h)⁻¹ : Kˣ) : K) • ((of (h * g * h⁻¹) * of h) * dualOf b h) := by
            rw [hrel, smul_mul_assoc, smul_smul, Units.inv_mul, one_smul]
      _ = (((b (h * g * h⁻¹) h)⁻¹ : Kˣ) : K) • of (h * g * h⁻¹) := by
            rw [mul_assoc (of (h * g * h⁻¹)), of_mul_dualOf_self, mul_one]
  rw [innerDefectAct_apply, capKet_def, capKet_def, of_mul_of, smul_mul_assoc, hdual, smul_smul,
    ← Units.val_mul, mul_comm (b _ _)]

/-- Crossed $G$-algebra structure on `TauCeti.twistedMonoidAlgebra K G b`. -/
@[expose] noncomputable def turaevCrossedAlgebra :
    CrossedGroupAlgebra G K (twistedMonoidAlgebra K G b) where
  grade := sectorGrade K G b
  eta := crossedEta K G b
  act := innerDefectAct b
  one_mem' := CrossedGroupAlgebra.IsMulGradedSubmodule.one_mem
  mul_mem' := CrossedGroupAlgebra.IsMulGradedSubmodule.mul_mem
  eta_ortho' := CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_ortho (grade := sectorGrade K G b)
  eta_symm' := CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_symm (grade := sectorGrade K G b)
  eta_mul_assoc' :=
    CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_mul_assoc (grade := sectorGrade K G b)
  act_mem' g h _ hx := by
    rcases (mem_sectorGrade_iff g _).mp hx with ⟨c, rfl⟩
    rw [map_smul, ← capKet_def, innerDefectAct_of, capKet_def, smul_smul]
    exact smul_of_mem_sectorGrade _ _
  eta_act' h x y := by
    have hxy : innerDefectAct b h x * innerDefectAct b h y = of h * (x * y) * dualOf b h := by
      rw [← map_mul, innerDefectAct_apply]
    rw [CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul
        (sectorGrade K G b) (crossedEta K G b), hxy,
      ← CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul
        (sectorGrade K G b) (crossedEta K G b),
      CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_symm (grade := sectorGrade K G b),
      ← CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_mul_assoc (grade := sectorGrade K G b),
      dualOf_mul_of_self,
      CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul
        (sectorGrade K G b) (crossedEta K G b), one_mul]
    exact (CrossedGroupAlgebra.IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul
      (sectorGrade K G b) (crossedEta K G b) x y).symm
  act_self' g {x} hx := by
    rcases (mem_sectorGrade_iff g x).mp hx with ⟨c, rfl⟩
    rw [map_smul, innerDefectAct_apply, mul_assoc, of_mul_dualOf_self, mul_one]
  twisted_comm' g h {x y} hx hy := by
    rcases (mem_sectorGrade_iff h y).mp hy with ⟨d, rfl⟩
    rw [innerDefectAct_apply, mul_smul_comm, mul_assoc, mul_assoc, dualOf_mul_of_self, mul_one,
      smul_mul_assoc]

theorem innerDefectAct_eq_conjAct [groupCohomology.IsNormalizedCrossedCocycle b] (h : G) :
    innerDefectAct b h = conjAct K G b h := by
  refine algHom_ext fun g ↦ ?_
  rw [← capKet_def, innerDefectAct_of]; simp_rw [capKet_def]
  rw [conjAct_of, groupCohomology.IsCrossedCommTwoCochain.crossed_comm (θ := b) g h,
    mul_inv_cancel, Units.val_one, one_smul]

/-- Discrete torsion $\epsilon(g_1, g_2) = b(g_2, g_1) b(g_1, g_2)^{-1}$ (Eq. 691). -/
@[expose] def discreteTorsion (g₁ g₂ : G) : K := (skewPairing b g₂ g₁ : K)
omit [Group G] [IsFactorSet b] in
theorem discreteTorsion_def (g₁ g₂ : G) :
    discreteTorsion b g₁ g₂ = ((b g₂ g₁ * (b g₁ g₂)⁻¹ : Kˣ) : K) := by
  rw [discreteTorsion, skewPairing_def]

theorem capKet_mul_of_commute {g₁ g₂ : G} (hcomm : Commute g₁ g₂) :
    capKet b g₁ * capKet b g₂ = (skewPairing b g₁ g₂ : K) • (capKet b g₂ * capKet b g₁) := by
  rw [capKet_mul, capKet_mul, hcomm.eq, smul_smul, ← Units.val_mul, skewPairing_def, mul_assoc,
    inv_mul_cancel, mul_one]

theorem discreteTorsion_smul_capKet_mul {g₁ g₂ : G} (hcomm : Commute g₁ g₂) :
    discreteTorsion b g₁ g₂ • (capKet b g₁ * capKet b g₂) = capKet b g₂ * capKet b g₁ := by
  simpa [discreteTorsion] using (capKet_mul_of_commute b hcomm.symm).symm

theorem capKet_mul_eq_discreteTorsion {g₁ g₂ : G} (hcomm : Commute g₁ g₂)
    (hsq : skewPairing b g₂ g₁ ^ 2 = 1) :
    capKet b g₁ * capKet b g₂ = discreteTorsion b g₁ g₂ • (capKet b g₂ * capKet b g₁) := by
  have hinv : skewPairing b g₁ g₂ = skewPairing b g₂ g₁ := by
    rw [skewPairing_swap b g₂ g₁, inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq)]
  rw [capKet_mul_of_commute b hcomm, hinv, discreteTorsion]

/-- Linear combination $|\alpha\rangle = \sum_g \alpha_g |V_g\rangle$. -/
@[expose] noncomputable def turaevLinearComb [Fintype G] (α : G → K) :
    twistedMonoidAlgebra K G b := ∑ g : G, α g • capKet b g

omit [IsFactorSet b] in
theorem toAlgHom_turaevLinearComb_mul [Fintype G] {W : Type*} [AddCommMonoid W] [Module K W]
    {V : G → (W ≃ₗ[K] W)} (hV : IsProjectiveRep V b) (α β : G → K) :
    let := hV.isFactorSet
    hV.toAlgHom (turaevLinearComb b α * turaevLinearComb b β) =
      (∑ g : G, α g • (V g : Module.End K W)) * (∑ h : G, β h • (V h : Module.End K W)) := by
  let := hV.isFactorSet; dsimp only; rw [map_mul]
  congr 1 <;> simp [turaevLinearComb, capKet_def, map_sum, map_smul]

/-- Unweighted equivariant pairing $\mathrm{Pair}_G(|V_g\rangle, |V_h\rangle) =
\delta_{g, h^{-1}}$. -/
@[expose] noncomputable def equivariantPair [DecidableEq G] :
    twistedMonoidAlgebra K G b →ₗ[K] twistedMonoidAlgebra K G b →ₗ[K] K :=
  (basis K G b).constr K fun g ↦ (basis K G b).constr K fun h ↦ if g * h = 1 then 1 else 0

@[simp] theorem equivariantPair_capKet [DecidableEq G] (g h : G) :
    equivariantPair b (capKet b g) (capKet b h) = if g * h = 1 then 1 else 0 := by
  rw [equivariantPair, capKet_def, capKet_def, ← basis_apply, Module.Basis.constr_basis,
    ← basis_apply, Module.Basis.constr_basis]

/-- Equivariant copairing $\mathrm{Copair}_G = \sum_g |V_g\rangle \otimes
|V_{g^{-1}}\rangle$. -/
@[expose] noncomputable def equivariantCopair [Fintype G] :
    twistedMonoidAlgebra K G b ⊗[K] twistedMonoidAlgebra K G b :=
  ∑ g : G, capKet b g ⊗ₜ[K] capKet b g⁻¹

theorem equivariant_snake [Fintype G] [DecidableEq G] (x : twistedMonoidAlgebra K G b) :
    ∑ g : G, equivariantPair b x (capKet b g) • capKet b g⁻¹ = x := by
  rw [← (basis K G b).sum_repr x]
  simp only [basis_apply, ← capKet_def, map_sum, LinearMap.map_smul_of_tower, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, equivariantPair_capKet, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [Finset.sum_eq_single g⁻¹]
    · simp
    · intro h _ hh; simp [show g * h ≠ 1 from fun heq ↦ hh (eq_inv_of_mul_eq_one_right heq)]
    · simp

/-- Dual Frobenius copairing $\sum_g |V_g\rangle \otimes |V_g^*\rangle$ for `crossedEta`. -/
@[expose] noncomputable def dualCopair [Fintype G] :
    twistedMonoidAlgebra K G b ⊗[K] twistedMonoidAlgebra K G b :=
  ∑ g : G, capKet b g ⊗ₜ[K] dualOf b g

theorem crossedEta_snake [Fintype G] (x : twistedMonoidAlgebra K G b) :
    ∑ g : G, crossedEta K G b x (capKet b g) • dualOf b g = x := by
  classical
  rw [← (basis K G b).sum_repr x]
  simp only [basis_apply, map_sum, LinearMap.map_smul_of_tower, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single g⁻¹]
  · rw [capKet_def, crossedEta_apply, of_mul_of, mul_inv_cancel, of_one, coeff_smul,
      coeff_one_self, mul_one, dualOf_def, inv_inv, smul_smul, mul_assoc, ← Units.val_mul,
      ← IsFactorSet.apply_inv_eq_inv_apply b g, mul_inv_cancel, Units.val_one, mul_one]
  · intro h _ hh
    have hne : g * h ≠ 1 := fun heq ↦ hh (eq_inv_of_mul_eq_one_right heq)
    rw [capKet_def, crossedEta_apply, of_mul_of, coeff_smul, coeff_of_ne hne, mul_zero, mul_zero,
      zero_smul]
  · simp

end GeneralFactorSet

section AbelianDefectSpecialization
variable {K G : Type*} [CommRing K] [CommGroup G] (b : G → G → Kˣ) [IsFactorSet b]

theorem conjAct_eq_id_of_commGroup [groupCohomology.IsNormalizedCrossedCocycle b] (h : G) :
    conjAct K G b h = AlgHom.id K _ :=
  algHom_ext fun g ↦ by rw [AlgHom.id_apply, conjAct_of_of_isCrossedComm, mul_inv_cancel_comm]

theorem innerDefectAct_of_commGroup (h g : G) :
    innerDefectAct b h (capKet b g) = (skewPairing b h g : K) • capKet b g := by
  rw [innerDefectAct_of, mul_inv_cancel_comm, ← skewPairing_def]

end AbelianDefectSpecialization
end EquivariantTuraevAlgebra

/-! ### Section 3.3: Simulating a Single-Qubit Gate with Fluxes (`KleinFour`) -/

section SingleQubitFluxSimulation
open TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra QuantumInformation

/-- Projective Pauli matrices $V_{(s_1, s_2)} = X^{s_1} Z^{s_2} \in M_2(\mathbb{C})$ (Eq. 713). -/
@[expose] noncomputable def pauliBasisMat (g : KleinFour) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if g.toAdd.1 = 1 then pauliXMatC else 1) * (if g.toAdd.2 = 1 then pauliZMatC else 1)

theorem pauliBasisMat_def (g : KleinFour) : pauliBasisMat g =
    (if g.toAdd.1 = 1 then pauliXMatC else 1) * (if g.toAdd.2 = 1 then pauliZMatC else 1) := rfl
@[simp] theorem pauliBasisMat_one : pauliBasisMat 1 = 1 := by simp [pauliBasisMat_def]
@[simp] theorem pauliBasisMat_X : pauliBasisMat (Multiplicative.ofAdd (1, 0)) = pauliXMatC := by
  simp [pauliBasisMat_def]
@[simp] theorem pauliBasisMat_Z : pauliBasisMat (Multiplicative.ofAdd (0, 1)) = pauliZMatC := by
  simp [pauliBasisMat_def]
@[simp] theorem pauliBasisMat_XZ :
    pauliBasisMat (Multiplicative.ofAdd (1, 1)) = pauliXMatC * pauliZMatC := by
  simp [pauliBasisMat_def]

theorem pauliBasisMat_XZ_eq_neg_I_smul_Y :
    pauliBasisMat (Multiplicative.ofAdd (1, 1)) = (-Complex.I) • pauliYMat := by
  rw [pauliBasisMat_XZ]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma zmod2_cases {P : ZMod 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ x : ZMod 2, P x
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma kleinFour_cases {P : KleinFour → Prop}
    (h00 : P 1) (h10 : P (Multiplicative.ofAdd (1, 0)))
    (h01 : P (Multiplicative.ofAdd (0, 1))) (h11 : P (Multiplicative.ofAdd (1, 1))) :
    ∀ g : KleinFour, P g := fun g ↦ by
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  induction a using zmod2_cases <;> induction b using zmod2_cases <;> assumption

private lemma sum_kleinFour {M : Type*} [AddCommMonoid M] (f : KleinFour → M) :
    ∑ g : KleinFour, f g = f 1 + f (Multiplicative.ofAdd (1, 0)) +
      f (Multiplicative.ofAdd (0, 1)) + f (Multiplicative.ofAdd (1, 1)) := by
  have h : (Finset.univ : Finset KleinFour) =
      {1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
        Multiplicative.ofAdd (1, 1)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]

/-- Coordinate equivalence `(Fin 2 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ)` for `turaevEquivMatrix`. -/
@[expose] def finTwoToProd : (Fin 2 → ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun v := (v 0, v 1); map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun p := ![p.1, p.2]; left_inv v := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

@[simp] theorem finTwoToProd_apply (v : Fin 2 → ℂ) : finTwoToProd v = (v 0, v 1) := rfl
@[simp] theorem finTwoToProd_symm_apply (p : ℂ × ℂ) :
    finTwoToProd.symm p = ![p.1, p.2] := rfl

/-- Algebra isomorphism $\mathbb{C}_b[\mathrm{KleinFour}] \simeq_{\mathbb{C}} M_2(\mathbb{C})$. -/
@[expose] noncomputable def turaevEquivMatrix :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (kleinTwistedAlgEquivEnd (k := ℂ) (by norm_num)).trans <|
    (AlgEquiv.ofLinearEquiv
      { toFun f := finTwoToProd.symm.toLinearMap ∘ₗ f ∘ₗ finTwoToProd.toLinearMap
        map_add' _ _ := LinearMap.ext fun x ↦ by
          simp [-finTwoToProd_apply, -finTwoToProd_symm_apply]
        map_smul' _ _ := LinearMap.ext fun x ↦ by
          simp [-finTwoToProd_apply, -finTwoToProd_symm_apply]
        invFun g := finTwoToProd.toLinearMap ∘ₗ g ∘ₗ finTwoToProd.symm.toLinearMap
        left_inv f := LinearMap.ext fun x ↦ by
          simp [-finTwoToProd_apply, -finTwoToProd_symm_apply]
        right_inv g := LinearMap.ext fun x ↦ by
          simp [-finTwoToProd_apply, -finTwoToProd_symm_apply] }
      (LinearMap.ext fun x ↦ by simp [-finTwoToProd_apply, -finTwoToProd_symm_apply])
      (fun f g ↦ LinearMap.ext fun x ↦ by
        simp [-finTwoToProd_apply, -finTwoToProd_symm_apply])).trans
      LinearMap.toMatrixAlgEquiv'

@[simp] theorem turaevEquivMatrix_of (g : KleinFour) :
    turaevEquivMatrix (of g) = pauliBasisMat g := by
  rw [turaevEquivMatrix, AlgEquiv.trans_apply, AlgEquiv.trans_apply, kleinTwistedAlgEquivEnd_of]
  ext i j
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  change (finTwoToProd.symm ((kleinPauliRep ℂ g) (finTwoToProd (Pi.single j 1)))) i =
    pauliBasisMat g i j
  induction g using kleinFour_cases <;> fin_cases i <;> fin_cases j <;>
    simp [kleinPauliRep_def, pauliX_apply, pauliZ_apply, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem pauliBasisMat_mul (g₁ g₂ : KleinFour) :
    pauliBasisMat g₁ * pauliBasisMat g₂ =
      (kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliBasisMat (g₁ * g₂) := by
  simp only [← turaevEquivMatrix_of, ← map_mul, of_mul_of, map_smul]

theorem pauliBasisMat_mul_self (g : KleinFour) :
    pauliBasisMat g * pauliBasisMat g = (kleinFourCocycle ℂ g g : ℂ) • 1 := by
  have hg2 : g * g = 1 := by induction g using kleinFour_cases <;> decide
  rw [pauliBasisMat_mul, hg2, pauliBasisMat_one]

theorem discreteTorsion_kleinFourCocycle_sq (g₁ g₂ : KleinFour) :
    discreteTorsion (kleinFourCocycle ℂ) g₁ g₂ ^ 2 = 1 := by
  rw [discreteTorsion_def, ← Units.val_pow_eq_pow_val, mul_pow, inv_pow,
    kleinFourCocycle_sq, kleinFourCocycle_sq, inv_one, mul_one, Units.val_one]

theorem pauliBasisMat_mul_comm (g₁ g₂ : KleinFour) :
    pauliBasisMat g₁ * pauliBasisMat g₂ =
      discreteTorsion (kleinFourCocycle ℂ) g₁ g₂ • (pauliBasisMat g₂ * pauliBasisMat g₁) := by
  have hsq : skewPairing (kleinFourCocycle ℂ) g₂ g₁ ^ 2 = 1 := by
    rw [skewPairing_def, mul_pow, inv_pow, kleinFourCocycle_sq, kleinFourCocycle_sq,
      inv_one, mul_one]
  have h := congrArg turaevEquivMatrix
    (capKet_mul_eq_discreteTorsion (kleinFourCocycle ℂ) (Commute.all g₁ g₂) hsq)
  rwa [capKet_def, capKet_def, map_mul, map_smul, map_mul, turaevEquivMatrix_of,
    turaevEquivMatrix_of] at h

theorem pauliBasisMat_mem_unitaryGroup (g : KleinFour) :
    pauliBasisMat g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [pauliBasisMat_def]; refine Submonoid.mul_mem _ ?_ ?_ <;> split_ifs
  · exact pauliBitMat_mem_unitaryGroup true false
  · exact Submonoid.one_mem _
  · exact pauliBitMat_mem_unitaryGroup false true
  · exact Submonoid.one_mem _

@[simp] theorem pauliBasisMat_conjTranspose_mul_self (g : KleinFour) :
    (pauliBasisMat g)ᴴ * pauliBasisMat g = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff'.mp (pauliBasisMat_mem_unitaryGroup g)

@[simp] theorem pauliBasisMat_mul_conjTranspose_self (g : KleinFour) :
    pauliBasisMat g * (pauliBasisMat g)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (pauliBasisMat_mem_unitaryGroup g)

theorem pauliBasisMat_conjTranspose (g : KleinFour) :
    (pauliBasisMat g)ᴴ = (kleinFourCocycle ℂ g g : ℂ) • pauliBasisMat g := by
  have hsq := pauliBasisMat_mul_self g
  calc (pauliBasisMat g)ᴴ
      = (pauliBasisMat g)ᴴ * ((kleinFourCocycle ℂ g g : ℂ) •
          (pauliBasisMat g * pauliBasisMat g)) := by
          rw [hsq, smul_smul, ← Units.val_mul, ← sq, kleinFourCocycle_sq, Units.val_one,
            one_smul, mul_one]
    _ = (kleinFourCocycle ℂ g g : ℂ) • pauliBasisMat g := by
          rw [mul_smul_comm, ← mul_assoc, pauliBasisMat_conjTranspose_mul_self, one_mul]

private lemma pauliBasisMat_trace_of_ne_one {g : KleinFour} (hg : g ≠ 1) :
    (pauliBasisMat g).trace = 0 := by
  induction g using kleinFour_cases
  · exact absurd rfl hg
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

@[simp] theorem pauliBasisMat_trace_conjTranspose_mul (g h : KleinFour) :
    ((pauliBasisMat g)ᴴ * pauliBasisMat h).trace = if g = h then 2 else 0 := by
  split_ifs with hgh
  · subst hgh; rw [pauliBasisMat_conjTranspose_mul_self]; simp [Matrix.trace]
  · have hg2 : g * g = 1 := by induction g using kleinFour_cases <;> decide
    have hne : g * h ≠ 1 := fun heq ↦ hgh <| by
      rw [← mul_one g, ← heq, ← mul_assoc, hg2, one_mul]
    rw [pauliBasisMat_conjTranspose, smul_mul_assoc, pauliBasisMat_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, pauliBasisMat_trace_of_ne_one hne, mul_zero]

/-- Pauli expansion coefficient $c_g(M) = \frac{1}{2}\mathrm{tr}(V_g^\dagger M)$. -/
@[expose] noncomputable def pauliCoeff (M : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) : ℂ :=
  (1 / 2 : ℂ) * ((pauliBasisMat g)ᴴ * M).trace

theorem pauliCoeff_def (M : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    pauliCoeff M g = (1 / 2 : ℂ) * ((pauliBasisMat g)ᴴ * M).trace := rfl

theorem pauliCoeff_eq_trace_inv_mul (M : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    pauliCoeff M g = (1 / 2 : ℂ) * ((pauliBasisMat g)⁻¹ * M).trace := by
  rw [pauliCoeff_def, Matrix.inv_eq_left_inv (pauliBasisMat_conjTranspose_mul_self g)]

@[simp] theorem pauliCoeff_pauliBasisMat (g h : KleinFour) :
    pauliCoeff (pauliBasisMat h) g = if g = h then 1 else 0 := by
  rw [pauliCoeff_def, pauliBasisMat_trace_conjTranspose_mul]; split_ifs <;> norm_num

theorem pauliCoeff_eq_coeff_symm (M : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    pauliCoeff M g = coeff (turaevEquivMatrix.symm M) g := by
  have hM : M = ∑ h : KleinFour, coeff (turaevEquivMatrix.symm M) h • pauliBasisMat h := by
    conv_lhs =>
      rw [← turaevEquivMatrix.apply_symm_apply M,
        ← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr (turaevEquivMatrix.symm M)]
    simp [basis_apply, map_sum, map_smul, ← coeff_def]
  conv_lhs => rw [hM]
  simp only [pauliCoeff_def, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, pauliBasisMat_trace_conjTranspose_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single g]
  · simp; ring
  · intro h _ hh; simp [hh.symm]
  · simp

theorem matrix_eq_sum_pauliCoeff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    M = ∑ g : KleinFour, pauliCoeff M g • pauliBasisMat g := by
  conv_lhs =>
    rw [← turaevEquivMatrix.apply_symm_apply M,
      ← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr (turaevEquivMatrix.symm M)]
  simp only [map_sum, map_smul, basis_apply, turaevEquivMatrix_of]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [← coeff_def, pauliCoeff_eq_coeff_symm]

theorem pauliCoeff_unique {M : Matrix (Fin 2) (Fin 2) ℂ} {c : KleinFour → ℂ}
    (hc : ∑ g : KleinFour, c g • pauliBasisMat g = M) (h : KleinFour) :
    c h = pauliCoeff M h := by
  rw [← hc, pauliCoeff_def, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    pauliBasisMat_trace_conjTranspose_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single h]
  · simp; ring
  · intro g _ hg; simp [hg.symm]
  · simp

private lemma half_trace_conjTranspose_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 / 2 : ℂ) * (Aᴴ * B).trace =
      ∑ g : KleinFour, starRingEnd ℂ (pauliCoeff A g) * pauliCoeff B g := by
  have hexp : Aᴴ * B = ∑ g : KleinFour, ∑ h : KleinFour,
      (starRingEnd ℂ (pauliCoeff A g) * pauliCoeff B h) •
        ((pauliBasisMat g)ᴴ * pauliBasisMat h) := by
    conv_lhs => rw [matrix_eq_sum_pauliCoeff A, matrix_eq_sum_pauliCoeff B]
    simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
      Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ ↦ by
      simp_rw [Finset.smul_sum, smul_smul, mul_comm (pauliCoeff B _)]; rfl
  rw [hexp]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    pauliBasisMat_trace_conjTranspose_mul, mul_ite, mul_zero]
  have hdiag : (∑ g : KleinFour, ∑ h : KleinFour,
      if g = h then starRingEnd ℂ (pauliCoeff A g) * pauliCoeff B h * 2 else 0) =
      ∑ g : KleinFour, 2 * (starRingEnd ℂ (pauliCoeff A g) * pauliCoeff B g) :=
    Finset.sum_congr rfl fun g _ ↦ by
      rw [Finset.sum_eq_single g]
      · simp only [↓reduceIte]; ring
      · intro h _ hh; simp [hh.symm]
      · simp
  rw [hdiag, ← Finset.mul_sum]; ring

theorem sum_normSq_pauliCoeff_eq_half_trace (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ((∑ g : KleinFour, ‖pauliCoeff M g‖ ^ 2 : ℝ) : ℂ) = (1 / 2 : ℂ) * (Mᴴ * M).trace := by
  rw [half_trace_conjTranspose_mul]; push_cast
  exact Finset.sum_congr rfl fun g _ ↦ by rw [mul_comm, Complex.mul_conj']

theorem sum_normSq_pauliCoeff_eq_one_of_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ g : KleinFour, ‖pauliCoeff U g‖ ^ 2 = 1 := by
  have htr := sum_normSq_pauliCoeff_eq_half_trace U
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hU', show ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace) = 2 by simp [Matrix.trace]] at htr
  norm_num at htr; exact_mod_cast htr

theorem sum_normSq_pauliCoeff_eq_one_of_mem_specialUnitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∑ g : KleinFour, ‖pauliCoeff U g‖ ^ 2 = 1 :=
  sum_normSq_pauliCoeff_eq_one_of_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup hU)

theorem isProbDist_pauliBorn_of_mem_unitaryGroup {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ProbabilityTheory.IsProbDist (fun g : KleinFour ↦ ‖pauliCoeff U g‖ ^ 2) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun _ ↦ sq_nonneg _, sum_normSq_pauliCoeff_eq_one_of_mem_unitaryGroup hU⟩

/-- Cap state $|U\rangle = \sum_g c_g(U) |V_g\rangle$ in $\mathbb{C}_b[\mathrm{KleinFour}]$. -/
@[expose] noncomputable def capState (M : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) := turaevEquivMatrix.symm M

theorem capState_def (M : Matrix (Fin 2) (Fin 2) ℂ) :
    capState M = turaevEquivMatrix.symm M := rfl

theorem capState_eq_sum (M : Matrix (Fin 2) (Fin 2) ℂ) :
    capState M = ∑ g : KleinFour, pauliCoeff M g • capKet (kleinFourCocycle ℂ) g := by
  rw [capState_def,
    ← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr (turaevEquivMatrix.symm M)]
  exact Finset.sum_congr rfl fun g _ ↦ by
    rw [← coeff_def, ← pauliCoeff_eq_coeff_symm, basis_apply, capKet_def]

@[simp] theorem capState_one : capState (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  map_one turaevEquivMatrix.symm
@[simp] theorem capState_pauliBasisMat (g : KleinFour) :
    capState (pauliBasisMat g) = capKet (kleinFourCocycle ℂ) g := by
  rw [capState_def, ← turaevEquivMatrix_of g, AlgEquiv.symm_apply_apply, capKet_def]
@[simp] theorem capState_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    capState (A * B) = capState A * capState B := map_mul turaevEquivMatrix.symm A B

/-- Rotated flux basis state $|U^\dagger V_g\rangle = |U^\dagger\rangle \boxtimes |V_g\rangle$. -/
@[expose] noncomputable def rotatedFluxState (U : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) :=
  capState Uᴴ * capKet (kleinFourCocycle ℂ) g

theorem rotatedFluxState_def (U : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    rotatedFluxState U g = capState Uᴴ * capKet (kleinFourCocycle ℂ) g := rfl

theorem one_eq_sum_pauliCoeff_smul_rotatedFluxState {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    (1 : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) =
      ∑ g : KleinFour, pauliCoeff U g • rotatedFluxState U g := by
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  calc (1 : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))
      = capState Uᴴ * capState U := by rw [← capState_mul, hU', capState_one]
    _ = capState Uᴴ * ∑ g : KleinFour, pauliCoeff U g • capKet (kleinFourCocycle ℂ) g := by
          rw [capState_eq_sum U]
    _ = ∑ g : KleinFour, pauliCoeff U g • rotatedFluxState U g := by
          simp [Finset.mul_sum, rotatedFluxState_def]

theorem pauliCoeff_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) (g : KleinFour) :
    pauliCoeff Mᴴ g = (kleinFourCocycle ℂ g g : ℂ) * starRingEnd ℂ (pauliCoeff M g) := by
  have htr : ((pauliBasisMat g)ᴴ * Mᴴ).trace =
      (kleinFourCocycle ℂ g g : ℂ) * starRingEnd ℂ ((pauliBasisMat g)ᴴ * M).trace := by
    calc ((pauliBasisMat g)ᴴ * Mᴴ).trace
        = (kleinFourCocycle ℂ g g : ℂ) * (pauliBasisMat g * Mᴴ).trace := by
            rw [pauliBasisMat_conjTranspose, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      _ = (kleinFourCocycle ℂ g g : ℂ) * ((M * (pauliBasisMat g)ᴴ)ᴴ).trace := by
            simp [Matrix.conjTranspose_mul]
      _ = (kleinFourCocycle ℂ g g : ℂ) * starRingEnd ℂ ((M * (pauliBasisMat g)ᴴ).trace) := by
            rw [Matrix.trace_conjTranspose]; rfl
      _ = (kleinFourCocycle ℂ g g : ℂ) * starRingEnd ℂ (((pauliBasisMat g)ᴴ * M).trace) := by
            rw [Matrix.trace_mul_comm]
  rw [pauliCoeff_def, htr, pauliCoeff_def, map_mul,
    show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]]
  ring

theorem dualOf_kleinFour_one_one :
    dualOf (kleinFourCocycle ℂ) (Multiplicative.ofAdd (1, 1)) =
      -capKet (kleinFourCocycle ℂ) (Multiplicative.ofAdd (1, 1)) := by
  have hinv : (Multiplicative.ofAdd ((1 : ZMod 2), (1 : ZMod 2)))⁻¹ =
      Multiplicative.ofAdd (1, 1) := by decide
  rw [dualOf_def, hinv, kleinFourCocycle_ofAdd]; simp [capKet_def]

theorem adjoint_copairing_recovers_capState (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ g : KleinFour, starRingEnd ℂ (pauliCoeff Mᴴ g) • dualOf (kleinFourCocycle ℂ) g =
      capState M := by
  rw [capState_eq_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hinv : g⁻¹ = g := by induction g using kleinFour_cases <;> decide
  have hpm : (kleinFourCocycle ℂ g g : ℂ) = 1 ∨ (kleinFourCocycle ℂ g g : ℂ) = -1 := by
    induction g using kleinFour_cases <;> simp [kleinFourCocycle_def]
  have hreal : starRingEnd ℂ (kleinFourCocycle ℂ g g : ℂ) = (kleinFourCocycle ℂ g g : ℂ) := by
    rcases hpm with h | h <;> simp [h]
  have hunitInv : (((kleinFourCocycle ℂ g g)⁻¹ : ℂˣ) : ℂ) = (kleinFourCocycle ℂ g g : ℂ) :=
    congrArg Units.val (inv_eq_of_mul_eq_one_left (by rw [← sq, kleinFourCocycle_sq]))
  have hsq : (kleinFourCocycle ℂ g g : ℂ) * (kleinFourCocycle ℂ g g : ℂ) = 1 := by
    rw [← Units.val_mul, ← sq, kleinFourCocycle_sq, Units.val_one]
  rw [pauliCoeff_conjTranspose, map_mul, hreal, starRingEnd_self_apply, dualOf_def, hinv,
    hunitInv, smul_smul, ← capKet_def, mul_assoc, mul_comm (pauliCoeff M g), ← mul_assoc, hsq,
    one_mul]

/-- Canonical $\mathbb{C}$-linear identification $\mathbb{C}_b[G] \simeq_{\mathbb{C}}
\mathrm{EuclideanSpace}\ \mathbb{C}\ G$. -/
@[expose] noncomputable def turaevEuclideanEquiv {G : Type*} [Group G] [Fintype G]
    (b : G → G → ℂˣ) [IsFactorSet b] :
    twistedMonoidAlgebra ℂ G b ≃ₗ[ℂ] EuclideanSpace ℂ G where
  toFun x := WithLp.toLp 2 (fun g ↦ coeff x g)
  map_add' x y := PiLp.ext fun g ↦ by simp [coeff_add]
  map_smul' c x := PiLp.ext fun g ↦ by simp [coeff_smul]
  invFun ψ := ∑ g : G, ψ.ofLp g • of g
  left_inv x := by
    dsimp only; conv_rhs => rw [← (basis ℂ G b).sum_repr x]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [← coeff_def, basis_apply]
  right_inv ψ := by
    classical
    refine PiLp.ext fun g ↦ ?_
    simp only [coeff_sum, coeff_smul, coeff_of, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hh; simp [hh]
    · simp

@[simp] theorem turaevEuclideanEquiv_apply {G : Type*} [Group G] [Fintype G] (b : G → G → ℂˣ)
    [IsFactorSet b] (x : twistedMonoidAlgebra ℂ G b) (g : G) :
    (turaevEuclideanEquiv b x).ofLp g = coeff x g := rfl

@[simp] theorem turaevEuclideanEquiv_of {G : Type*} [Group G] [Fintype G] (b : G → G → ℂˣ)
    [IsFactorSet b] [DecidableEq G] (g : G) :
    turaevEuclideanEquiv b (of g) = EuclideanSpace.single g 1 :=
  PiLp.ext fun h ↦ by simp [EuclideanSpace.single, PiLp.single_apply, coeff_of, eq_comm]

/-- Hermitian inner product $\langle x | y \rangle = \sum_g x_g^* y_g$ on $\mathbb{C}_b[G]$. -/
@[expose] noncomputable def turaevInner {G : Type*} [Group G] [Fintype G] {b : G → G → ℂˣ}
    [IsFactorSet b] (x y : twistedMonoidAlgebra ℂ G b) : ℂ :=
  ∑ g : G, starRingEnd ℂ (coeff x g) * coeff y g

theorem turaevInner_def {G : Type*} [Group G] [Fintype G] {b : G → G → ℂˣ} [IsFactorSet b]
    (x y : twistedMonoidAlgebra ℂ G b) :
    turaevInner x y = ∑ g : G, starRingEnd ℂ (coeff x g) * coeff y g := rfl

theorem turaevInner_eq_inner {G : Type*} [Group G] [Fintype G] {b : G → G → ℂˣ} [IsFactorSet b]
    (x y : twistedMonoidAlgebra ℂ G b) :
    turaevInner x y = ⟪turaevEuclideanEquiv b x, turaevEuclideanEquiv b y⟫_ℂ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [turaevEuclideanEquiv_apply, mul_comm]

@[simp] theorem turaevInner_of_left {G : Type*} [Group G] [Fintype G] {b : G → G → ℂˣ}
    [IsFactorSet b] (g : G) (x : twistedMonoidAlgebra ℂ G b) :
    turaevInner (of g : twistedMonoidAlgebra ℂ G b) x = coeff x g := by
  classical simp only [turaevInner_def, coeff_of]
  rw [Finset.sum_eq_single g]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · simp

@[simp] theorem turaevInner_right_one {G : Type*} [Group G] [Fintype G] {b : G → G → ℂˣ}
    [IsFactorSet b] (x : twistedMonoidAlgebra ℂ G b) :
    turaevInner x 1 = starRingEnd ℂ (coeff x 1) := by
  classical simp only [turaevInner_def, ← of_one, coeff_of]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro k _ hk; simp [hk.symm]
  · simp

theorem turaevInner_capState (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    turaevInner (capState A) (capState B) = (1 / 2 : ℂ) * (Aᴴ * B).trace := by
  rw [half_trace_conjTranspose_mul, turaevInner_def]
  exact Finset.sum_congr rfl fun g _ ↦ by
    simp_rw [capState_def]; rw [pauliCoeff_eq_coeff_symm, pauliCoeff_eq_coeff_symm]

theorem turaevInner_capState_mul_left (A M B : Matrix (Fin 2) (Fin 2) ℂ) :
    turaevInner (capState A) (capState M * capState B) =
      turaevInner (capState Mᴴ * capState A) (capState B) := by
  rw [← capState_mul, ← capState_mul, turaevInner_capState, turaevInner_capState,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem active_passive_amplitude_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (h : KleinFour) :
    turaevInner (capKet (kleinFourCocycle ℂ) h) (capState U) = pauliCoeff U h ∧
      turaevInner (rotatedFluxState U h) 1 = pauliCoeff U h := by
  have hl : turaevInner (capKet (kleinFourCocycle ℂ) h) (capState U) = pauliCoeff U h := by
    rw [← capState_pauliBasisMat h, turaevInner_capState, ← pauliCoeff_def]
  have hr : turaevInner (rotatedFluxState U h) 1 = pauliCoeff U h := by
    rw [rotatedFluxState_def, ← capState_pauliBasisMat h, ← capState_one,
      ← turaevInner_capState_mul_left, capState_one, mul_one, capState_pauliBasisMat]
    exact hl
  exact ⟨hl, hr⟩

theorem active_passive_bornProb_eq (U : Matrix (Fin 2) (Fin 2) ℂ) (h : KleinFour) :
    ‖turaevInner (capKet (kleinFourCocycle ℂ) h) (capState U)‖ ^ 2 =
        bornProb (turaevEuclideanEquiv (kleinFourCocycle ℂ) (capState U)) h ∧
      bornProb (turaevEuclideanEquiv (kleinFourCocycle ℂ) (capState U)) h =
        ‖pauliCoeff U h‖ ^ 2 ∧
      ‖pauliCoeff U h‖ ^ 2 = ‖turaevInner (rotatedFluxState U h) 1‖ ^ 2 := by
  obtain ⟨hl, hr⟩ := active_passive_amplitude_eq U h
  have hborn : bornProb (turaevEuclideanEquiv (kleinFourCocycle ℂ) (capState U)) h =
      ‖pauliCoeff U h‖ ^ 2 := by
    rw [bornProb_apply, turaevEuclideanEquiv_apply, capState_def, ← pauliCoeff_eq_coeff_symm]
  exact ⟨by rw [hl, hborn], hborn, by rw [hr]⟩

theorem turaevInner_rotatedFluxState {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (g h : KleinFour) :
    turaevInner (rotatedFluxState U g) (rotatedFluxState U h) = if g = h then 1 else 0 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [rotatedFluxState_def, rotatedFluxState_def, ← capState_pauliBasisMat g,
    ← capState_pauliBasisMat h, ← capState_mul, ← capState_mul, turaevInner_capState,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc, ← mul_assoc U,
    hUU, one_mul, pauliBasisMat_trace_conjTranspose_mul]
  split_ifs <;> norm_num

/-! #### Commutative-Cocycle No-Go (Sec. 3.3, lines 791–801) -/

theorem twistedMonoidAlgebra_comm_of_symm {K G : Type*} [CommSemiring K] [CommGroup G]
    (b : G → G → Kˣ) [IsFactorSet b] (hsym : ∀ x y : G, b x y = b y x)
    (a c : twistedMonoidAlgebra K G b) : a * c = c * a :=
  (TwistedMonoidAlgebra.mul_comm_iff_forall_eq (k := K) (G := G)).mpr hsym a c

theorem twistedMonoidAlgebra_comm_of_trivial {K G : Type*} [CommSemiring K] [CommGroup G]
    (a c : twistedMonoidAlgebra K G (1 : G → G → Kˣ)) : a * c = c * a :=
  twistedMonoidAlgebra_comm_of_symm 1 (fun _ _ ↦ rfl) a c

theorem not_exists_surjective_algHom_comm_to_matrix {C : Type*} [CommRing C] [Algebra ℂ C] :
    ¬ ∃ f : C →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ, Function.Surjective f := by
  rintro ⟨f, hf⟩
  obtain ⟨x, hx⟩ := hf pauliXMatC
  obtain ⟨z, hz⟩ := hf pauliZMatC
  have h01 := congrArg (fun M ↦ M 0 1) (show pauliXMatC * pauliZMatC = pauliZMatC * pauliXMatC by
    rw [← hx, ← hz, ← map_mul, mul_comm x z, map_mul])
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01

theorem not_exists_algHom_matrix_to_comm {C : Type*} [CommRing C] [Algebra ℂ C] [Nontrivial C] :
    ¬ Nonempty (Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] C) := by
  rintro ⟨f⟩
  have hanti : pauliZMatC * pauliXMatC = -(pauliXMatC * pauliZMatC) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hneg : f (pauliXMatC * pauliZMatC) = -f (pauliXMatC * pauliZMatC) := by
    calc f (pauliXMatC * pauliZMatC)
        = f pauliXMatC * f pauliZMatC := map_mul f _ _
      _ = f pauliZMatC * f pauliXMatC := mul_comm _ _
      _ = -f (pauliXMatC * pauliZMatC) := by rw [← map_mul, hanti, map_neg]
  have htwo : (2 : C) * f (pauliXMatC * pauliZMatC) = 0 := by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hneg
  have hsq : (pauliXMatC * pauliZMatC) * (pauliXMatC * pauliZMatC) = -1 := by
    calc (pauliXMatC * pauliZMatC) * (pauliXMatC * pauliZMatC)
        = pauliXMatC * (pauliZMatC * pauliXMatC) * pauliZMatC := by simp only [mul_assoc]
      _ = -(pauliXMatC * pauliXMatC * (pauliZMatC * pauliZMatC)) := by
          rw [hanti]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [pauliXMatC_mul_self, one_mul, pauliZMatC_mul_self]
  have h2zero : (2 : C) = 0 := by
    calc (2 : C) = -(2 : C) * (f (pauliXMatC * pauliZMatC) * f (pauliXMatC * pauliZMatC)) := by
          rw [← map_mul, hsq]; simp
      _ = -(((2 : C) * f (pauliXMatC * pauliZMatC)) * f (pauliXMatC * pauliZMatC)) := by ring
      _ = 0 := by rw [htwo, zero_mul, neg_zero]
  have h10 : (1 : C) = 0 := calc
    (1 : C) = algebraMap ℂ C (1 / 2) * algebraMap ℂ C 2 := by rw [← map_mul]; norm_num
    _ = algebraMap ℂ C (1 / 2) * (2 : C) := by rw [map_ofNat]
    _ = 0 := by rw [h2zero, mul_zero]
  exact one_ne_zero h10

theorem not_exists_algHom_kleinTuraev_to_trivial {G : Type*} [CommGroup G] :
    ¬ Nonempty (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₐ[ℂ]
      twistedMonoidAlgebra ℂ G (1 : G → G → ℂˣ)) := by
  rintro ⟨f⟩
  let _ : CommRing (twistedMonoidAlgebra ℂ G (1 : G → G → ℂˣ)) :=
    { (inferInstance : Ring (twistedMonoidAlgebra ℂ G (1 : G → G → ℂˣ))) with
      mul_comm := twistedMonoidAlgebra_comm_of_trivial }
  exact not_exists_algHom_matrix_to_comm ⟨f.comp turaevEquivMatrix.symm.toAlgHom⟩

theorem abelian_linearRep_commutes {W : Type*} [AddCommMonoid W] [Module ℂ W]
    (ρ : KleinFour →* Module.End ℂ W) (g h : KleinFour) : ρ g * ρ h = ρ h * ρ g := by
  rw [← map_mul, mul_comm g h, map_mul]

/-- Naive abelian-algebra cap state $|U\rangle_{\mathrm{abelian}} = \sum_g c_g(U) |g\rangle$
in $\mathbb{C}_1[\mathrm{KleinFour}]$ (Eq. 796). -/
@[expose] noncomputable def abelianCapState (M : Matrix (Fin 2) (Fin 2) ℂ) :
    twistedMonoidAlgebra ℂ KleinFour (1 : KleinFour → KleinFour → ℂˣ) :=
  ∑ g : KleinFour, pauliCoeff M g • of g

theorem abelian_simulation_no_go :
    let U₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 / 2 : ℂ) • (1 + Complex.I • pauliXMatC + Complex.I • pauliZMatC +
        pauliXMatC * pauliZMatC)
    U₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      abelianCapState U₀ᴴ * abelianCapState U₀ ≠ 1 ∧
      turaevInner
          (abelianCapState U₀ᴴ *
            (of (Multiplicative.ofAdd (1, 1)) :
              twistedMonoidAlgebra ℂ KleinFour (1 : KleinFour → KleinFour → ℂˣ)))
          1 ≠
        turaevInner
          (of (Multiplicative.ofAdd (1, 1)) :
            twistedMonoidAlgebra ℂ KleinFour (1 : KleinFour → KleinFour → ℂˣ))
          (abelianCapState U₀) := by
  intro U₀
  let k₀ : KleinFour := 1; let kX : KleinFour := Multiplicative.ofAdd (1, 0)
  let kZ : KleinFour := Multiplicative.ofAdd (0, 1)
  let kXZ : KleinFour := Multiplicative.ofAdd (1, 1)
  have hU₀_expand : U₀ = ∑ g : KleinFour, (if g = k₀ then (1 / 2 : ℂ)
      else if g = kX then Complex.I / 2 else if g = kZ then Complex.I / 2 else 1 / 2) •
      pauliBasisMat g := by
    rw [sum_kleinFour]
    simp only [k₀, kX, kZ, kXZ, pauliBasisMat_one, pauliBasisMat_X, pauliBasisMat_Z,
      pauliBasisMat_XZ, ↓reduceIte, show kX ≠ k₀ by decide, show kZ ≠ k₀ by decide,
      show kZ ≠ kX by decide, show kXZ ≠ k₀ by decide, show kXZ ≠ kX by decide,
      show kXZ ≠ kZ by decide]
    ext i j; simp [U₀]; ring
  have hcoeff : ∀ g : KleinFour, pauliCoeff U₀ g = if g = k₀ then (1 / 2 : ℂ)
      else if g = kX then Complex.I / 2 else if g = kZ then Complex.I / 2 else 1 / 2 :=
    fun g ↦ (pauliCoeff_unique hU₀_expand.symm g).symm
  have hc0 : pauliCoeff U₀ k₀ = 1 / 2 := by simp [hcoeff]
  have hcX : pauliCoeff U₀ kX = Complex.I / 2 := by simp [hcoeff, show kX ≠ k₀ by decide]
  have hcZ : pauliCoeff U₀ kZ = Complex.I / 2 := by
    simp [hcoeff, show kZ ≠ k₀ by decide, show kZ ≠ kX by decide]
  have hcXZ : pauliCoeff U₀ kXZ = 1 / 2 := by
    simp [hcoeff, show kXZ ≠ k₀ by decide, show kXZ ≠ kX by decide, show kXZ ≠ kZ by decide]
  have hd0 : pauliCoeff U₀ᴴ k₀ = 1 / 2 := by
    rw [pauliCoeff_conjTranspose, hc0]; simp [k₀, IsFactorSet.one_left, map_ofNat]
  have hdX : pauliCoeff U₀ᴴ kX = -Complex.I / 2 := by
    rw [pauliCoeff_conjTranspose, hcX]; simp [kX, kleinFourCocycle_ofAdd, map_ofNat]
  have hdZ : pauliCoeff U₀ᴴ kZ = -Complex.I / 2 := by
    rw [pauliCoeff_conjTranspose, hcZ]; simp [kZ, kleinFourCocycle_ofAdd, map_ofNat]
  have hdXZ : pauliCoeff U₀ᴴ kXZ = -(1 / 2 : ℂ) := by
    rw [pauliCoeff_conjTranspose, hcXZ]; simp [kXZ, kleinFourCocycle_ofAdd, map_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [U₀, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply] <;> ring_nf <;> norm_num [Complex.I_sq]
    · simp only [U₀, Matrix.det_fin_two, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.mul_apply, Fin.sum_univ_two, pauliXMatC_apply, pauliZMatC_apply, smul_eq_mul]
      ring_nf; norm_num [Complex.I_sq]
  · intro h1
    have hcoord := congrArg
      (fun z : twistedMonoidAlgebra ℂ KleinFour (1 : KleinFour → KleinFour → ℂˣ) ↦
        coeff z 1) h1
    simp only [abelianCapState, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      of_mul_of, Pi.one_apply, Units.val_one, one_smul, coeff_sum, coeff_smul, coeff_of,
      coeff_one_self] at hcoord
    have hsum : ∀ g : KleinFour, ∑ i : KleinFour,
        (if i * g = 1 then pauliCoeff U₀ g * pauliCoeff U₀ᴴ i else 0) =
        pauliCoeff U₀ᴴ g * pauliCoeff U₀ g := fun g ↦ by
      rw [Finset.sum_eq_single g]
      · simp [show g * g = 1 by induction g using kleinFour_cases <;> decide, mul_comm]
      · intro i _ hi
        have hne : i * g ≠ 1 := fun heq ↦ hi <| by
          have hg2 : g * g = 1 := by induction g using kleinFour_cases <;> decide
          rw [← mul_one i, ← hg2, ← mul_assoc, heq, one_mul]
        simp [hne]
      · simp
    simp_rw [mul_ite, mul_one, mul_zero, hsum] at hcoord
    rw [sum_kleinFour, hd0, hdX, hdZ, hdXZ, hc0, hcX, hcZ, hcXZ] at hcoord
    ring_nf at hcoord; norm_num [Complex.I_sq] at hcoord
  · have hleft : coeff (abelianCapState U₀ᴴ *
        (of kXZ : twistedMonoidAlgebra ℂ KleinFour (1 : KleinFour → KleinFour → ℂˣ))) 1 =
        pauliCoeff U₀ᴴ kXZ := by
      simp only [abelianCapState, Finset.sum_mul, smul_mul_assoc, of_mul_of, Pi.one_apply,
        Units.val_one, one_smul, coeff_sum, coeff_smul, coeff_of]
      rw [Finset.sum_eq_single kXZ]
      · simp [show kXZ * kXZ = 1 by decide]
      · intro g _ hg
        have hne : g * kXZ ≠ 1 := fun heq ↦ hg <| by
          rw [← mul_one g, ← show kXZ * kXZ = 1 by decide, ← mul_assoc, heq, one_mul]
        simp [hne]
      · simp
    have hright : coeff (abelianCapState U₀) kXZ = pauliCoeff U₀ kXZ := by
      simp only [abelianCapState, coeff_sum, coeff_smul, coeff_of]
      rw [Finset.sum_eq_single kXZ]
      · simp
      · intro g _ hg; simp [hg]
      · simp
    rw [turaevInner_right_one, turaevInner_of_left, hleft, hright, hdXZ, hcXZ]
    simp only [map_neg, map_div₀, map_one, map_ofNat]
    norm_num

end SingleQubitFluxSimulation

end Papers.arxiv_2312_00605
