module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.CategoricalSupergeometry.SuperTensorProduct
public import Papers.arxiv_2301_08574.FundamentalRep

import Mathlib.Tactic

/-!
# Graded Kronecker Product and Tensor-Square Generators for `U_q(gl_{M|N})`

This module constructs the Koszul-signed Kronecker product `gradedKron` on `ℂ_{M|N} ⊗ ℂ_{M|N}`,
bridges it via an explicit `ℂ`-algebra homomorphism `superTensorToMatrix` to the canonical Koszul
super-tensor product `Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N)`,
defines the tensor-square generator matrices `rhoSqE`, `rhoSqF`, `rhoSqK` via the standard
coproduct of `U_q(gl_{M|N})`, and establishes the mixed-commutator, cubic-Serre, and abstract
quartic-Serre tensor identities used in `TensorRep.lean`.

## Main declarations

- `gradedKron`, `gradedKron_mul`: Koszul-signed Kronecker product on `M_{M+N}(ℂ)`.
- `superTensorToMatrix`, `superTensorToMatrix_tmul_of_mem`: `ℂ`-algebra homomorphism from
  `Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N)` to
  `Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ`.
- `rhoSqE`, `rhoSqF`, `rhoSqK`: tensor-square generator matrices `ρ^{⊗2}(E_i)`, `ρ^{⊗2}(F_i)`,
  `ρ^{⊗2}(q^X)`.
- `rhoSq_ef_comm`, `rhoSq_cubic_e_aux`, `rhoSq_cubic_f_aux`, `quartic_serre_tensor_e`,
  `quartic_serre_tensor_f`: commutator and Serre identities on the graded tensor square.

## Source correspondence

- `arXiv.tex`, Section 3 (`\label{s:3}`, equations
  `(\ref{glra})`–`(\ref{glsre})`) and Section 4 (line 477).
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

open PaperLib

/-! ### Graded Kronecker product and `SuperTensorProduct` bridge -/

/-- Graded Kronecker product `A ⊗̂ B` on `ℂ_{M|N} ⊗ ℂ_{M|N}` for an operator `B` of `ZMod 2`-parity
`pB`, acting on basis vectors by `(A ⊗̂ B)(v_a ⊗ v_b) = (-1)^{pB [a]} (A v_a) ⊗ (B v_b)`. -/
def gradedKron (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  fun x y ↦ ((Superalgebra.koszulSign pB (parityIdx M y.1) : ℤ) : ℂ) * A x.1 y.1 * B x.2 y.2

theorem gradedKron_def (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB A B =
      fun x y ↦ ((Superalgebra.koszulSign pB (parityIdx M y.1) : ℤ) : ℂ) * A x.1 y.1 * B x.2 y.2 :=
  rfl

@[simp] theorem gradedKron_apply (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) (x y : Fin (M + N) × Fin (M + N)) :
    gradedKron M pB A B x y =
      ((Superalgebra.koszulSign pB (parityIdx M y.1) : ℤ) : ℂ) * A x.1 y.1 * B x.2 y.2 :=
  rfl

theorem gradedKron_one_one (M N : ℕ) :
    gradedKron M (N := N) 0 1 1 = 1 := by
  ext ⟨a, c⟩ ⟨b, d⟩
  by_cases hab : a = b <;> by_cases hcd : c = d
  · subst hab hcd; simp
  · simp [hab, hcd]
  · simp [hab, hcd]
  · simp [hab, hcd]

theorem gradedKron_zero_left (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB 0 B = 0 := by
  ext x y; simp

theorem gradedKron_zero_right (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB A 0 = 0 := by
  ext x y; simp

theorem gradedKron_add_left (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A₁ A₂ B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB (A₁ + A₂) B = gradedKron M pB A₁ B + gradedKron M pB A₂ B := by
  ext x y; simp only [gradedKron_apply, Matrix.add_apply]; ring

theorem gradedKron_add_right (M : ℕ) {N : ℕ} (pB : ZMod 2)
    (A B₁ B₂ : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB A (B₁ + B₂) = gradedKron M pB A B₁ + gradedKron M pB A B₂ := by
  ext x y; simp only [gradedKron_apply, Matrix.add_apply]; ring

theorem gradedKron_smul_left (M : ℕ) {N : ℕ} (pB : ZMod 2) (c : ℂ)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB (c • A) B = c • gradedKron M pB A B := by
  ext x y; simp only [gradedKron_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem gradedKron_smul_right (M : ℕ) {N : ℕ} (pB : ZMod 2) (c : ℂ)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    gradedKron M pB A (c • B) = c • gradedKron M pB A B := by
  ext x y; simp only [gradedKron_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem gradedKron_mul {M N : ℕ} {pB pA' pB' : ZMod 2}
    {A B A' B' : Matrix (Fin (M + N)) (Fin (M + N)) ℂ}
    (hA' : A' ∈ glMNGrading M N pA') :
    gradedKron M pB A B * gradedKron M pB' A' B' =
      ((Superalgebra.koszulSign pB pA' : ℤ) : ℂ) •
        gradedKron M (pB + pB') (A * A') (B * B') := by
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, gradedKron_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hterm : ∀ e f : Fin (M + N),
      (((Superalgebra.koszulSign pB (parityIdx M e) : ℤ) : ℂ) * A a e * B c f) *
        (((Superalgebra.koszulSign pB' (parityIdx M b) : ℤ) : ℂ) * A' e b * B' f d) =
      (((Superalgebra.koszulSign pB pA' : ℤ) : ℂ) *
        (((Superalgebra.koszulSign (pB + pB') (parityIdx M b) : ℤ) : ℂ) *
          (A a e * A' e b) * (B c f * B' f d))) := by
    intro e f
    by_cases he : parityIdx M e + parityIdx M b = pA'
    · have hep : parityIdx M e = pA' + parityIdx M b := by
        calc parityIdx M e = parityIdx M e + (parityIdx M b + parityIdx M b) := by
              rw [parityIdx_add_self, add_zero]
          _ = (parityIdx M e + parityIdx M b) + parityIdx M b := (add_assoc _ _ _).symm
          _ = pA' + parityIdx M b := by rw [he]
      rw [hep, Superalgebra.koszulSign_add_right, Superalgebra.koszulSign_add_left]
      push_cast
      ring
    · rw [(mem_glMNGrading_iff M N).mp hA' e b he]
      ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]

/-- Underlying `ℂ`-linear map of `superTensorToMatrix`. -/
noncomputable def superTensorToMatrixLinear (M N : ℕ) :
    Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N) →ₗ[ℂ]
      Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  let bilin : Matrix (Fin (M + N)) (Fin (M + N)) ℂ →ₗ[ℂ]
      Matrix (Fin (M + N)) (Fin (M + N)) ℂ →ₗ[ℂ]
      Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
    { toFun := fun A ↦
        { toFun := fun B ↦
            gradedKron M 0 A (Superalgebra.proj (glMNGrading M N) 0 B) +
              gradedKron M 1 A (Superalgebra.proj (glMNGrading M N) 1 B)
          map_add' := fun B₁ B₂ ↦ by
            simp only [map_add, gradedKron_add_right]
            abel
          map_smul' := fun c B ↦ by
            simp only [map_smul, gradedKron_smul_right, RingHom.id_apply, smul_add] }
      map_add' := fun A₁ A₂ ↦ by
        ext1 B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, gradedKron_add_left]
        abel
      map_smul' := fun c A ↦ by
        ext1 B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          gradedKron_smul_left, smul_add] }
  let equiv :=
    Superalgebra.SuperTensorProduct.toTensorLinearEquiv (glMNGrading M N) (glMNGrading M N)
  (TensorProduct.lift bilin).comp equiv.toLinearMap

private lemma superTensorToMatrixLinear_tmul (M N : ℕ)
    (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :
    superTensorToMatrixLinear M N
        (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N) A B) =
      gradedKron M 0 A (Superalgebra.proj (glMNGrading M N) 0 B) +
        gradedKron M 1 A (Superalgebra.proj (glMNGrading M N) 1 B) :=
  rfl

/-- Canonical `ℂ`-algebra homomorphism from the Koszul super-tensor product
`Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N)` to the tensor-square
matrix algebra `Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ`. -/
noncomputable def superTensorToMatrix (M N : ℕ) :
    Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N) →ₐ[ℂ]
      Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ where
  toFun := superTensorToMatrixLinear M N
  map_one' := by
    change superTensorToMatrixLinear M N
      (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N) 1 1) = 1
    rw [superTensorToMatrixLinear_tmul,
      Superalgebra.proj_of_mem_same (glMNGrading M N) (SetLike.one_mem_graded _),
      Superalgebra.proj_of_mem_ne (glMNGrading M N) (SetLike.one_mem_graded _) (by decide),
      gradedKron_zero_right, add_zero, gradedKron_one_one]
  map_mul' x y := by
    change superTensorToMatrixLinear M N (x * y) =
      superTensorToMatrixLinear M N x * superTensorToMatrixLinear M N y
    refine Superalgebra.SuperTensorProduct.inductionOn x
      (fun a₁ b₁ ↦ Superalgebra.SuperTensorProduct.inductionOn y (fun a₂ b₂ ↦ ?_)
        fun _ _ hp hq ↦ by simp only [mul_add, map_add, hp, hq])
      fun _ _ hp hq ↦ by simp only [add_mul, map_add, hp, hq]
    refine DirectSum.Decomposition.inductionOn (glMNGrading M N) (by simp) (fun {p₁} u₁ ↦ ?_)
      (fun _ _ hp hq ↦ by
        simp only [Superalgebra.SuperTensorProduct.tmul_add, add_mul, map_add, hp, hq]) b₁
    refine DirectSum.Decomposition.inductionOn (glMNGrading M N) (by simp) (fun {p₂} v₂ ↦ ?_)
      (fun _ _ hp hq ↦ by
        simp only [Superalgebra.SuperTensorProduct.add_tmul, mul_add, map_add, hp, hq]) a₂
    refine DirectSum.Decomposition.inductionOn (glMNGrading M N) (by simp) (fun {q₂} w₂ ↦ ?_)
      (fun _ _ hp hq ↦ by
        simp only [Superalgebra.SuperTensorProduct.tmul_add, mul_add, map_add, hp, hq]) b₂
    have hm_u : (u₁ : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈ glMNGrading M N p₁ := u₁.2
    have hm_v : (v₂ : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈ glMNGrading M N p₂ := v₂.2
    have hm_w : (w₂ : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈ glMNGrading M N q₂ := w₂.2
    have hm_uw : (u₁ : Matrix _ _ ℂ) * (w₂ : Matrix _ _ ℂ) ∈ glMNGrading M N (p₁ + q₂) :=
      SetLike.mul_mem_graded hm_u hm_w
    have hEval : ∀ (p : ZMod 2) (A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ),
        B ∈ glMNGrading M N p →
        superTensorToMatrixLinear M N
          (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N) A B) =
          gradedKron M p A B := by
      intro p A B hB
      rw [superTensorToMatrixLinear_tmul]
      rcases Superalgebra.eq_zero_or_eq_one p with rfl | rfl
      · rw [Superalgebra.proj_of_mem_same _ hB, Superalgebra.proj_of_mem_ne _ hB (by decide),
          gradedKron_zero_right, add_zero]
      · rw [Superalgebra.proj_of_mem_ne _ hB (by decide), Superalgebra.proj_of_mem_same _ hB,
          gradedKron_zero_right, zero_add]
    rw [Superalgebra.SuperTensorProduct.tmul_mul_tmul_of_mem hm_u hm_v,
      hEval p₁ _ _ hm_u, hEval q₂ _ _ hm_w, gradedKron_mul hm_v]
    rcases Int.units_eq_one_or (Superalgebra.koszulSign p₁ p₂) with h | h
    · rw [h, one_smul, hEval (p₁ + q₂) _ _ hm_uw]; simp
    · rw [h, Units.neg_smul, one_smul, map_neg, hEval (p₁ + q₂) _ _ hm_uw]; simp
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    change superTensorToMatrixLinear M N
        (algebraMap ℂ (Superalgebra.SuperTensorProduct ℂ (glMNGrading M N) (glMNGrading M N)) c) =
      algebraMap ℂ _ c
    rw [Superalgebra.SuperTensorProduct.algebraMap_apply, superTensorToMatrixLinear_tmul,
      Superalgebra.proj_of_mem_same (glMNGrading M N) (SetLike.one_mem_graded _),
      Superalgebra.proj_of_mem_ne (glMNGrading M N) (SetLike.one_mem_graded _) (by decide),
      gradedKron_zero_right, add_zero, Algebra.algebraMap_eq_smul_one c, gradedKron_smul_left,
      gradedKron_one_one, Algebra.algebraMap_eq_smul_one c]

theorem superTensorToMatrix_tmul_of_mem {M N : ℕ} {pB : ZMod 2}
    {A B : Matrix (Fin (M + N)) (Fin (M + N)) ℂ} (hB : B ∈ glMNGrading M N pB) :
    superTensorToMatrix M N
        (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N) A B) =
      gradedKron M pB A B := by
  have hcoe : ⇑(superTensorToMatrix M N) = ⇑(superTensorToMatrixLinear M N) := rfl
  rw [hcoe, superTensorToMatrixLinear_tmul]
  rcases Superalgebra.eq_zero_or_eq_one pB with rfl | rfl
  · rw [Superalgebra.proj_of_mem_same _ hB, Superalgebra.proj_of_mem_ne _ hB (by decide),
      gradedKron_zero_right, add_zero]
  · rw [Superalgebra.proj_of_mem_ne _ hB (by decide), Superalgebra.proj_of_mem_same _ hB,
      gradedKron_zero_right, zero_add]

/-! ### Tensor-square generators and commutator/Serre helpers -/

/-- Tensor-square raising matrix `ρ^{⊗2}(E_i) = E_i ⊗̂ k_i + 1 ⊗̂ E_i`. -/
noncomputable def rhoSqE (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
    gradedKron M (rootParity M N (simpleLatticeRoot i)) 1 (fundE M N i)

/-- Tensor-square lowering matrix `ρ^{⊗2}(F_i) = F_i ⊗̂ 1 + k_i⁻¹ ⊗̂ F_i`. -/
noncomputable def rhoSqF (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  gradedKron M 0 (fundF M N i) 1 +
    gradedKron M (rootParity M N (simpleLatticeRoot i))
      (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i)

/-- Tensor-square Cartan matrix `ρ^{⊗2}(q^X) = q^X ⊗̂ q^X`. -/
noncomputable def rhoSqK (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    Matrix (Fin (M + N) × Fin (M + N)) (Fin (M + N) × Fin (M + N)) ℂ :=
  gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X)

theorem rhoSqE_def (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqE ħ i = gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
      gradedKron M (rootParity M N (simpleLatticeRoot i)) 1 (fundE M N i) := rfl

theorem rhoSqF_def (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqF ħ i = gradedKron M 0 (fundF M N i) 1 +
      gradedKron M (rootParity M N (simpleLatticeRoot i))
        (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i) := rfl

theorem rhoSqK_def (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    rhoSqK ħ X = gradedKron M 0 (fundK ħ M N X) (fundK ħ M N X) := rfl

theorem rhoSqE_eq_superTensorToMatrix (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqE ħ i = superTensorToMatrix M N
      (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N)
          (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
        Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N)
          1 (fundE M N i)) := by
  rw [map_add, superTensorToMatrix_tmul_of_mem (fundK_mem_glMNGrading ħ M N _),
    superTensorToMatrix_tmul_of_mem (fundE_mem_glMNGrading M N i), rhoSqE]

theorem rhoSqF_eq_superTensorToMatrix (ħ : ℂ) {M N : ℕ} (i : Fin (M + N - 1)) :
    rhoSqF ħ i = superTensorToMatrix M N
      (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N)
          (fundF M N i) 1 +
        Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N)
          (fundK ħ M N (-cartanCoroot M N i)) (fundF M N i)) := by
  rw [map_add, superTensorToMatrix_tmul_of_mem (SetLike.one_mem_graded _),
    superTensorToMatrix_tmul_of_mem (fundF_mem_glMNGrading M N i), rhoSqF]

theorem rhoSqK_eq_superTensorToMatrix (ħ : ℂ) {M N : ℕ} (X : Cartan M N) :
    rhoSqK ħ X = superTensorToMatrix M N
      (Superalgebra.SuperTensorProduct.tmul (glMNGrading M N) (glMNGrading M N)
        (fundK ħ M N X) (fundK ħ M N X)) := by
  rw [superTensorToMatrix_tmul_of_mem (fundK_mem_glMNGrading ħ M N X), rhoSqK]

theorem one_mem_glMNGrading (M N : ℕ) :
    (1 : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈ glMNGrading M N 0 :=
  SetLike.one_mem_graded _

theorem koszulSign_self_simple {M N : ℕ} (i : Fin (M + N - 1)) :
    Superalgebra.koszulSign (rootParity M N (simpleLatticeRoot i))
      (rootParity M N (simpleLatticeRoot i)) =
      if i.val + 1 = M then (-1 : Units ℤ) else 1 := by
  rw [rootParity_simple]
  split_ifs <;> decide

theorem fundK_cartanCoroot_mul_fundE (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1)) :
    fundK ħ M N (cartanCoroot M N i) * fundE M N j =
      qPow ħ (rootBilin M N (simpleLatticeRoot j) (simpleLatticeRoot i) : ℂ) •
        (fundE M N j * fundK ħ M N (cartanCoroot M N i)) := by
  rw [fundK_mul_fundE, apply_cartanCoroot, ← rootToWeight_simple, ← rootToWeight_simple,
    bilinForm_rootToWeight]

theorem fundK_neg_cartanCoroot_mul_fundF (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1)) :
    fundK ħ M N (-cartanCoroot M N i) * fundF M N j =
      qPow ħ (rootBilin M N (simpleLatticeRoot j) (simpleLatticeRoot i) : ℂ) •
        (fundF M N j * fundK ħ M N (-cartanCoroot M N i)) := by
  rw [fundK_mul_fundF, map_neg, neg_neg, apply_cartanCoroot, ← rootToWeight_simple,
    ← rootToWeight_simple, bilinForm_rootToWeight]

theorem fundE_mul_fundK_neg_cartanCoroot (ħ : ℂ) {M N : ℕ} (i j : Fin (M + N - 1)) :
    fundE M N i * fundK ħ M N (-cartanCoroot M N j) =
      qPow ħ (rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) : ℂ) •
        (fundK ħ M N (-cartanCoroot M N j) * fundE M N i) := by
  have h := fundK_mul_fundE ħ (-cartanCoroot M N j) i
  rw [map_neg, apply_cartanCoroot, ← rootToWeight_simple, ← rootToWeight_simple,
    bilinForm_rootToWeight] at h
  calc fundE M N i * fundK ħ M N (-cartanCoroot M N j)
      = qPow ħ (rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) : ℂ) •
          qPow ħ (-(rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) : ℂ)) •
          (fundE M N i * fundK ħ M N (-cartanCoroot M N j)) := by
        rw [smul_smul, ← qPow_add, add_neg_cancel, qPow_zero, one_smul]
    _ = qPow ħ (rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) : ℂ) •
          (fundK ħ M N (-cartanCoroot M N j) * fundE M N i) := by rw [← h]

theorem dIdx_eq_succ_of_ne_M {M N : ℕ} (i : Fin (M + N - 1)) (hiM : i.val + 1 ≠ M) :
    dIdx M (⟨i.val + 1, by omega⟩ : Fin (M + N)) =
      dIdx M (⟨i.val, by omega⟩ : Fin (M + N)) := by
  by_cases h : i.val < M
  · rw [dIdx_of_lt (by dsimp; omega), dIdx_of_lt h]
  · rw [dIdx_of_le (by dsimp; omega), dIdx_of_le (Nat.not_lt.mp h)]

theorem fundE_cubic_zero {M N : ℕ} (i j : Fin (M + N - 1)) :
    fundE M N i * fundE M N j * fundE M N i = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [fundE_mul]
  split_ifs with hij
  · rw [fundE_def, matUnit_mul]
    have hne : (⟨j.val + 1, by omega⟩ : Fin (M + N)) ≠ ⟨i.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [hne]
  · simp

theorem fundF_cubic_zero {M N : ℕ} (i j : Fin (M + N - 1)) :
    fundF M N i * fundF M N j * fundF M N i = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [fundF_mul]
  split_ifs with hji
  · rw [fundF_def, matUnit_mul]
    have hne : (⟨j.val, by omega⟩ : Fin (M + N)) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [hne]
  · simp

theorem rhoSq_ef_comm {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i j : Fin (M + N - 1)) :
    qSupercommAt ħ M N (simpleLatticeRoot i) (-simpleLatticeRoot j) (rhoSqE ħ i) (rhoSqF ħ j) =
      if i = j then
        (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)) -
          (qParam ħ M (⟨i.val, by omega⟩ : Fin (M + N)))⁻¹)⁻¹ •
          (rhoSqK ħ (cartanCoroot M N i) - rhoSqK ħ (-cartanCoroot M N i))
      else 0 := by
  set pi := rootParity M N (simpleLatticeRoot i)
  set pj := rootParity M N (simpleLatticeRoot j)
  set ε : ℂ := ((Superalgebra.koszulSign pi pj : ℤ) : ℂ)
  rw [qSupercommAt_def, qSupercommCoeff_pos_neg ħ (zero_rootLt_simple i) (neg_simple_rootLt_zero j),
    rootParity_neg]
  change rhoSqE ħ i * rhoSqF ħ j - ε • (rhoSqF ħ j * rhoSqE ħ i) = _
  have hEF1 : gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
      gradedKron M 0 (fundF M N j) 1 =
      gradedKron M 0 (fundE M N i * fundF M N j) (fundK ħ M N (cartanCoroot M N i)) := by
    rw [gradedKron_mul (fundF_mem_glMNGrading M N j)]; simp
  have hEF2 : gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) *
      gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) =
      gradedKron M pj (fundE M N i * fundK ħ M N (-cartanCoroot M N j))
        (fundK ħ M N (cartanCoroot M N i) * fundF M N j) := by
    rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _)]; simp
  have hEF3 : gradedKron M pi 1 (fundE M N i) * gradedKron M 0 (fundF M N j) 1 =
      ε • gradedKron M pi (fundF M N j) (fundE M N i) := by
    rw [gradedKron_mul (fundF_mem_glMNGrading M N j)]; simp [ε, pi, pj]
  have hEF4 : gradedKron M pi 1 (fundE M N i) *
      gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) =
      gradedKron M (pi + pj) (fundK ħ M N (-cartanCoroot M N j))
        (fundE M N i * fundF M N j) := by
    rw [gradedKron_mul (fundK_mem_glMNGrading ħ M N _)]; simp
  have hFE1 : gradedKron M 0 (fundF M N j) 1 *
      gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) =
      gradedKron M 0 (fundF M N j * fundE M N i) (fundK ħ M N (cartanCoroot M N i)) := by
    rw [gradedKron_mul (fundE_mem_glMNGrading M N i)]; simp
  have hFE2 : gradedKron M 0 (fundF M N j) 1 * gradedKron M pi 1 (fundE M N i) =
      gradedKron M pi (fundF M N j) (fundE M N i) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hFE3 : gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) *
      gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) =
      ε • gradedKron M pj (fundK ħ M N (-cartanCoroot M N j) * fundE M N i)
        (fundF M N j * fundK ħ M N (cartanCoroot M N i)) := by
    rw [gradedKron_mul (fundE_mem_glMNGrading M N i), Superalgebra.koszulSign_comm pj pi]
    simp [ε, pi, pj]
  have hFE4 : gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j) *
      gradedKron M pi 1 (fundE M N i) =
      gradedKron M (pi + pj) (fundK ħ M N (-cartanCoroot M N j))
        (fundF M N j * fundE M N i) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), add_comm pj pi]; simp
  have hcross : gradedKron M pj (fundE M N i * fundK ħ M N (-cartanCoroot M N j))
        (fundK ħ M N (cartanCoroot M N i) * fundF M N j) =
      ε • (ε • gradedKron M pj (fundK ħ M N (-cartanCoroot M N j) * fundE M N i)
        (fundF M N j * fundK ħ M N (cartanCoroot M N i))) := by
    have hε2 : ε * ε = 1 := by
      dsimp [ε]
      rcases Superalgebra.eq_zero_or_eq_one pi with h1 | h1 <;>
        rcases Superalgebra.eq_zero_or_eq_one pj with h2 | h2 <;>
        simp [h1, h2]
    rw [smul_smul, hε2, one_smul, fundE_mul_fundK_neg_cartanCoroot, fundK_mul_fundF,
      apply_cartanCoroot, ← rootToWeight_simple, ← rootToWeight_simple, bilinForm_rootToWeight,
      rootBilin_comm M N (simpleLatticeRoot j) (simpleLatticeRoot i), gradedKron_smul_left,
      gradedKron_smul_right, smul_smul, ← qPow_add, add_neg_cancel, qPow_zero, one_smul]
  have hfund := fund_ef_comm hq i j
  rw [qSupercommAt_def, qSupercommCoeff_pos_neg ħ (zero_rootLt_simple i) (neg_simple_rootLt_zero j),
    rootParity_neg] at hfund
  change fundE M N i * fundF M N j - ε • (fundF M N j * fundE M N i) = _ at hfund
  change (gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
      gradedKron M pi 1 (fundE M N i)) *
    (gradedKron M 0 (fundF M N j) 1 +
      gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j)) -
    ε • ((gradedKron M 0 (fundF M N j) 1 +
      gradedKron M pj (fundK ħ M N (-cartanCoroot M N j)) (fundF M N j)) *
      (gradedKron M 0 (fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
        gradedKron M pi 1 (fundE M N i))) = _
  simp only [add_mul, mul_add, smul_add, hEF1, hEF2, hEF3, hEF4, hFE1, hFE2, hFE3, hFE4, hcross]
  have hlin :
      (gradedKron M 0 (fundE M N i * fundF M N j) (fundK ħ M N (cartanCoroot M N i)) +
        ε • gradedKron M pi (fundF M N j) (fundE M N i) +
        (ε • (ε • gradedKron M pj (fundK ħ M N (-cartanCoroot M N j) * fundE M N i)
            (fundF M N j * fundK ħ M N (cartanCoroot M N i))) +
          gradedKron M (pi + pj) (fundK ħ M N (-cartanCoroot M N j))
            (fundE M N i * fundF M N j))) -
      (ε • gradedKron M 0 (fundF M N j * fundE M N i) (fundK ħ M N (cartanCoroot M N i)) +
        ε • (ε • gradedKron M pj (fundK ħ M N (-cartanCoroot M N j) * fundE M N i)
            (fundF M N j * fundK ħ M N (cartanCoroot M N i))) +
        (ε • gradedKron M pi (fundF M N j) (fundE M N i) +
          ε • gradedKron M (pi + pj) (fundK ħ M N (-cartanCoroot M N j))
            (fundF M N j * fundE M N i))) =
      gradedKron M 0 (fundE M N i * fundF M N j - ε • (fundF M N j * fundE M N i))
        (fundK ħ M N (cartanCoroot M N i)) +
      gradedKron M (pi + pj) (fundK ħ M N (-cartanCoroot M N j))
        (fundE M N i * fundF M N j - ε • (fundF M N j * fundE M N i)) := by
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [sub_eq_add_neg, gradedKron_add_left, gradedKron_add_right, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, gradedKron_apply]
    ring
  rw [hlin, hfund]
  by_cases hij : i = j
  · subst hij
    have hpp : pi + pj = 0 := by
      dsimp [pi, pj]
      rcases Superalgebra.eq_zero_or_eq_one (rootParity M N (simpleLatticeRoot i)) with h | h <;>
        rw [h] <;> decide
    rw [hpp]
    simp only [↓reduceIte, gradedKron_smul_left, gradedKron_smul_right, rhoSqK]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [sub_eq_add_neg, gradedKron_add_left, gradedKron_add_right, Matrix.add_apply,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, gradedKron_apply]
    ring
  · simp [hij, gradedKron_zero_left, gradedKron_zero_right]

private lemma cubic_serre_tensor_e {M N : ℕ} {py : ZMod 2} {q t : ℂ} (hq0 : q ≠ 0)
    (hqt : q + q⁻¹ = t)
    {x y hx hy : Matrix (Fin (M + N)) (Fin (M + N)) ℂ}
    (hx_gr : x ∈ glMNGrading M N 0) (hy_gr : y ∈ glMNGrading M N py)
    (hxx : x * x = 0) (hxyx : x * y * x = 0)
    (hhx_x : hx * x = (q * q) • (x * hx)) (hhx_y : hx * y = q⁻¹ • (y * hx))
    (hhy_x : hy * x = q⁻¹ • (x * hy)) (hh_comm : hx * hy = hy * hx) :
    let X := gradedKron M 0 x hx + gradedKron M 0 1 x
    let Y := gradedKron M 0 y hy + gradedKron M py 1 y
    X * X * Y - t • (X * Y * X) + Y * X * X = 0 := by
  intro X Y
  set A := gradedKron M 0 x hx
  set B := gradedKron M 0 1 x
  set C := gradedKron M 0 y hy
  set D := gradedKron M py 1 y
  have hAA : A * A = 0 := by
    rw [gradedKron_mul hx_gr, hxx, gradedKron_zero_left, smul_zero]
  have hBB : B * B = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), hxx, gradedKron_zero_right, smul_zero]
  have hACA : A * C * A = 0 := by
    rw [gradedKron_mul hy_gr, smul_mul_assoc, gradedKron_mul hx_gr]
    simp [hxyx, gradedKron_zero_left]
  have hBDB : B * D * B = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), smul_mul_assoc,
      gradedKron_mul (one_mem_glMNGrading M N)]
    simp [hxyx, gradedKron_zero_right]
  have hAC : A * C = gradedKron M 0 (x * y) (hx * hy) := by
    rw [gradedKron_mul hy_gr]; simp
  have hBC : B * C = gradedKron M 0 y (x * hy) := by
    rw [gradedKron_mul hy_gr]; simp
  have hAD : A * D = gradedKron M py x (hx * y) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hBD : B * D = gradedKron M py 1 (x * y) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hCA : C * A = gradedKron M 0 (y * x) (hy * hx) := by
    rw [gradedKron_mul hx_gr]; simp
  have hCB : C * B = gradedKron M 0 y (hy * x) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hDA : D * A = gradedKron M py x (y * hx) := by
    rw [gradedKron_mul hx_gr]; simp
  have hDB : D * B = gradedKron M py 1 (y * x) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hAB : A * B = gradedKron M 0 x (hx * x) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hBA : B * A = gradedKron M 0 x (x * hx) := by
    rw [gradedKron_mul hx_gr]; simp
  set T₁ := gradedKron M 0 (x * y) (x * hx * hy)
  set T₂ := gradedKron M 0 (y * x) (x * hx * hy)
  set T₃ := gradedKron M py x (x * y * hx)
  set T₄ := gradedKron M py x (y * x * hx)
  have mABC : A * B * C = (q * q) • T₁ := by
    rw [hAB, gradedKron_mul hy_gr, hhx_x, smul_mul_assoc, gradedKron_smul_right]
    simp [T₁, mul_assoc]
  have mBAC : B * A * C = T₁ := by
    rw [hBA, gradedKron_mul hy_gr]; simp [T₁, mul_assoc]
  have mACB : A * C * B = q • T₁ := by
    rw [hAC, gradedKron_mul (one_mem_glMNGrading M N), mul_assoc hx, hhy_x, mul_smul_comm,
      ← mul_assoc hx x hy, hhx_x, smul_mul_assoc, smul_smul, show q⁻¹ * (q * q) = q by field_simp,
      gradedKron_smul_right]
    simp [T₁, mul_assoc]
  have mBCA : B * C * A = T₂ := by
    rw [hBC, gradedKron_mul hx_gr, mul_assoc x, ← hh_comm]; simp [T₂, mul_assoc]
  have mCAB : C * A * B = q • T₂ := by
    rw [hCA, gradedKron_mul (one_mem_glMNGrading M N), ← hh_comm, mul_assoc hx, hhy_x,
      mul_smul_comm, ← mul_assoc hx x hy, hhx_x, smul_mul_assoc, smul_smul,
      show q⁻¹ * (q * q) = q by field_simp, gradedKron_smul_right]
    simp [T₂, mul_assoc]
  have mCBA : C * B * A = q⁻¹ • T₂ := by
    rw [hCB, gradedKron_mul hx_gr, hhy_x, smul_mul_assoc, mul_assoc x, ← hh_comm,
      gradedKron_smul_right]
    simp [T₂, mul_assoc]
  have mABD : A * B * D = q • T₃ := by
    rw [hAB, gradedKron_mul (one_mem_glMNGrading M N), hhx_x, smul_mul_assoc, mul_assoc, hhx_y,
      mul_smul_comm, smul_smul, show q * q * q⁻¹ = q by field_simp, gradedKron_smul_right]
    simp [T₃, mul_assoc]
  have mBAD : B * A * D = q⁻¹ • T₃ := by
    rw [hBA, gradedKron_mul (one_mem_glMNGrading M N), mul_assoc, hhx_y, mul_smul_comm,
      gradedKron_smul_right]
    simp [T₃, mul_assoc]
  have mADB : A * D * B = q • T₄ := by
    rw [hAD, gradedKron_mul (one_mem_glMNGrading M N), hhx_y, smul_mul_assoc, mul_assoc, hhx_x,
      mul_smul_comm, smul_smul, show q⁻¹ * (q * q) = q by field_simp, gradedKron_smul_right]
    simp [T₄, mul_assoc]
  have mBDA : B * D * A = T₃ := by
    rw [hBD, gradedKron_mul hx_gr]; simp [T₃, mul_assoc]
  have mDAB : D * A * B = (q * q) • T₄ := by
    rw [hDA, gradedKron_mul (one_mem_glMNGrading M N), mul_assoc, hhx_x, mul_smul_comm,
      gradedKron_smul_right]
    simp [T₄, mul_assoc]
  have mDBA : D * B * A = T₄ := by
    rw [hDB, gradedKron_mul hx_gr]; simp [T₄, mul_assoc]
  have hexp : X * X * Y - t • (X * Y * X) + Y * X * X =
      (A * B * C + B * A * C - t • (A * C * B)) +
      (C * A * B + C * B * A - t • (B * C * A)) +
      (A * B * D + B * A * D - t • (B * D * A)) +
      (D * A * B + D * B * A - t • (A * D * B)) := by
    have hADA : A * D * A = 0 := by
      rw [hAD, gradedKron_mul hx_gr, hxx, gradedKron_zero_left, smul_zero]
    have hBCB : B * C * B = 0 := by
      rw [hBC, gradedKron_mul (one_mem_glMNGrading M N), mul_assoc x hy x, hhy_x, mul_smul_comm,
        ← mul_assoc x x hy, hxx, zero_mul, smul_zero, gradedKron_zero_right, smul_zero]
    have hX : X = A + B := rfl
    have hY : Y = C + D := rfl
    rw [hX, hY]
    simp only [add_mul, mul_add, smul_add]
    simp only [hAA, hBB, hACA, hBDB, hADA, hBCB, zero_mul, smul_zero, add_zero, zero_add]
    have h1 : C * A * A = 0 := by rw [mul_assoc, hAA, mul_zero]
    have h2 : D * A * A = 0 := by rw [mul_assoc, hAA, mul_zero]
    have h3 : C * B * B = 0 := by rw [mul_assoc, hBB, mul_zero]
    have h4 : D * B * B = 0 := by rw [mul_assoc, hBB, mul_zero]
    simp only [h1, h2, h3, h4, add_zero, zero_add]
    abel
  rw [hexp, mABC, mBAC, mACB, mBCA, mCAB, mCBA, mABD, mBAD, mADB, mBDA, mDAB, mDBA]
  have c1 : q * q + 1 - t * q = 0 := by rw [← hqt]; field_simp; ring
  have c2 : q + q⁻¹ - t = 0 := by rw [← hqt]; ring
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  linear_combination (T₁ (a, c) (b, d) + T₄ (a, c) (b, d)) * c1 +
    (T₂ (a, c) (b, d) + T₃ (a, c) (b, d)) * c2

private lemma cubic_serre_tensor_f {M N : ℕ} {py : ZMod 2} {q t : ℂ} (hq0 : q ≠ 0)
    (hqt : q + q⁻¹ = t)
    {x y hxInv hyInv : Matrix (Fin (M + N)) (Fin (M + N)) ℂ}
    (hx_gr : x ∈ glMNGrading M N 0) (hy_gr : y ∈ glMNGrading M N py)
    (hhx_gr : hxInv ∈ glMNGrading M N 0) (hhy_gr : hyInv ∈ glMNGrading M N 0)
    (hxx : x * x = 0) (hxyx : x * y * x = 0)
    (hhx_x : hxInv * x = (q * q) • (x * hxInv)) (hhx_y : hxInv * y = q⁻¹ • (y * hxInv))
    (hhy_x : hyInv * x = q⁻¹ • (x * hyInv)) (hh_comm : hxInv * hyInv = hyInv * hxInv) :
    let X := gradedKron M 0 x 1 + gradedKron M 0 hxInv x
    let Y := gradedKron M 0 y 1 + gradedKron M py hyInv y
    X * X * Y - t • (X * Y * X) + Y * X * X = 0 := by
  intro X Y
  set A := gradedKron M 0 x 1
  set B := gradedKron M 0 hxInv x
  set C := gradedKron M 0 y 1
  set D := gradedKron M py hyInv y
  have hAA : A * A = 0 := by
    rw [gradedKron_mul hx_gr, hxx, gradedKron_zero_left, smul_zero]
  have hBB : B * B = 0 := by
    rw [gradedKron_mul hhx_gr, hxx, gradedKron_zero_right, smul_zero]
  have hACA : A * C * A = 0 := by
    rw [gradedKron_mul hy_gr, smul_mul_assoc, gradedKron_mul hx_gr]
    simp [hxyx, gradedKron_zero_left]
  have hBDB : B * D * B = 0 := by
    rw [gradedKron_mul hhy_gr, smul_mul_assoc, gradedKron_mul hhx_gr]
    simp [hxyx, gradedKron_zero_right]
  have hAC : A * C = gradedKron M 0 (x * y) 1 := by
    rw [gradedKron_mul hy_gr]; simp
  have hBC : B * C = gradedKron M 0 (hxInv * y) x := by
    rw [gradedKron_mul hy_gr]; simp
  have hAD : A * D = gradedKron M py (x * hyInv) y := by
    rw [gradedKron_mul hhy_gr]; simp
  have hBD : B * D = gradedKron M py (hxInv * hyInv) (x * y) := by
    rw [gradedKron_mul hhy_gr]; simp
  have hCA : C * A = gradedKron M 0 (y * x) 1 := by
    rw [gradedKron_mul hx_gr]; simp
  have hCB : C * B = gradedKron M 0 (y * hxInv) x := by
    rw [gradedKron_mul hhx_gr]; simp
  have hDA : D * A = gradedKron M py (hyInv * x) y := by
    rw [gradedKron_mul hx_gr]; simp
  have hDB : D * B = gradedKron M py (hyInv * hxInv) (y * x) := by
    rw [gradedKron_mul hhx_gr]; simp
  have hAB : A * B = gradedKron M 0 (x * hxInv) x := by
    rw [gradedKron_mul hhx_gr]; simp
  have hBA : B * A = gradedKron M 0 (hxInv * x) x := by
    rw [gradedKron_mul hx_gr]; simp
  set T₁ := gradedKron M 0 (x * y * hxInv) x
  set T₂ := gradedKron M 0 (y * x * hxInv) x
  set T₃ := gradedKron M py (x * hxInv * hyInv) (x * y)
  set T₄ := gradedKron M py (x * hxInv * hyInv) (y * x)
  have mABC : A * B * C = q⁻¹ • T₁ := by
    rw [hAB, gradedKron_mul hy_gr, mul_assoc x, hhx_y, mul_smul_comm, gradedKron_smul_left]
    simp [T₁, mul_assoc]
  have mBAC : B * A * C = q • T₁ := by
    rw [hBA, gradedKron_mul hy_gr, hhx_x, smul_mul_assoc, mul_assoc x, hhx_y, mul_smul_comm,
      smul_smul, show q * q * q⁻¹ = q by field_simp, gradedKron_smul_left]
    simp [T₁, mul_assoc]
  have mACB : A * C * B = T₁ := by
    rw [hAC, gradedKron_mul hhx_gr]; simp [T₁, mul_assoc]
  have mBCA : B * C * A = q • T₂ := by
    rw [hBC, gradedKron_mul hx_gr, hhx_y, smul_mul_assoc, mul_assoc, hhx_x, mul_smul_comm,
      smul_smul, show q⁻¹ * (q * q) = q by field_simp, gradedKron_smul_left]
    simp [T₂, mul_assoc]
  have mCAB : C * A * B = T₂ := by
    rw [hCA, gradedKron_mul hhx_gr]; simp [T₂, mul_assoc]
  have mCBA : C * B * A = (q * q) • T₂ := by
    rw [hCB, gradedKron_mul hx_gr, mul_assoc, hhx_x, mul_smul_comm, gradedKron_smul_left]
    simp [T₂, mul_assoc]
  have mABD : A * B * D = T₃ := by
    rw [hAB, gradedKron_mul hhy_gr]; simp [T₃, mul_assoc]
  have mBAD : B * A * D = (q * q) • T₃ := by
    rw [hBA, gradedKron_mul hhy_gr, hhx_x, smul_mul_assoc, gradedKron_smul_left]
    simp [T₃, mul_assoc]
  have mADB : A * D * B = T₄ := by
    rw [hAD, gradedKron_mul hhx_gr, mul_assoc x, ← hh_comm]; simp [T₄, mul_assoc]
  have mBDA : B * D * A = q • T₃ := by
    rw [hBD, gradedKron_mul hx_gr, mul_assoc hxInv, hhy_x, mul_smul_comm,
      ← mul_assoc hxInv x hyInv, hhx_x, smul_mul_assoc, smul_smul,
      show q⁻¹ * (q * q) = q by field_simp, gradedKron_smul_left]
    simp [T₃, mul_assoc]
  have mDAB : D * A * B = q⁻¹ • T₄ := by
    rw [hDA, gradedKron_mul hhx_gr, hhy_x, smul_mul_assoc, mul_assoc, ← hh_comm,
      gradedKron_smul_left]
    simp [T₄, mul_assoc]
  have mDBA : D * B * A = q • T₄ := by
    rw [hDB, gradedKron_mul hx_gr, ← hh_comm, mul_assoc hxInv, hhy_x, mul_smul_comm,
      ← mul_assoc hxInv x hyInv, hhx_x, smul_mul_assoc, smul_smul,
      show q⁻¹ * (q * q) = q by field_simp, gradedKron_smul_left]
    simp [T₄, mul_assoc]
  have hexp : X * X * Y - t • (X * Y * X) + Y * X * X =
      (A * B * C + B * A * C - t • (A * C * B)) +
      (C * A * B + C * B * A - t • (B * C * A)) +
      (A * B * D + B * A * D - t • (B * D * A)) +
      (D * A * B + D * B * A - t • (A * D * B)) := by
    have hADA : A * D * A = 0 := by
      rw [hAD, gradedKron_mul hx_gr, mul_assoc x hyInv x, hhy_x, mul_smul_comm,
        ← mul_assoc x x hyInv, hxx, zero_mul, smul_zero, gradedKron_zero_left, smul_zero]
    have hBCB : B * C * B = 0 := by
      rw [hBC, gradedKron_mul hhx_gr, hxx, gradedKron_zero_right, smul_zero]
    have hX : X = A + B := rfl
    have hY : Y = C + D := rfl
    rw [hX, hY]
    simp only [add_mul, mul_add, smul_add]
    simp only [hAA, hBB, hACA, hBDB, hADA, hBCB, zero_mul, smul_zero, add_zero, zero_add]
    have h1 : C * A * A = 0 := by rw [mul_assoc, hAA, mul_zero]
    have h2 : D * A * A = 0 := by rw [mul_assoc, hAA, mul_zero]
    have h3 : C * B * B = 0 := by rw [mul_assoc, hBB, mul_zero]
    have h4 : D * B * B = 0 := by rw [mul_assoc, hBB, mul_zero]
    simp only [h1, h2, h3, h4, add_zero, zero_add]
    abel
  rw [hexp, mABC, mBAC, mACB, mBCA, mCAB, mCBA, mABD, mBAD, mADB, mBDA, mDAB, mDBA]
  have c1 : q * q + 1 - t * q = 0 := by rw [← hqt]; field_simp; ring
  have c2 : q + q⁻¹ - t = 0 := by rw [← hqt]; ring
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  linear_combination (T₂ (a, c) (b, d) + T₃ (a, c) (b, d)) * c1 +
    (T₁ (a, c) (b, d) + T₄ (a, c) (b, d)) * c2

theorem rhoSq_cubic_e_aux {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i j : Fin (M + N - 1))
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    rhoSqE ħ i * rhoSqE ħ i * rhoSqE ħ j -
      qNum ħ 2 • (rhoSqE ħ i * rhoSqE ħ j * rhoSqE ħ i) +
      rhoSqE ħ j * rhoSqE ħ i * rhoSqE ħ i = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  have hp0 : rootParity M N (simpleLatticeRoot i) = 0 := by simp [hiM]
  let i0 : Fin (M + N) := ⟨i.val, by omega⟩
  let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
  set q := qParam ħ M i0
  have hq0 : q ≠ 0 := qParam_ne_zero ħ M i0
  have hqt : q + q⁻¹ = qNum ħ 2 := qParam_add_inv hq M i0
  have hdi : dIdx M i1 = dIdx M i0 := dIdx_eq_succ_of_ne_M i hiM
  have hbil_ii : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) = 2 * dIdx M i0 := by
    rw [rootBilin_simple_self, show dIdx M ⟨i.val, by omega⟩ = dIdx M i0 from rfl,
      show dIdx M ⟨i.val + 1, by omega⟩ = dIdx M i1 from rfl, hdi]
    ring
  have hbil_ij : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = -dIdx M i0 := by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    rw [rootBilin_simple]
    rcases hadj with hij | hji
    · have hj_eq : (⟨j.val, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [i1]; omega)
      simp [hne, hij, hj_eq, hdi]
    · have hne' : i.val + 1 ≠ j.val := by omega
      have hi_eq : (⟨i.val, by omega⟩ : Fin (M + N)) = i0 := rfl
      simp [hne, hji, hne', hi_eq]
  have hhx_x : fundK ħ M N (cartanCoroot M N i) * fundE M N i =
      (q * q) • (fundE M N i * fundK ħ M N (cartanCoroot M N i)) := by
    rw [fundK_cartanCoroot_mul_fundE, hbil_ii, Int.cast_mul, Int.cast_ofNat,
      show (2 : ℂ) * (dIdx M i0 : ℂ) = (dIdx M i0 : ℂ) + (dIdx M i0 : ℂ) by ring,
      qPow_add, ← qParam_def]
  have hhx_y : fundK ħ M N (cartanCoroot M N i) * fundE M N j =
      q⁻¹ • (fundE M N j * fundK ħ M N (cartanCoroot M N i)) := by
    rw [fundK_cartanCoroot_mul_fundE, rootBilin_comm, hbil_ij, Int.cast_neg, qPow_neg, ← qParam_def]
  have hhy_x : fundK ħ M N (cartanCoroot M N j) * fundE M N i =
      q⁻¹ • (fundE M N i * fundK ħ M N (cartanCoroot M N j)) := by
    rw [fundK_cartanCoroot_mul_fundE, hbil_ij, Int.cast_neg, qPow_neg, ← qParam_def]
  have hx_gr : fundE M N i ∈ glMNGrading M N 0 := hp0 ▸ fundE_mem_glMNGrading M N i
  simpa only [rhoSqE, hp0] using cubic_serre_tensor_e hq0 hqt hx_gr (fundE_mem_glMNGrading M N j)
    (fundE_mul_self M N i) (fundE_cubic_zero i j) hhx_x hhx_y hhy_x (fundK_mul_comm ħ _ _)

theorem rhoSq_cubic_f_aux {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    {M N : ℕ} (i j : Fin (M + N - 1))
    (hb : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) ≠ 0)
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    rhoSqF ħ i * rhoSqF ħ i * rhoSqF ħ j -
      qNum ħ 2 • (rhoSqF ħ i * rhoSqF ħ j * rhoSqF ħ i) +
      rhoSqF ħ j * rhoSqF ħ i * rhoSqF ħ i = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  have hiM : i.val + 1 ≠ M := (rootBilin_simple_self_ne_zero_iff M N i).mp hb
  have hp0 : rootParity M N (simpleLatticeRoot i) = 0 := by simp [hiM]
  let i0 : Fin (M + N) := ⟨i.val, by omega⟩
  let i1 : Fin (M + N) := ⟨i.val + 1, by omega⟩
  set q := qParam ħ M i0
  have hq0 : q ≠ 0 := qParam_ne_zero ħ M i0
  have hqt : q + q⁻¹ = qNum ħ 2 := qParam_add_inv hq M i0
  have hdi : dIdx M i1 = dIdx M i0 := dIdx_eq_succ_of_ne_M i hiM
  have hbil_ii : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot i) = 2 * dIdx M i0 := by
    rw [rootBilin_simple_self, show dIdx M ⟨i.val, by omega⟩ = dIdx M i0 from rfl,
      show dIdx M ⟨i.val + 1, by omega⟩ = dIdx M i1 from rfl, hdi]
    ring
  have hbil_ij : rootBilin M N (simpleLatticeRoot i) (simpleLatticeRoot j) = -dIdx M i0 := by
    have hne : i ≠ j := fun h ↦ by subst h; omega
    rw [rootBilin_simple]
    rcases hadj with hij | hji
    · have hj_eq : (⟨j.val, by omega⟩ : Fin (M + N)) = i1 := Fin.ext (by dsimp [i1]; omega)
      simp [hne, hij, hj_eq, hdi]
    · have hne' : i.val + 1 ≠ j.val := by omega
      have hi_eq : (⟨i.val, by omega⟩ : Fin (M + N)) = i0 := rfl
      simp [hne, hji, hne', hi_eq]
  have hhx_x : fundK ħ M N (-cartanCoroot M N i) * fundF M N i =
      (q * q) • (fundF M N i * fundK ħ M N (-cartanCoroot M N i)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, hbil_ii, Int.cast_mul, Int.cast_ofNat,
      show (2 : ℂ) * (dIdx M i0 : ℂ) = (dIdx M i0 : ℂ) + (dIdx M i0 : ℂ) by ring,
      qPow_add, ← qParam_def]
  have hhx_y : fundK ħ M N (-cartanCoroot M N i) * fundF M N j =
      q⁻¹ • (fundF M N j * fundK ħ M N (-cartanCoroot M N i)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, rootBilin_comm, hbil_ij, Int.cast_neg, qPow_neg,
      ← qParam_def]
  have hhy_x : fundK ħ M N (-cartanCoroot M N j) * fundF M N i =
      q⁻¹ • (fundF M N i * fundK ħ M N (-cartanCoroot M N j)) := by
    rw [fundK_neg_cartanCoroot_mul_fundF, hbil_ij, Int.cast_neg, qPow_neg, ← qParam_def]
  have hx_gr : fundF M N i ∈ glMNGrading M N 0 := hp0 ▸ fundF_mem_glMNGrading M N i
  simpa only [rhoSqF, hp0] using cubic_serre_tensor_f hq0 hqt hx_gr (fundF_mem_glMNGrading M N j)
    (fundK_mem_glMNGrading ħ M N _) (fundK_mem_glMNGrading ħ M N _)
    (fundF_mul_self M N i) (fundF_cubic_zero i j) hhx_x hhx_y hhy_x (fundK_mul_comm ħ _ _)

theorem quartic_serre_tensor_e {M N : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    {x y z hx hy hz : Matrix (Fin (M + N)) (Fin (M + N)) ℂ}
    (hx_gr : x ∈ glMNGrading M N 0) (hy_gr : y ∈ glMNGrading M N 1)
    (hz_gr : z ∈ glMNGrading M N 0)
    (hyy : y * y = 0) (hyx : y * x = 0) (hzy : z * y = 0) (hxz : x * z = 0) (hzx : z * x = 0)
    (hyzy : y * z * y = 0)
    (hhx_y : hx * y = q⁻¹ • (y * hx)) (hhx_z : hx * z = z * hx)
    (hhy_x : hy * x = q⁻¹ • (x * hy)) (hhy_y : hy * y = y * hy)
    (hhy_z : hy * z = q • (z * hy))
    (hhz_x : hz * x = x * hz) (hhz_y : hz * y = q • (y * hz)) :
    let X := gradedKron M 0 x hx + gradedKron M 0 1 x
    let Y := gradedKron M 0 y hy + gradedKron M 1 1 y
    let Z := gradedKron M 0 z hz + gradedKron M 0 1 z
    let U₁ := X * Y - q • (Y * X)
    let U₂ := U₁ * Z - q⁻¹ • (Z * U₁)
    U₂ * Y + Y * U₂ = 0 := by
  intro X Y Z U₁ U₂
  set X₁ := gradedKron M 0 x hx; set X₂ := gradedKron M 0 1 x
  set Y₁ := gradedKron M 0 y hy; set Y₂ := gradedKron M 1 1 y
  set Z₁ := gradedKron M 0 z hz; set Z₂ := gradedKron M 0 1 z
  have hX₁Y₁ : X₁ * Y₁ = gradedKron M 0 (x * y) (hx * hy) := by rw [gradedKron_mul hy_gr]; simp
  have hY₁X₁ : Y₁ * X₁ = 0 := by rw [gradedKron_mul hx_gr, hyx, gradedKron_zero_left, smul_zero]
  have hX₁Y₂ : X₁ * Y₂ = q⁻¹ • gradedKron M 1 x (y * hx) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp [hhx_y, gradedKron_smul_right]
  have hY₂X₁ : Y₂ * X₁ = gradedKron M 1 x (y * hx) := by rw [gradedKron_mul hx_gr]; simp
  have hX₂Y₁ : X₂ * Y₁ = gradedKron M 0 y (x * hy) := by rw [gradedKron_mul hy_gr]; simp
  have hY₁X₂ : Y₁ * X₂ = q⁻¹ • gradedKron M 0 y (x * hy) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp [hhy_x, gradedKron_smul_right]
  have hX₂Y₂ : X₂ * Y₂ = gradedKron M 1 1 (x * y) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hY₂X₂ : Y₂ * X₂ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), hyx, gradedKron_zero_right, smul_zero]
  set T₁ := gradedKron M 0 (x * y) (hx * hy)
  set T₂ := gradedKron M 1 x (y * hx)
  set T₃ := gradedKron M 1 1 (x * y)
  have hU₁ : U₁ = T₁ + (q⁻¹ - q) • T₂ + T₃ := by
    have hX : X = X₁ + X₂ := rfl
    have hY : Y = Y₁ + Y₂ := rfl
    dsimp [U₁]
    rw [hX, hY]
    simp only [add_mul, mul_add, smul_add]
    rw [hX₁Y₁, hY₁X₁, hX₁Y₂, hY₂X₁, hX₂Y₁, hY₁X₂, hX₂Y₂, hY₂X₂]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    field_simp
    ring
  have hxy_gr : x * y ∈ glMNGrading M N 1 := by
    simpa only [zero_add] using SetLike.mul_mem_graded hx_gr hy_gr
  have hT₁Z₁ : T₁ * Z₁ = gradedKron M 0 (x * y * z) (hx * hy * hz) := by
    rw [gradedKron_mul hz_gr]; simp
  have hZ₁T₁ : Z₁ * T₁ = 0 := by
    rw [gradedKron_mul hxy_gr, ← mul_assoc z x y, hzx, zero_mul, gradedKron_zero_left, smul_zero]
  have hT₁Z₂ : T₁ * Z₂ = q • gradedKron M 0 (x * y) (z * hx * hy) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul, mul_assoc hx,
      hhy_z, mul_smul_comm, ← mul_assoc hx, hhx_z, mul_assoc z, gradedKron_smul_right]
  have hZ₂T₁ : Z₂ * T₁ = gradedKron M 0 (x * y) (z * hx * hy) := by
    rw [gradedKron_mul hxy_gr]; simp [mul_assoc]
  have hT₂Z₁ : T₂ * Z₁ = 0 := by
    rw [gradedKron_mul hz_gr, hxz, gradedKron_zero_left, smul_zero]
  have hZ₁T₂ : Z₁ * T₂ = 0 := by
    rw [gradedKron_mul hx_gr, hzx, gradedKron_zero_left, smul_zero]
  have hT₂Z₂ : T₂ * Z₂ = gradedKron M 1 x (y * z * hx) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, add_zero,
      Superalgebra.koszulSign_zero_right, Units.val_one, Int.cast_one, one_smul, mul_assoc y hx z,
      hhx_z, ← mul_assoc y z hx]
  have hZ₂T₂ : Z₂ * T₂ = 0 := by
    rw [gradedKron_mul hx_gr]; simp [← mul_assoc z y, hzy, gradedKron_zero_right]
  have hT₃Z₁ : T₃ * Z₁ = gradedKron M 1 z (x * y * hz) := by
    rw [gradedKron_mul hz_gr]; simp
  have hZ₁T₃ : Z₁ * T₃ = q • gradedKron M 1 z (x * y * hz) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul, ← mul_assoc hz,
      hhz_x, mul_assoc x, hhz_y, mul_smul_comm, ← mul_assoc x, gradedKron_smul_right]
  have hT₃Z₂ : T₃ * Z₂ = gradedKron M 1 1 (x * y * z) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp
  have hZ₂T₃ : Z₂ * T₃ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), ← mul_assoc z x y, hzx, zero_mul,
      gradedKron_zero_right, smul_zero]
  set S₁ := gradedKron M 0 (x * y * z) (hx * hy * hz)
  set S₂ := gradedKron M 0 (x * y) (z * hx * hy)
  set S₃ := gradedKron M 1 x (y * z * hx)
  set S₄ := gradedKron M 1 1 (x * y * z)
  have hU₂ : U₂ = S₁ + (q - q⁻¹) • S₂ + (q⁻¹ - q) • S₃ + S₄ := by
    have hZ : Z = Z₁ + Z₂ := rfl
    dsimp [U₂]
    rw [hU₁, hZ]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hT₁Z₁, hZ₁T₁, hT₁Z₂, hZ₂T₁, hT₂Z₁, hZ₁T₂, hT₂Z₂, hZ₂T₂, hT₃Z₁, hZ₁T₃, hT₃Z₂, hZ₂T₃]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    field_simp
    ring
  have hxyz_gr : x * y * z ∈ glMNGrading M N 1 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hxy_gr hz_gr
  have hS₁Y₁ : S₁ * Y₁ = 0 := by
    rw [gradedKron_mul hy_gr, mul_assoc (x * y), hzy, mul_zero, gradedKron_zero_left, smul_zero]
  have hY₁S₁ : Y₁ * S₁ = 0 := by
    rw [gradedKron_mul hxyz_gr, ← mul_assoc y (x * y) z, ← mul_assoc y x y, hyx, zero_mul, zero_mul,
      gradedKron_zero_left, smul_zero]
  have hS₁Y₂ : S₁ * Y₂ = gradedKron M 1 (x * y * z) (y * hx * hy * hz) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul,
      mul_assoc (hx * hy), hhz_y, mul_smul_comm, ← mul_assoc (hx * hy), mul_assoc hx, hhy_y,
      ← mul_assoc hx, hhx_y, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hq0,
      one_smul]
  have hY₂S₁ : Y₂ * S₁ = -(gradedKron M 1 (x * y * z) (y * hx * hy * hz)) := by
    rw [gradedKron_mul hxyz_gr]; simp [mul_assoc]
  have hS₂Y₁ : S₂ * Y₁ = 0 := by
    rw [gradedKron_mul hy_gr, mul_assoc x y y, hyy, mul_zero, gradedKron_zero_left, smul_zero]
  have hY₁S₂ : Y₁ * S₂ = 0 := by
    rw [gradedKron_mul hxy_gr, ← mul_assoc y x y, hyx, zero_mul, gradedKron_zero_left, smul_zero]
  have hS₂Y₂ : S₂ * Y₂ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, zero_add,
      Superalgebra.koszulSign_zero_left, Units.val_one, Int.cast_one, one_smul,
      mul_assoc (z * hx), hhy_y, ← mul_assoc (z * hx), mul_assoc z, hhx_y, mul_smul_comm,
      ← mul_assoc z, hzy, zero_mul, smul_zero, zero_mul, gradedKron_zero_right]
  have hY₂S₂ : Y₂ * S₂ = -(gradedKron M 1 (x * y) (y * z * hx * hy)) := by
    rw [gradedKron_mul hxy_gr]; simp [mul_assoc]
  have hS₃Y₁ : S₃ * Y₁ = -(gradedKron M 1 (x * y) (y * z * hx * hy)) := by
    rw [gradedKron_mul hy_gr]; simp [mul_assoc]
  have hY₁S₃ : Y₁ * S₃ = 0 := by
    rw [gradedKron_mul hx_gr, hyx, gradedKron_zero_left, smul_zero]
  have hS₃Y₂ : S₃ * Y₂ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_one, show (1 : ZMod 2) + 1 = 0 by decide,
      Superalgebra.koszulSign_zero_right, Units.val_one, Int.cast_one, one_smul, mul_assoc (y * z),
      hhx_y, mul_smul_comm, ← mul_assoc (y * z), hyzy, zero_mul, smul_zero, gradedKron_zero_right]
  have hY₂S₃ : Y₂ * S₃ = 0 := by
    rw [gradedKron_mul hx_gr, one_mul, show (1 : ZMod 2) + 1 = 0 by decide,
      Superalgebra.koszulSign_zero_right, Units.val_one, Int.cast_one, one_smul,
      ← mul_assoc y (y * z) hx, ← mul_assoc y y z, hyy, zero_mul, zero_mul, gradedKron_zero_right]
  have hS₄Y₁ : S₄ * Y₁ = -(gradedKron M 1 y (hy * x * y * z)) := by
    have hcomm : (x * y * z) * hy = hy * (x * y * z) := by
      calc (x * y * z) * hy
          = x * y * (z * hy) := by rw [mul_assoc]
        _ = x * y * (q⁻¹ • (hy * z)) := by rw [hhy_z, smul_smul, inv_mul_cancel₀ hq0, one_smul]
        _ = q⁻¹ • (x * (y * hy) * z) := by simp [mul_assoc]
        _ = q⁻¹ • ((x * hy) * y * z) := by rw [← hhy_y]; simp only [mul_assoc]
        _ = q⁻¹ • (q • (hy * x) * y * z) := by
          rw [hhy_x, smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = hy * (x * y * z) := by simp [smul_smul, inv_mul_cancel₀ hq0, mul_assoc]
    rw [gradedKron_mul hy_gr, hcomm]; simp [mul_assoc]
  have hY₁S₄ : Y₁ * S₄ = gradedKron M 1 y (hy * x * y * z) := by
    rw [gradedKron_mul (one_mem_glMNGrading M N)]; simp [mul_assoc]
  have hS₄Y₂ : S₄ * Y₂ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), mul_assoc (x * y), hzy, mul_zero,
      gradedKron_zero_right, smul_zero]
  have hY₂S₄ : Y₂ * S₄ = 0 := by
    rw [gradedKron_mul (one_mem_glMNGrading M N), ← mul_assoc y (x * y) z, ← mul_assoc y x y, hyx,
      zero_mul, zero_mul, gradedKron_zero_right, smul_zero]
  have hY : Y = Y₁ + Y₂ := rfl
  rw [hU₂, hY]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [hS₁Y₁, hY₁S₁, hS₁Y₂, hY₂S₁, hS₂Y₁, hY₁S₂, hS₂Y₂, hY₂S₂, hS₃Y₁, hY₁S₃, hS₃Y₂, hY₂S₃,
    hS₄Y₁, hY₁S₄, hS₄Y₂, hY₂S₄]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

theorem quartic_serre_tensor_f {M N : ℕ} {q : ℂ} (hq0 : q ≠ 0)
    {x y z hxInv hyInv hzInv : Matrix (Fin (M + N)) (Fin (M + N)) ℂ}
    (hx_gr : x ∈ glMNGrading M N 0) (hy_gr : y ∈ glMNGrading M N 1)
    (hz_gr : z ∈ glMNGrading M N 0) (hhx_gr : hxInv ∈ glMNGrading M N 0)
    (hhy_gr : hyInv ∈ glMNGrading M N 0) (hhz_gr : hzInv ∈ glMNGrading M N 0)
    (hyy : y * y = 0) (hxy : x * y = 0) (hyz : y * z = 0) (hxz : x * z = 0) (hzx : z * x = 0)
    (hyzy : y * z * y = 0)
    (hhx_y : hxInv * y = q⁻¹ • (y * hxInv)) (hhx_z : hxInv * z = z * hxInv)
    (hhy_x : hyInv * x = q⁻¹ • (x * hyInv)) (hhy_y : hyInv * y = y * hyInv)
    (hhy_z : hyInv * z = q • (z * hyInv))
    (hhz_x : hzInv * x = x * hzInv) (hhz_y : hzInv * y = q • (y * hzInv))
    (hhxy : hxInv * hyInv = hyInv * hxInv) :
    let X := gradedKron M 0 x 1 + gradedKron M 0 hxInv x
    let Y := gradedKron M 0 y 1 + gradedKron M 1 hyInv y
    let Z := gradedKron M 0 z 1 + gradedKron M 0 hzInv z
    let U₁ := Y * X - q⁻¹ • (X * Y)
    let U₂ := Z * U₁ - q • (U₁ * Z)
    Y * U₂ + U₂ * Y = 0 := by
  intro X Y Z U₁ U₂
  set X₁ := gradedKron M 0 x 1; set X₂ := gradedKron M 0 hxInv x
  set Y₁ := gradedKron M 0 y 1; set Y₂ := gradedKron M 1 hyInv y
  set Z₁ := gradedKron M 0 z 1; set Z₂ := gradedKron M 0 hzInv z
  have hY₁X₁ : Y₁ * X₁ = gradedKron M 0 (y * x) 1 := by rw [gradedKron_mul hx_gr]; simp
  have hX₁Y₁ : X₁ * Y₁ = 0 := by rw [gradedKron_mul hy_gr, hxy, gradedKron_zero_left, smul_zero]
  have hY₁X₂ : Y₁ * X₂ = gradedKron M 0 (y * hxInv) x := by rw [gradedKron_mul hhx_gr]; simp
  have hX₂Y₁ : X₂ * Y₁ = q⁻¹ • gradedKron M 0 (y * hxInv) x := by
    rw [gradedKron_mul hy_gr]; simp [hhx_y, gradedKron_smul_left]
  have hY₂X₁ : Y₂ * X₁ = q⁻¹ • gradedKron M 1 (x * hyInv) y := by
    rw [gradedKron_mul hx_gr]; simp [hhy_x, gradedKron_smul_left]
  have hX₁Y₂ : X₁ * Y₂ = gradedKron M 1 (x * hyInv) y := by
    rw [gradedKron_mul hhy_gr]; simp
  have hY₂X₂ : Y₂ * X₂ = gradedKron M 1 (hyInv * hxInv) (y * x) := by
    rw [gradedKron_mul hhx_gr]; simp
  have hX₂Y₂ : X₂ * Y₂ = 0 := by
    rw [gradedKron_mul hhy_gr, hxy, gradedKron_zero_right, smul_zero]
  set T₁ := gradedKron M 0 (y * x) 1
  set T₂ := gradedKron M 0 (y * hxInv) x
  set T₃ := gradedKron M 1 (hyInv * hxInv) (y * x)
  have hU₁ : U₁ = T₁ + (1 - q⁻¹ * q⁻¹) • T₂ + T₃ := by
    have hX : X = X₁ + X₂ := rfl
    have hY : Y = Y₁ + Y₂ := rfl
    dsimp [U₁]
    rw [hX, hY]
    simp only [add_mul, mul_add, smul_add]
    rw [hY₁X₁, hX₁Y₁, hY₁X₂, hX₂Y₁, hY₂X₁, hX₁Y₂, hY₂X₂, hX₂Y₂]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  have hyx_gr : y * x ∈ glMNGrading M N 1 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hy_gr hx_gr
  have hZ₁T₁ : Z₁ * T₁ = gradedKron M 0 (z * y * x) 1 := by
    rw [gradedKron_mul hyx_gr]; simp [mul_assoc]
  have hT₁Z₁ : T₁ * Z₁ = 0 := by
    rw [gradedKron_mul hz_gr, mul_assoc y x z, hxz, mul_zero, gradedKron_zero_left, smul_zero]
  have hZ₂T₁ : Z₂ * T₁ = q • gradedKron M 0 (y * x * hzInv) z := by
    rw [gradedKron_mul hyx_gr, mul_one, zero_add, Superalgebra.koszulSign_zero_left, Units.val_one,
      Int.cast_one, one_smul, ← mul_assoc hzInv y x, hhz_y, smul_mul_assoc, mul_assoc y, hhz_x,
      ← mul_assoc y, gradedKron_smul_left]
  have hT₁Z₂ : T₁ * Z₂ = gradedKron M 0 (y * x * hzInv) z := by
    rw [gradedKron_mul hhz_gr]; simp [mul_assoc]
  have hzyhx_gr : z * y * hxInv ∈ glMNGrading M N 1 := by
    simpa only [zero_add, add_zero] using
      SetLike.mul_mem_graded (SetLike.mul_mem_graded hz_gr hy_gr) hhx_gr
  have hyhx_gr : y * hxInv ∈ glMNGrading M N 1 := by
    simpa only [add_zero] using SetLike.mul_mem_graded hy_gr hhx_gr
  have hZ₁T₂ : Z₁ * T₂ = gradedKron M 0 (z * y * hxInv) x := by
    rw [gradedKron_mul hyhx_gr]; simp [mul_assoc]
  have hT₂Z₁ : T₂ * Z₁ = 0 := by
    rw [gradedKron_mul hz_gr, mul_assoc y hxInv z, hhx_z, ← mul_assoc y z hxInv, hyz, zero_mul,
      gradedKron_zero_left, smul_zero]
  have hZ₂T₂ : Z₂ * T₂ = 0 := by
    rw [gradedKron_mul hyhx_gr, hzx, gradedKron_zero_right, smul_zero]
  have hT₂Z₂ : T₂ * Z₂ = 0 := by
    rw [gradedKron_mul hhz_gr, hxz, gradedKron_zero_right, smul_zero]
  have hhhz_gr : hyInv * hxInv * z ∈ glMNGrading M N 0 := by
    simpa only [zero_add] using SetLike.mul_mem_graded (SetLike.mul_mem_graded hhy_gr hhx_gr) hz_gr
  have hhh_gr : hyInv * hxInv ∈ glMNGrading M N 0 := by
    simpa only [zero_add] using SetLike.mul_mem_graded hhy_gr hhx_gr
  have hZ₁T₃ : Z₁ * T₃ = q⁻¹ • gradedKron M 1 (hyInv * hxInv * z) (y * x) := by
    rw [gradedKron_mul hhh_gr, one_mul, zero_add, Superalgebra.koszulSign_zero_left, Units.val_one,
      Int.cast_one, one_smul, ← hhxy, ← mul_assoc z hxInv hyInv, ← hhx_z, mul_assoc hxInv z hyInv,
      show z * hyInv = q⁻¹ • (hyInv * z) by
        rw [hhy_z, smul_smul, inv_mul_cancel₀ hq0, one_smul],
      mul_smul_comm, ← mul_assoc hxInv, hhxy, gradedKron_smul_left]
  have hT₃Z₁ : T₃ * Z₁ = gradedKron M 1 (hyInv * hxInv * z) (y * x) := by
    rw [gradedKron_mul hz_gr]; simp [mul_assoc]
  have hZ₂T₃ : Z₂ * T₃ = gradedKron M 1 (hzInv * hyInv * hxInv) (z * y * x) := by
    rw [gradedKron_mul hhh_gr]; simp [mul_assoc]
  have hT₃Z₂ : T₃ * Z₂ = 0 := by
    rw [gradedKron_mul hhz_gr, mul_assoc y x z, hxz, mul_zero, gradedKron_zero_right, smul_zero]
  set S₁ := gradedKron M 0 (z * y * x) 1
  set S₂ := gradedKron M 0 (z * y * hxInv) x
  set S₃ := gradedKron M 1 (hyInv * hxInv * z) (y * x)
  set S₄ := gradedKron M 1 (hzInv * hyInv * hxInv) (z * y * x)
  have hU₂ : U₂ = S₁ + (1 - q⁻¹ * q⁻¹) • S₂ + (q⁻¹ - q) • S₃ + S₄ := by
    have hZ : Z = Z₁ + Z₂ := rfl
    dsimp [U₂]
    rw [hU₁, hZ]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [hZ₁T₁, hT₁Z₁, hZ₂T₁, hT₁Z₂, hZ₁T₂, hT₂Z₁, hZ₂T₂, hT₂Z₂, hZ₁T₃, hT₃Z₁, hZ₂T₃, hT₃Z₂]
    ext ⟨a, c⟩ ⟨b, d⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul]
    field_simp
    ring
  have hzyx_gr : z * y * x ∈ glMNGrading M N 1 := by
    rw [mul_assoc]
    simpa only [zero_add] using SetLike.mul_mem_graded hz_gr hyx_gr
  have hY₁S₁ : Y₁ * S₁ = 0 := by
    rw [gradedKron_mul hzyx_gr, ← mul_assoc y (z * y) x, ← mul_assoc y z y, hyzy, zero_mul,
      gradedKron_zero_left, smul_zero]
  have hS₁Y₁ : S₁ * Y₁ = 0 := by
    rw [gradedKron_mul hy_gr, mul_assoc (z * y), hxy, mul_zero, gradedKron_zero_left, smul_zero]
  have hY₂S₁ : Y₂ * S₁ = -(gradedKron M 1 (z * y * x * hyInv) y) := by
    have hcomm : hyInv * (z * y * x) = (z * y * x) * hyInv := by
      calc hyInv * (z * y * x)
          = (hyInv * z) * y * x := by simp only [mul_assoc]
        _ = q • (z * (hyInv * y) * x) := by rw [hhy_z]; simp only [smul_mul_assoc, mul_assoc]
        _ = q • (z * y * (hyInv * x)) := by rw [hhy_y]; simp only [mul_assoc]
        _ = z * y * x * hyInv := by
          rw [hhy_x]
          simp only [mul_smul_comm, smul_smul, mul_inv_cancel₀ hq0, one_smul, mul_assoc]
    rw [gradedKron_mul hzyx_gr, hcomm]; simp
  have hS₁Y₂ : S₁ * Y₂ = gradedKron M 1 (z * y * x * hyInv) y := by
    rw [gradedKron_mul hhy_gr]; simp
  have hY₁S₂ : Y₁ * S₂ = 0 := by
    rw [gradedKron_mul hzyhx_gr, ← mul_assoc y (z * y) hxInv, ← mul_assoc y z y, hyzy, zero_mul,
      gradedKron_zero_left, smul_zero]
  have hS₂Y₁ : S₂ * Y₁ = 0 := by
    rw [gradedKron_mul hy_gr, mul_assoc (z * y), hhx_y, mul_smul_comm, ← mul_assoc (z * y) y hxInv,
      mul_assoc z y y, hyy, mul_zero, zero_mul, smul_zero, gradedKron_zero_left, smul_zero]
  have hY₂S₂ : Y₂ * S₂ = -q • gradedKron M 1 (z * y * hxInv * hyInv) (y * x) := by
    rw [gradedKron_mul hzyhx_gr, add_zero, Superalgebra.koszulSign_one_one, Units.val_neg,
      Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul, ← mul_assoc hyInv (z * y),
      ← mul_assoc hyInv z y, hhy_z, smul_mul_assoc, smul_mul_assoc, mul_assoc z, hhy_y,
      ← mul_assoc z y hyInv, mul_assoc (z * y) hyInv hxInv, ← hhxy, ← mul_assoc (z * y) hxInv hyInv,
      gradedKron_smul_left, neg_smul]
  have hS₂Y₂ : S₂ * Y₂ = 0 := by
    rw [gradedKron_mul hhy_gr, hxy, gradedKron_zero_right, smul_zero]
  have hY₁S₃ : Y₁ * S₃ = 0 := by
    rw [gradedKron_mul hhhz_gr, ← mul_assoc y (hyInv * hxInv) z, ← mul_assoc y hyInv hxInv,
      ← hhy_y, mul_assoc hyInv y hxInv,
      show y * hxInv = q • (hxInv * y) by
        rw [hhx_y, smul_smul, mul_inv_cancel₀ hq0, one_smul],
      mul_smul_comm, smul_mul_assoc, ← mul_assoc hyInv hxInv y, mul_assoc (hyInv * hxInv) y z, hyz,
      mul_zero, smul_zero, gradedKron_zero_left, smul_zero]
  have hS₃Y₁ : S₃ * Y₁ = -(gradedKron M 1 (z * y * hxInv * hyInv) (y * x)) := by
    have hcomm : hyInv * hxInv * z * y = z * y * hxInv * hyInv := by
      calc hyInv * hxInv * z * y
          = hyInv * (hxInv * z) * y := by simp only [mul_assoc]
        _ = (hyInv * z) * (hxInv * y) := by rw [hhx_z]; simp only [mul_assoc]
        _ = (q • (z * hyInv)) * (q⁻¹ • (y * hxInv)) := by rw [hhy_z, hhx_y]
        _ = z * (hyInv * y) * hxInv := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hq0, one_smul]
          simp only [mul_assoc]
        _ = z * y * hxInv * hyInv := by
          rw [hhy_y, ← mul_assoc z y hyInv, mul_assoc (z * y) hyInv hxInv, ← hhxy,
            ← mul_assoc (z * y) hxInv hyInv]
    rw [gradedKron_mul hy_gr, hcomm]; simp
  have hY₂S₃ : Y₂ * S₃ = 0 := by
    rw [gradedKron_mul hhhz_gr, ← mul_assoc y y x, hyy, zero_mul, gradedKron_zero_right, smul_zero]
  have hS₃Y₂ : S₃ * Y₂ = 0 := by
    rw [gradedKron_mul hhy_gr, mul_assoc y x y, hxy, mul_zero, gradedKron_zero_right, smul_zero]
  have hhhz_gr' : hzInv * hyInv * hxInv ∈ glMNGrading M N 0 := by
    simpa only [zero_add] using
      SetLike.mul_mem_graded (SetLike.mul_mem_graded hhz_gr hhy_gr) hhx_gr
  have hY₁S₄ : Y₁ * S₄ = gradedKron M 1 (hzInv * hyInv * hxInv * y) (z * y * x) := by
    have hcomm : y * (hzInv * hyInv * hxInv) = hzInv * hyInv * hxInv * y := by
      calc y * (hzInv * hyInv * hxInv)
          = (y * hzInv) * hyInv * hxInv := by simp only [mul_assoc]
        _ = (q⁻¹ • (hzInv * y)) * hyInv * hxInv := by
          rw [hhz_y, smul_smul, inv_mul_cancel₀ hq0, one_smul]
        _ = q⁻¹ • (hzInv * (y * hyInv) * hxInv) := by simp [mul_assoc]
        _ = q⁻¹ • (hzInv * hyInv * (y * hxInv)) := by rw [← hhy_y]; simp only [mul_assoc]
        _ = q⁻¹ • (hzInv * hyInv * (q • (hxInv * y))) := by
          rw [hhx_y, smul_smul, mul_inv_cancel₀ hq0, one_smul]
        _ = hzInv * hyInv * hxInv * y := by
          simp [smul_smul, inv_mul_cancel₀ hq0, mul_assoc]
    rw [gradedKron_mul hhhz_gr', hcomm]; simp
  have hS₄Y₁ : S₄ * Y₁ = -(gradedKron M 1 (hzInv * hyInv * hxInv * y) (z * y * x)) := by
    rw [gradedKron_mul hy_gr]; simp
  have hY₂S₄ : Y₂ * S₄ = 0 := by
    rw [gradedKron_mul hhhz_gr', ← mul_assoc y (z * y) x, ← mul_assoc y z y, hyzy, zero_mul,
      gradedKron_zero_right, smul_zero]
  have hS₄Y₂ : S₄ * Y₂ = 0 := by
    rw [gradedKron_mul hhy_gr, mul_assoc (z * y), hxy, mul_zero, gradedKron_zero_right, smul_zero]
  have hY : Y = Y₁ + Y₂ := rfl
  rw [hU₂, hY]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hY₁S₁, hS₁Y₁, hY₂S₁, hS₁Y₂, hY₁S₂, hS₂Y₁, hY₂S₂, hS₂Y₂, hY₁S₃, hS₃Y₁, hY₂S₃, hS₃Y₂,
    hY₁S₄, hS₄Y₁, hY₂S₄, hS₄Y₂]
  ext ⟨a, c⟩ ⟨b, d⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  have hcoef : (1 - q⁻¹ * q⁻¹) * (-q) + (q⁻¹ - q) * (-1) = 0 := by field_simp; ring
  linear_combination gradedKron M 1 (z * y * hxInv * hyInv) (y * x) (a, c) (b, d) * hcoef

end Papers.arxiv_2301_08574
