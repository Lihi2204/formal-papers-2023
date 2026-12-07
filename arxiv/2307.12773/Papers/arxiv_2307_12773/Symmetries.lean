module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v5), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.SpinAlgebra
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Site Permutations, Lattice Translation, Reflection, and Spin-Flip Symmetries

This module formalizes the spatial and spin-flip symmetry operators from Section 2 of Heson,
Starr, and Thornton (`arXiv:2307.12773v5`) on `QuantumInformation.QubitSpace L`.

## Main declarations

* `Papers.arxiv_2307_12773.permOp`: site permutation unitary on `QubitSpace L`.
* `Papers.arxiv_2307_12773.translationOp`: lattice translation operator $\mathcal{T}$
  sending $\psi_1 \otimes \psi_2 \otimes \cdots \otimes \psi_L$ to
  $\psi_2 \otimes \cdots \otimes \psi_L \otimes \psi_1$.
* `Papers.arxiv_2307_12773.reflectionOp`: lattice reflection operator $\mathcal{R}$
  reversing the site order.
* `Papers.arxiv_2307_12773.spinFlipOp`, `Papers.arxiv_2307_12773.spinFlipOp_eq_exp`: global
  spin-flip unitary $\mathcal{F} = \exp(i\pi S^{(1)}_{\mathrm{tot}})$.
* `Papers.arxiv_2307_12773.shiftedReflectFlipOp`: self-adjoint unitary $U = \mathcal{T}
  \mathcal{R}\mathcal{F}$ used in the repaired conjugation of momentum-$\ell$ ladder operators.

## Source correspondence

* Section 2 (lines 461–486, 706): definitions and algebraic properties of $\mathcal{T}$,
  $\mathcal{R}$, and $\mathcal{F} = \exp(i\pi S^{(1)}_{\mathrm{tot}})$.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

section Symmetries

variable {L : ℕ}

/-- The unitary operator on `QubitSpace L` induced by a permutation $\sigma$ of sites:
$(\mathrm{permOp}(\sigma)\psi)(x) = \psi(x \circ \sigma)$, so
$\mathrm{permOp}(\sigma)|y\rangle = |y \circ \sigma^{-1}\rangle$. -/
def permOp (σ : Equiv.Perm (Fin L)) : QubitSpace L →ₗ[ℂ] QubitSpace L where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp (x ∘ σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma permOp_def (σ : Equiv.Perm (Fin L)) (ψ : QubitSpace L) :
    permOp σ ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp (x ∘ σ)) := by rfl

@[simp]
lemma permOp_apply (σ : Equiv.Perm (Fin L)) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (permOp σ ψ).ofLp x = ψ.ofLp (x ∘ σ) := by rfl

lemma permOp_one : permOp (1 : Equiv.Perm (Fin L)) = LinearMap.id := by
  ext ψ x; rfl

lemma permOp_mul (σ τ : Equiv.Perm (Fin L)) :
    permOp (σ * τ) = permOp σ ∘ₗ permOp τ := by
  ext ψ x
  simp [permOp_apply, Equiv.Perm.mul_def]
  rfl

lemma permOp_ket (σ : Equiv.Perm (Fin L)) (y : Fin L → Bool) :
    permOp σ (ket y) = ket (y ∘ σ.symm) := by
  ext x
  simp only [permOp_apply, ket_apply]
  have hiff : x ∘ σ = y ↔ x = y ∘ σ.symm := by
    constructor <;> intro h
    · funext i; simpa using congrFun h (σ.symm i)
    · funext i; simpa using congrFun h (σ i)
  simp [hiff]

/-- Every site permutation operator is unitary (preserves inner products). -/
lemma inner_permOp_permOp (σ : Equiv.Perm (Fin L)) (φ ψ : QubitSpace L) :
    ⟪permOp σ φ, permOp σ ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, permOp_apply, Pi.star_apply]
  let e : (Fin L → Bool) ≃ (Fin L → Bool) := Equiv.arrowCongr σ (Equiv.refl Bool)
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

@[simp]
lemma adjoint_permOp (σ : Equiv.Perm (Fin L)) :
    LinearMap.adjoint (permOp σ) = permOp σ.symm := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, ← inner_permOp_permOp σ.symm (permOp σ φ) ψ]
  have h : permOp σ.symm (permOp σ φ) = φ := by
    rw [← LinearMap.comp_apply, ← permOp_mul]
    ext x; simp
  rw [h]

lemma permOp_comp_symm (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ permOp σ.symm = LinearMap.id := by
  rw [← permOp_mul]
  ext ψ x; simp [permOp_apply]

lemma permOp_symm_comp (σ : Equiv.Perm (Fin L)) :
    permOp σ.symm ∘ₗ permOp σ = LinearMap.id := by
  rw [← permOp_mul]
  ext ψ x; simp [permOp_apply]

lemma permOp_comp_bitFlip (σ : Equiv.Perm (Fin L)) (α : Fin L) (x : Fin L → Bool) :
    bitFlip α (x ∘ σ) = (bitFlip (σ α) x) ∘ σ := by
  funext γ
  by_cases h : γ = α
  · subst h; simp
  · simp [bitFlip_ne _ h, bitFlip_ne _ (σ.injective.ne h)]

lemma permOp_comp_spinX (σ : Equiv.Perm (Fin L)) (α : Fin L) :
    permOp σ ∘ₗ spinX α = spinX (σ α) ∘ₗ permOp σ := by
  ext ψ x
  simp [permOp_comp_bitFlip]

lemma permOp_comp_spinY (σ : Equiv.Perm (Fin L)) (α : Fin L) :
    permOp σ ∘ₗ spinY α = spinY (σ α) ∘ₗ permOp σ := by
  ext ψ x
  simp [permOp_comp_bitFlip]

lemma permOp_comp_spinZ (σ : Equiv.Perm (Fin L)) (α : Fin L) :
    permOp σ ∘ₗ spinZ α = spinZ (σ α) ∘ₗ permOp σ := by
  ext ψ x
  simp

lemma permOp_comp_spinPlus (σ : Equiv.Perm (Fin L)) (α : Fin L) :
    permOp σ ∘ₗ spinPlus α = spinPlus (σ α) ∘ₗ permOp σ := by
  ext ψ x
  simp [permOp_comp_bitFlip]

lemma permOp_comp_spinMinus (σ : Equiv.Perm (Fin L)) (α : Fin L) :
    permOp σ ∘ₗ spinMinus α = spinMinus (σ α) ∘ₗ permOp σ := by
  ext ψ x
  simp [permOp_comp_bitFlip]

lemma permOp_comp_totalSpinX (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ totalSpinX L = totalSpinX L ∘ₗ permOp σ := by
  rw [totalSpinX_def, linearMap_comp_sum, linearMap_sum_comp]
  rw [← Equiv.sum_comp σ (fun α ↦ spinX α ∘ₗ permOp σ)]
  exact Finset.sum_congr rfl fun α _ ↦ permOp_comp_spinX σ α

lemma permOp_comp_totalSpinY (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ totalSpinY L = totalSpinY L ∘ₗ permOp σ := by
  rw [totalSpinY_def, linearMap_comp_sum, linearMap_sum_comp]
  rw [← Equiv.sum_comp σ (fun α ↦ spinY α ∘ₗ permOp σ)]
  exact Finset.sum_congr rfl fun α _ ↦ permOp_comp_spinY σ α

lemma permOp_comp_totalSpinZ (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ totalSpinZ L = totalSpinZ L ∘ₗ permOp σ := by
  rw [totalSpinZ_def, linearMap_comp_sum, linearMap_sum_comp]
  rw [← Equiv.sum_comp σ (fun α ↦ spinZ α ∘ₗ permOp σ)]
  exact Finset.sum_congr rfl fun α _ ↦ permOp_comp_spinZ σ α

lemma permOp_comp_totalSpinPlus (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ totalSpinPlus L = totalSpinPlus L ∘ₗ permOp σ := by
  rw [totalSpinPlus_def, linearMap_comp_sum, linearMap_sum_comp]
  rw [← Equiv.sum_comp σ (fun α ↦ spinPlus α ∘ₗ permOp σ)]
  exact Finset.sum_congr rfl fun α _ ↦ permOp_comp_spinPlus σ α

lemma permOp_comp_totalSpinMinus (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ totalSpinMinus L = totalSpinMinus L ∘ₗ permOp σ := by
  rw [totalSpinMinus_def, linearMap_comp_sum, linearMap_sum_comp]
  rw [← Equiv.sum_comp σ (fun α ↦ spinMinus α ∘ₗ permOp σ)]
  exact Finset.sum_congr rfl fun α _ ↦ permOp_comp_spinMinus σ α

lemma permOp_comp_casimirOp (σ : Equiv.Perm (Fin L)) :
    permOp σ ∘ₗ casimirOp L = casimirOp L ∘ₗ permOp σ := by
  simp only [casimirOp_def, LinearMap.comp_add, LinearMap.add_comp, ← LinearMap.comp_assoc,
    permOp_comp_totalSpinX, permOp_comp_totalSpinY, permOp_comp_totalSpinZ]
  simp only [LinearMap.comp_assoc, permOp_comp_totalSpinX, permOp_comp_totalSpinY,
    permOp_comp_totalSpinZ]

/-- Lattice translation operator $\mathcal{T}$ on `QubitSpace L` (Section 2, lines 463–468),
acting on tensor products by
$\mathcal{T}(\psi_1 \otimes \psi_2 \otimes \cdots \otimes \psi_L) =
\psi_2 \otimes \cdots \otimes \psi_L \otimes \psi_1$. -/
def translationOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  permOp (finRotate L).symm

/-- Lattice reflection operator $\mathcal{R}$ on `QubitSpace L` (Section 2, lines 480–485),
acting on tensor products by
$\mathcal{R}(\psi_1 \otimes \cdots \otimes \psi_L) = \psi_L \otimes \cdots \otimes \psi_1$. -/
def reflectionOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  permOp Fin.revPerm

lemma translationOp_def (L : ℕ) : translationOp L = permOp (finRotate L).symm := by rfl
lemma reflectionOp_def (L : ℕ) : reflectionOp L = permOp Fin.revPerm := by rfl

lemma translationOp_ket (y : Fin L → Bool) :
    translationOp L (ket y) = ket (y ∘ finRotate L) := by
  rw [translationOp_def, permOp_ket]
  rfl

lemma reflectionOp_ket (y : Fin L → Bool) :
    reflectionOp L (ket y) = ket (y ∘ Fin.revPerm) := by
  rw [reflectionOp_def, permOp_ket]
  rfl

lemma inner_translationOp_translationOp (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪translationOp L φ, translationOp L ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  inner_permOp_permOp (finRotate L).symm φ ψ

lemma inner_reflectionOp_reflectionOp (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪reflectionOp L φ, reflectionOp L ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  inner_permOp_permOp Fin.revPerm φ ψ

@[simp]
lemma adjoint_translationOp (L : ℕ) :
    LinearMap.adjoint (translationOp L) = permOp (finRotate L) := by
  rw [translationOp_def, adjoint_permOp, Equiv.symm_symm]

@[simp]
lemma adjoint_reflectionOp (L : ℕ) :
    LinearMap.adjoint (reflectionOp L) = reflectionOp L := by
  rw [reflectionOp_def, adjoint_permOp]
  rfl

lemma isSymmetric_reflectionOp (L : ℕ) : (reflectionOp L).IsSymmetric := by
  intro φ ψ
  have h := LinearMap.adjoint_inner_right (reflectionOp L) φ ψ
  rw [adjoint_reflectionOp] at h
  exact h.symm

lemma reflectionOp_comp_self (L : ℕ) : reflectionOp L ∘ₗ reflectionOp L = LinearMap.id := by
  rw [reflectionOp_def, ← permOp_mul]
  have h : (Fin.revPerm : Equiv.Perm (Fin L)) * Fin.revPerm = 1 := by
    ext i; simp
  rw [h, permOp_one]

/-- Conjugation relation between reflection and rotation on `Fin L`:
`Fin.revPerm (finRotate L α) = (finRotate L).symm (Fin.revPerm α)`. -/
lemma revPerm_finRotate (L : ℕ) (α : Fin L) :
    Fin.revPerm (finRotate L α) = (finRotate L).symm (Fin.revPerm α) := by
  cases L with
  | zero => exact Fin.elim0 α
  | succ m =>
    apply (finRotate (m + 1)).injective
    simp only [Equiv.apply_symm_apply]
    by_cases hlast : α = Fin.last m
    · subst hlast
      rw [finRotate_last]
      have h0 : Fin.revPerm (0 : Fin (m + 1)) = Fin.last m := by ext; simp
      have hl : Fin.revPerm (Fin.last m) = (0 : Fin (m + 1)) := by ext; simp
      rw [h0, hl, finRotate_last]
    · have h1 : (finRotate (m + 1) α : ℕ) = α.1 + 1 := coe_finRotate_of_ne_last hlast
      have hlt : α.1 < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp α.2) (fun h ↦ hlast (Fin.ext h))
      have hne : Fin.revPerm (finRotate (m + 1) α) ≠ Fin.last m := by
        intro heq
        have hval := congrArg Fin.val heq
        simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_last, h1] at hval
        omega
      apply Fin.ext
      rw [coe_finRotate_of_ne_last hne]
      simp only [Fin.revPerm_apply, Fin.val_rev, h1]
      omega

/-- Dihedral relation $\mathcal{T}\mathcal{R}\mathcal{T}\mathcal{R} = \mathbbm{1}$. -/
lemma translationOp_comp_reflectionOp_involutive (L : ℕ) :
    (translationOp L ∘ₗ reflectionOp L) ∘ₗ (translationOp L ∘ₗ reflectionOp L) = LinearMap.id := by
  rw [translationOp_def, reflectionOp_def, ← permOp_mul, ← permOp_mul]
  have h : ((finRotate L).symm * Fin.revPerm) * ((finRotate L).symm * Fin.revPerm) = 1 := by
    ext α
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have hrev : ∀ β : Fin L, Fin.revPerm ((finRotate L).symm β) = finRotate L (Fin.revPerm β) := by
      intro β
      have hb := revPerm_finRotate L ((finRotate L).symm β)
      rw [Equiv.apply_symm_apply] at hb
      have h' := congrArg (finRotate L) hb
      rw [Equiv.apply_symm_apply] at h'
      exact h'.symm
    rw [hrev, Equiv.symm_apply_apply]
    simp
  rw [h, permOp_one]

/-- Global spin-flip unitary $\mathcal{F} = \exp(i\pi S^{(1)}_{\mathrm{tot}}) =
i^L \prod_{\alpha} \sigma^x_\alpha$ (Section 2, line 706). -/
noncomputable def spinFlipOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L where
  toFun ψ := WithLp.toLp 2 fun x ↦ Complex.I ^ L * ψ.ofLp (fun α ↦ !(x α))
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]

lemma spinFlipOp_def (L : ℕ) (ψ : QubitSpace L) :
    spinFlipOp L ψ = WithLp.toLp 2 (fun x ↦ Complex.I ^ L * ψ.ofLp (fun α ↦ !(x α))) := by rfl

@[simp]
lemma spinFlipOp_apply (L : ℕ) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinFlipOp L ψ).ofLp x = Complex.I ^ L * ψ.ofLp (fun α ↦ !(x α)) := by rfl

/-- `spinFlipOp L` is unitary (preserves inner products). -/
lemma inner_spinFlipOp_spinFlipOp (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪spinFlipOp L φ, spinFlipOp L ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, spinFlipOp_apply, Pi.star_apply]
  have hI : Complex.I ^ L * star (Complex.I ^ L) = 1 := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow]
    simp
  let e : (Fin L → Bool) ≃ (Fin L → Bool) :=
    { toFun := fun x α ↦ !(x α)
      invFun := fun x α ↦ !(x α)
      left_inv := fun x ↦ by funext α; simp
      right_inv := fun x ↦ by funext α; simp }
  rw [← Fintype.sum_equiv e (fun x ↦ ψ.ofLp (e x) * star (φ.ofLp (e x)))
    (fun x ↦ ψ.ofLp x * star (φ.ofLp x)) (fun _ ↦ rfl)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul]
  calc
    Complex.I ^ L * ψ.ofLp (e x) * (star (φ.ofLp (e x)) * star (Complex.I ^ L))
        = (Complex.I ^ L * star (Complex.I ^ L)) * (ψ.ofLp (e x) * star (φ.ofLp (e x))) := by
          ring
    _ = ψ.ofLp (e x) * star (φ.ofLp (e x)) := by rw [hI, one_mul]

/-- For even $L$, $\mathcal{F}^2 = \mathbbm{1}$ and $\mathcal{F}^* = \mathcal{F}$. -/
lemma spinFlipOp_comp_self_of_even {L : ℕ} (hL : Even L) :
    spinFlipOp L ∘ₗ spinFlipOp L = LinearMap.id := by
  obtain ⟨m, rfl⟩ := hL
  ext ψ x
  have hI : Complex.I ^ (m + m) * Complex.I ^ (m + m) = 1 := by
    have : Complex.I ^ (m + m) = (-1 : ℂ) ^ m := by
      rw [← two_mul, pow_mul, Complex.I_sq]
    rw [this, ← mul_pow]
    simp
  simp only [LinearMap.comp_apply, LinearMap.id_apply, spinFlipOp_apply, Bool.not_not, ← mul_assoc,
    hI, one_mul]

lemma adjoint_spinFlipOp_of_even {L : ℕ} (hL : Even L) :
    LinearMap.adjoint (spinFlipOp L) = spinFlipOp L := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, ← inner_spinFlipOp_spinFlipOp L (spinFlipOp L φ) ψ]
  have h : spinFlipOp L (spinFlipOp L φ) = φ := by
    rw [← LinearMap.comp_apply, spinFlipOp_comp_self_of_even hL, LinearMap.id_apply]
  rw [h]

lemma isSymmetric_spinFlipOp_of_even {L : ℕ} (hL : Even L) : (spinFlipOp L).IsSymmetric := by
  intro φ ψ
  have h := LinearMap.adjoint_inner_right (spinFlipOp L) φ ψ
  rw [adjoint_spinFlipOp_of_even hL] at h
  exact h.symm

/-- Conjugation by $\mathcal{F}$ maps $S^{(1)}_\alpha \mapsto S^{(1)}_\alpha$,
$S^{(2)}_\alpha \mapsto -S^{(2)}_\alpha$, $S^{(3)}_\alpha \mapsto -S^{(3)}_\alpha$, and
$S^+_\alpha \leftrightarrow S^-_\alpha$. -/
lemma spinFlipOp_comp_spinX (α : Fin L) :
    spinFlipOp L ∘ₗ spinX α = spinX α ∘ₗ spinFlipOp L := by
  ext ψ x
  have hf : (fun β ↦ !(bitFlip α x β)) = bitFlip α (fun β ↦ !(x β)) := by
    funext β
    by_cases h : β = α <;> simp [bitFlip_eval, h]
  simp only [LinearMap.comp_apply, spinFlipOp_apply, spinX_apply, hf]
  ring

lemma spinFlipOp_comp_spinY (α : Fin L) :
    spinFlipOp L ∘ₗ spinY α = -(spinY α ∘ₗ spinFlipOp L) := by
  ext ψ x
  have hf : (fun β ↦ !(bitFlip α x β)) = bitFlip α (fun β ↦ !(x β)) := by
    funext β
    by_cases h : β = α <;> simp [bitFlip_eval, h]
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, PiLp.neg_apply, spinFlipOp_apply,
    spinY_apply, hf]
  cases x α <;> simp <;> ring

lemma spinFlipOp_comp_spinZ (α : Fin L) :
    spinFlipOp L ∘ₗ spinZ α = -(spinZ α ∘ₗ spinFlipOp L) := by
  ext ψ x
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, PiLp.neg_apply, spinFlipOp_apply,
    spinZ_apply]
  cases x α <;> simp <;> ring

lemma spinFlipOp_comp_spinPlus (α : Fin L) :
    spinFlipOp L ∘ₗ spinPlus α = spinMinus α ∘ₗ spinFlipOp L := by
  ext ψ x
  have hf : (fun β ↦ !(bitFlip α x β)) = bitFlip α (fun β ↦ !(x β)) := by
    funext β
    by_cases h : β = α <;> simp [bitFlip_eval, h]
  simp only [LinearMap.comp_apply, spinFlipOp_apply, spinPlus_apply, spinMinus_apply, hf]
  cases x α <;> simp

lemma spinFlipOp_comp_spinMinus (α : Fin L) :
    spinFlipOp L ∘ₗ spinMinus α = spinPlus α ∘ₗ spinFlipOp L := by
  ext ψ x
  have hf : (fun β ↦ !(bitFlip α x β)) = bitFlip α (fun β ↦ !(x β)) := by
    funext β
    by_cases h : β = α <;> simp [bitFlip_eval, h]
  simp only [LinearMap.comp_apply, spinFlipOp_apply, spinPlus_apply, spinMinus_apply, hf]
  cases x α <;> simp

lemma spinFlipOp_comp_permOp (σ : Equiv.Perm (Fin L)) :
    spinFlipOp L ∘ₗ permOp σ = permOp σ ∘ₗ spinFlipOp L := by
  ext ψ x; rfl

lemma spinFlipOp_comp_casimirOp (L : ℕ) :
    spinFlipOp L ∘ₗ casimirOp L = casimirOp L ∘ₗ spinFlipOp L := by
  have hx : spinFlipOp L ∘ₗ totalSpinX L = totalSpinX L ∘ₗ spinFlipOp L := by
    rw [totalSpinX_def, linearMap_comp_sum, linearMap_sum_comp]
    exact Finset.sum_congr rfl fun α _ ↦ spinFlipOp_comp_spinX α
  have hy : spinFlipOp L ∘ₗ totalSpinY L = -(totalSpinY L ∘ₗ spinFlipOp L) := by
    rw [totalSpinY_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ spinFlipOp_comp_spinY α
  have hz : spinFlipOp L ∘ₗ totalSpinZ L = -(totalSpinZ L ∘ₗ spinFlipOp L) := by
    rw [totalSpinZ_def, linearMap_comp_sum, linearMap_sum_comp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ spinFlipOp_comp_spinZ α
  simp only [casimirOp_def, LinearMap.comp_add, LinearMap.add_comp]
  have hxx : spinFlipOp L ∘ₗ (totalSpinX L ∘ₗ totalSpinX L) =
      (totalSpinX L ∘ₗ totalSpinX L) ∘ₗ spinFlipOp L := by
    rw [← LinearMap.comp_assoc, hx, LinearMap.comp_assoc, hx, ← LinearMap.comp_assoc]
  have hyy : spinFlipOp L ∘ₗ (totalSpinY L ∘ₗ totalSpinY L) =
      (totalSpinY L ∘ₗ totalSpinY L) ∘ₗ spinFlipOp L := by
    rw [← LinearMap.comp_assoc, hy, LinearMap.neg_comp, LinearMap.comp_assoc, hy,
      LinearMap.comp_neg, neg_neg, ← LinearMap.comp_assoc]
  have hzz : spinFlipOp L ∘ₗ (totalSpinZ L ∘ₗ totalSpinZ L) =
      (totalSpinZ L ∘ₗ totalSpinZ L) ∘ₗ spinFlipOp L := by
    rw [← LinearMap.comp_assoc, hz, LinearMap.neg_comp, LinearMap.comp_assoc, hz,
      LinearMap.comp_neg, neg_neg, ← LinearMap.comp_assoc]
  rw [hxx, hyy, hzz]

/-- The shifted reflection-flip unitary $U = \mathcal{T}\mathcal{R}\mathcal{F}$, which is
self-adjoint and unitary for even $L$ and satisfies $U^* \widehat{S}^+_\ell U =
\widehat{S}^-_{-\ell}$. -/
noncomputable def shiftedReflectFlipOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L

lemma shiftedReflectFlipOp_def (L : ℕ) :
    shiftedReflectFlipOp L = translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L := by rfl

lemma inner_shiftedReflectFlipOp (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪shiftedReflectFlipOp L φ, shiftedReflectFlipOp L ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  simp only [shiftedReflectFlipOp_def, LinearMap.comp_apply, inner_translationOp_translationOp,
    inner_reflectionOp_reflectionOp, inner_spinFlipOp_spinFlipOp]

lemma shiftedReflectFlipOp_comp_self_of_even {L : ℕ} (hL : Even L) :
    shiftedReflectFlipOp L ∘ₗ shiftedReflectFlipOp L = LinearMap.id := by
  rw [shiftedReflectFlipOp_def]
  have h1 : spinFlipOp L ∘ₗ (translationOp L ∘ₗ reflectionOp L) =
      (translationOp L ∘ₗ reflectionOp L) ∘ₗ spinFlipOp L := by
    rw [translationOp_def, reflectionOp_def, ← permOp_mul, spinFlipOp_comp_permOp]
  calc
    (translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L) ∘ₗ
        (translationOp L ∘ₗ reflectionOp L ∘ₗ spinFlipOp L)
        = (translationOp L ∘ₗ reflectionOp L) ∘ₗ
            (spinFlipOp L ∘ₗ (translationOp L ∘ₗ reflectionOp L)) ∘ₗ spinFlipOp L := by
          simp only [LinearMap.comp_assoc]
    _ = ((translationOp L ∘ₗ reflectionOp L) ∘ₗ (translationOp L ∘ₗ reflectionOp L)) ∘ₗ
          (spinFlipOp L ∘ₗ spinFlipOp L) := by
          rw [h1]; simp only [LinearMap.comp_assoc]
    _ = LinearMap.id := by
          rw [translationOp_comp_reflectionOp_involutive, spinFlipOp_comp_self_of_even hL,
            LinearMap.comp_id]

lemma adjoint_shiftedReflectFlipOp_of_even {L : ℕ} (hL : Even L) :
    LinearMap.adjoint (shiftedReflectFlipOp L) = shiftedReflectFlipOp L := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right,
    ← inner_shiftedReflectFlipOp L (shiftedReflectFlipOp L φ) ψ]
  have h : shiftedReflectFlipOp L (shiftedReflectFlipOp L φ) = φ := by
    rw [← LinearMap.comp_apply, shiftedReflectFlipOp_comp_self_of_even hL, LinearMap.id_apply]
  rw [h]

lemma shiftedReflectFlipOp_comp_casimirOp (L : ℕ) :
    shiftedReflectFlipOp L ∘ₗ casimirOp L = casimirOp L ∘ₗ shiftedReflectFlipOp L := by
  rw [shiftedReflectFlipOp_def, translationOp_def, reflectionOp_def, ← LinearMap.comp_assoc,
    ← permOp_mul]
  calc
    (permOp ((finRotate L).symm * Fin.revPerm) ∘ₗ spinFlipOp L) ∘ₗ casimirOp L
        = permOp ((finRotate L).symm * Fin.revPerm) ∘ₗ (spinFlipOp L ∘ₗ casimirOp L) := by
          simp only [LinearMap.comp_assoc]
    _ = (permOp ((finRotate L).symm * Fin.revPerm) ∘ₗ casimirOp L) ∘ₗ spinFlipOp L := by
          rw [spinFlipOp_comp_casimirOp]; simp only [LinearMap.comp_assoc]
    _ = casimirOp L ∘ₗ (permOp ((finRotate L).symm * Fin.revPerm) ∘ₗ spinFlipOp L) := by
          rw [permOp_comp_casimirOp]; simp only [LinearMap.comp_assoc]

private lemma exp_spinX_site (α : Fin L) :
    NormedSpace.exp ((Complex.I * (Real.pi : ℂ)) • (spinX α).toContinuousLinearMap) =
      Complex.I • (pauliXOp α).toContinuousLinearMap := by
  set P : QubitSpace L →L[ℂ] QubitSpace L := (pauliXOp α).toContinuousLinearMap
  have hP2 : P * P = 1 := by
    ext ψ x
    change (pauliXOp α (pauliXOp α ψ)).ofLp x = ψ.ofLp x
    simp
  have harg : (Complex.I * (Real.pi : ℂ)) • (spinX α).toContinuousLinearMap =
      ((Real.pi / 2 : ℂ) * Complex.I) • P := by
    ext ψ x
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
      PiLp.smul_apply, smul_eq_mul, spinX_apply, P, pauliXOp_apply]
    ring
  rw [harg]
  have hseries : HasSum
      (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (((Real.pi / 2 : ℂ) * Complex.I) • P) ^ n)
      (Complex.I • P) := by
    have hpow : ∀ n : ℕ, (((Real.pi / 2 : ℂ) * Complex.I) • P) ^ n =
        ((Real.pi / 2 : ℂ) * Complex.I) ^ n •
          (if Even n then (1 : QubitSpace L →L[ℂ] QubitSpace L) else P) := by
      intro n
      rw [smul_pow]
      congr 1
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        by_cases hk : Even k
        · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp [hk, hodd]
        · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
          simp [hk, hev, hP2]
    have hcos : Complex.cos (Real.pi / 2 : ℂ) = 0 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
        Real.cos_pi_div_two]
      simp
    have hsin : Complex.sin (Real.pi / 2 : ℂ) = 1 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sin,
        Real.sin_pi_div_two]
      simp
    have hsplit : ∀ n : ℕ,
        (n.factorial : ℂ)⁻¹ • (((Real.pi / 2 : ℂ) * Complex.I) • P) ^ n =
          ((n.factorial : ℂ)⁻¹ * (((Real.pi / 2 : ℂ) * Complex.I) ^ n +
            (-(Real.pi / 2 : ℂ) * Complex.I) ^ n) / 2) •
            (1 : QubitSpace L →L[ℂ] QubitSpace L) +
          ((n.factorial : ℂ)⁻¹ * (((Real.pi / 2 : ℂ) * Complex.I) ^ n -
            (-(Real.pi / 2 : ℂ) * Complex.I) ^ n) / 2) • P := by
      intro n
      rw [hpow n, smul_smul]
      have hneg : (-(Real.pi / 2 : ℂ) * Complex.I) ^ n =
          (-1 : ℂ) ^ n * ((Real.pi / 2 : ℂ) * Complex.I) ^ n := by
        rw [neg_mul, neg_eq_neg_one_mul, mul_pow]
      rw [hneg]
      by_cases hn : Even n
      · simp only [hn, ↓reduceIte, hn.neg_one_pow, one_mul, sub_self, mul_zero, zero_div,
          zero_smul, add_zero]
        congr 1; ring
      · have hodd : Odd n := Nat.not_even_iff_odd.mp hn
        simp only [hn, ↓reduceIte, hodd.neg_one_pow, neg_one_mul, add_neg_cancel, mul_zero,
          zero_div, zero_smul, zero_add]
        congr 1; ring
    have he1 := NormedSpace.expSeries_div_hasSum_exp ((Real.pi / 2 : ℂ) * Complex.I)
    have he2 := NormedSpace.expSeries_div_hasSum_exp (-(Real.pi / 2 : ℂ) * Complex.I)
    have hsum1 := ((he1.add he2).div_const 2).smul_const (1 : QubitSpace L →L[ℂ] QubitSpace L)
    have hsum2 := ((he1.sub he2).div_const 2).smul_const P
    have htot := hsum1.add hsum2
    have hval1 : (NormedSpace.exp ((Real.pi / 2 : ℂ) * Complex.I) +
        NormedSpace.exp (-(Real.pi / 2 : ℂ) * Complex.I)) / 2 = 0 := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, hcos, hsin]
      ring
    have hval2 : (NormedSpace.exp ((Real.pi / 2 : ℂ) * Complex.I) -
        NormedSpace.exp (-(Real.pi / 2 : ℂ) * Complex.I)) / 2 = Complex.I := by
      rw [← Complex.exp_eq_exp_ℂ, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, hcos, hsin]
      ring
    rw [hval1, hval2, zero_smul, zero_add] at htot
    refine htot.congr_fun fun n ↦ ?_
    rw [hsplit n]
    simp only [div_eq_mul_inv, mul_comm ((n.factorial : ℂ)⁻¹)]
    ring_nf
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  exact hseries.tsum_eq

private lemma exp_sum_spinX_apply (s : Finset (Fin L)) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (NormedSpace.exp
        (∑ α ∈ s, (Complex.I * (Real.pi : ℂ)) • (spinX α).toContinuousLinearMap) ψ).ofLp x =
      Complex.I ^ s.card * ψ.ofLp (fun β ↦ if β ∈ s then !(x β) else x β) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp [NormedSpace.exp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hcomm : Commute ((Complex.I * (Real.pi : ℂ)) • (spinX a).toContinuousLinearMap)
        (∑ α ∈ s, (Complex.I * (Real.pi : ℂ)) • (spinX α).toContinuousLinearMap) := by
      refine Commute.sum_right _ _ _ fun α _ ↦ ?_
      ext φ y
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        smul_apply, LinearMap.coe_toContinuousLinearMap', PiLp.smul_apply, smul_eq_mul,
        spinX_apply, bitFlip_comm]
    rw [NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace L →L[ℂ] QubitSpace L)).symm ▸
        edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace L →L[ℂ] QubitSpace L)).symm ▸
        edist_lt_top _ _),
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, exp_spinX_site a]
    simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
      PiLp.smul_apply, smul_eq_mul, pauliXOp_apply, ih, Finset.card_insert_of_notMem ha,
      pow_succ', mul_assoc]
    have hfun : (fun β ↦ if β ∈ s then !bitFlip a x β else bitFlip a x β) =
        (fun β ↦ if β ∈ insert a s then !x β else x β) := by
      funext β
      by_cases hβa : β = a
      · subst hβa; simp [ha]
      · simp [hβa, bitFlip_ne x hβa]
    rw [hfun]

/-- Exponential representation $\mathcal{F} = \exp(i \pi S^{(1)}_{\mathrm{tot}})$ matching
Section 2, line 706. -/
theorem spinFlipOp_eq_exp (L : ℕ) :
    spinFlipOp L =
      (NormedSpace.exp ((Complex.I * Real.pi) • (totalSpinX L).toContinuousLinearMap) :
        QubitSpace L →L[ℂ] QubitSpace L).toLinearMap := by
  have htot_sum : (Complex.I * (Real.pi : ℂ)) • (totalSpinX L).toContinuousLinearMap =
      ∑ α : Fin L, (Complex.I * (Real.pi : ℂ)) • (spinX α).toContinuousLinearMap := by
    ext ψ x
    simp [totalSpinX_def, Finset.mul_sum]
  ext ψ x
  rw [spinFlipOp_apply, ContinuousLinearMap.coe_coe, htot_sum, exp_sum_spinX_apply]
  simp

end Symmetries

end Papers.arxiv_2307_12773
