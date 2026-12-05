module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Spin-1/2 Operators, Total Spin, and Casimir Algebra

This module formalizes the single-site spin-$1/2$ operators, total spin operators, and total
spin Casimir operator from Section 1 of Heson, Starr, and Thornton (`arXiv:2307.12773v1`), on the
canonical multi-qubit Hilbert space
`QuantumInformation.QubitSpace L = EuclideanSpace ℂ (Fin L → Bool)`.

## Main declarations

* `Papers.arxiv_2307_12773.spinX`, `spinY`, `spinZ`, `spinPlus`, `spinMinus`: single-site
  spin-$1/2$ operators $S^{(\nu)}_\alpha$ and ladder operators $S^\pm_\alpha$.
* `Papers.arxiv_2307_12773.totalSpinX`, `totalSpinY`, `totalSpinZ`, `totalSpinPlus`,
  `totalSpinMinus`, `casimirOp`, `downCount`: total spin operators $S^{(\nu)}_{\mathrm{tot}}$,
  total ladder operators $S^\pm_{\mathrm{tot}}$, Casimir operator $\mathcal{C}_{\mathrm{tot}}$,
  and down-spin count of a computational basis bitstring.
* `Papers.arxiv_2307_12773.casimirOp_eq_z_sq_add_z_add_minus_plus`,
  `Papers.arxiv_2307_12773.norm_sq_totalSpinMinus_sub_totalSpinPlus`: ladder identities for the
  Casimir operator and total raising/lowering norms.

## Source correspondence

* Section 1 (lines 146–194): Pauli spin-$1/2$ operators, localized operators $S^{(\nu)}_\alpha$
  and $S^\pm_\alpha$, total spin $S^{(\nu)}_{\mathrm{tot}}$, and Casimir operator
  $\mathcal{C}_{\mathrm{tot}}$.

## Formalization Notes

None in this module.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

/-! ### Linear-map composition helpers -/

section Helpers

lemma linearMap_comp_sum {ι : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (s : Finset ι) (A : H →ₗ[ℂ] H) (f : ι → H →ₗ[ℂ] H) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, A ∘ₗ f i := by
  ext v
  simp [LinearMap.sum_apply, map_sum]

lemma linearMap_sum_comp {ι : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H]
    (s : Finset ι) (f : ι → H →ₗ[ℂ] H) (A : H →ₗ[ℂ] H) :
    (∑ i ∈ s, f i) ∘ₗ A = ∑ i ∈ s, f i ∘ₗ A := by
  ext v
  simp [LinearMap.sum_apply]

/-- Symmetry of a finite sum of symmetric linear operators. -/
lemma isSymmetric_finset_sum {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (s : Finset ι) (f : ι → H →ₗ[ℂ] H)
    (hf : ∀ i ∈ s, (f i).IsSymmetric) : (∑ i ∈ s, f i).IsSymmetric := by
  intro φ ψ
  simp only [LinearMap.sum_apply, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun i hi ↦ hf i hi φ ψ

end Helpers

/-! ### Single-site spin-1/2 operators -/

section SingleSite

variable {L : ℕ}

/-- The single-site $x$-spin operator $S^{(1)}_\alpha = \frac{1}{2}\sigma^x_\alpha$ on
`QubitSpace L`. -/
noncomputable def spinX (α : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  (1 / 2 : ℂ) • pauliXOp α

/-- The single-site $y$-spin operator $S^{(2)}_\alpha = \frac{1}{2}\sigma^y_\alpha$ on
`QubitSpace L`. -/
noncomputable def spinY (α : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  (1 / 2 : ℂ) • pauliYOp α

/-- The single-site $z$-spin operator $S^{(3)}_\alpha = \frac{1}{2}\sigma^z_\alpha$ on
`QubitSpace L`. -/
noncomputable def spinZ (α : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  (1 / 2 : ℂ) • pauliZOp α

/-- The single-site spin-raising operator $S^+_\alpha = S^{(1)}_\alpha + i S^{(2)}_\alpha$ on
`QubitSpace L`. -/
noncomputable def spinPlus (α : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  spinX α + Complex.I • spinY α

/-- The single-site spin-lowering operator $S^-_\alpha = S^{(1)}_\alpha - i S^{(2)}_\alpha$ on
`QubitSpace L`. -/
noncomputable def spinMinus (α : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  spinX α - Complex.I • spinY α

lemma spinX_def (α : Fin L) : spinX α = (1 / 2 : ℂ) • pauliXOp α := by rfl
lemma spinY_def (α : Fin L) : spinY α = (1 / 2 : ℂ) • pauliYOp α := by rfl
lemma spinZ_def (α : Fin L) : spinZ α = (1 / 2 : ℂ) • pauliZOp α := by rfl
lemma spinPlus_def (α : Fin L) : spinPlus α = spinX α + Complex.I • spinY α := by rfl
lemma spinMinus_def (α : Fin L) : spinMinus α = spinX α - Complex.I • spinY α := by rfl

@[simp]
lemma spinX_apply (α : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinX α ψ).ofLp x = (1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) := by rfl

@[simp]
lemma spinY_apply (α : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinY α ψ).ofLp x = (1 / 2 : ℂ) * (-Complex.I * (bitSpin (x α) : ℂ) *
      ψ.ofLp (bitFlip α x)) := by rfl

@[simp]
lemma spinZ_apply (α : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinZ α ψ).ofLp x = (1 / 2 : ℂ) * ((bitSpin (x α) : ℂ) * ψ.ofLp x) := by rfl

@[simp]
lemma spinPlus_apply (α : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinPlus α ψ).ofLp x = if x α then 0 else ψ.ofLp (bitFlip α x) := by
  change (spinX α ψ).ofLp x + Complex.I * (spinY α ψ).ofLp x = _
  simp only [spinX_apply, spinY_apply]
  cases h : x α <;> simp only [bitSpin_false, bitSpin_true, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_one, Complex.ofReal_neg]
  · linear_combination -(1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq
  · linear_combination (1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq

@[simp]
lemma spinMinus_apply (α : Fin L) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (spinMinus α ψ).ofLp x = if x α then ψ.ofLp (bitFlip α x) else 0 := by
  change (spinX α ψ).ofLp x - Complex.I * (spinY α ψ).ofLp x = _
  simp only [spinX_apply, spinY_apply]
  cases h : x α <;> simp only [bitSpin_false, bitSpin_true, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_one, Complex.ofReal_neg]
  · linear_combination (1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq
  · linear_combination -(1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq

/-- Action of $S^{(3)}_\alpha$ on a computational basis ket. -/
lemma spinZ_ket (α : Fin L) (x : Fin L → Bool) :
    spinZ α (ket x) = ((1 / 2 : ℂ) * (bitSpin (x α) : ℂ)) • ket x := by
  ext y
  simp only [spinZ_apply, ket_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs with h <;> simp [h]

/-- Action of $S^+_\alpha$ on a computational basis ket: flips `true` ($\downarrow$) to
`false` ($\uparrow$) and annihilates `false` ($\uparrow$). -/
lemma spinPlus_ket (α : Fin L) (x : Fin L → Bool) :
    spinPlus α (ket x) = if x α then ket (bitFlip α x) else 0 := by
  ext y
  cases hx : x α
  · simp only [Bool.false_eq_true, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, spinPlus_apply,
      ket_apply]
    split_ifs with hy hfy
    · rfl
    · exfalso
      have := congrFun hfy α
      simp [hy, hx] at this
    · rfl
  · simp only [↓reduceIte, spinPlus_apply, ket_apply]
    by_cases hy : y = bitFlip α x
    · subst hy
      simp [hx]
    · have hfy : bitFlip α y ≠ x := fun h ↦ hy (by rw [← h, bitFlip_bitFlip])
      simp [hy, hfy]

/-- Action of $S^-_\alpha$ on a computational basis ket: flips `false` ($\uparrow$) to
`true` ($\downarrow$) and annihilates `true` ($\downarrow$). -/
lemma spinMinus_ket (α : Fin L) (x : Fin L → Bool) :
    spinMinus α (ket x) = if x α then 0 else ket (bitFlip α x) := by
  ext y
  cases hx : x α
  · simp only [Bool.false_eq_true, ↓reduceIte, spinMinus_apply, ket_apply]
    by_cases hy : y = bitFlip α x
    · subst hy
      simp [hx]
    · have hfy : bitFlip α y ≠ x := fun h ↦ hy (by rw [← h, bitFlip_bitFlip])
      simp [hy, hfy]
  · simp only [↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, spinMinus_apply, ket_apply]
    split_ifs with hy hfy
    · exfalso
      have := congrFun hfy α
      simp [hy, hx] at this
    · rfl
    · rfl

/-- $S^{(1)}_\alpha$ is self-adjoint (Hermitian). -/
lemma isSymmetric_spinX (α : Fin L) : (spinX α).IsSymmetric := by
  intro φ ψ
  simp only [spinX_def, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
  rw [isSymmetric_pauliXOp α φ ψ]
  simp [map_ofNat]

/-- $S^{(2)}_\alpha$ is self-adjoint (Hermitian). -/
lemma isSymmetric_spinY (α : Fin L) : (spinY α).IsSymmetric := by
  intro φ ψ
  simp only [spinY_def, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
  rw [isSymmetric_pauliYOp α φ ψ]
  simp [map_ofNat]

/-- $S^{(3)}_\alpha$ is self-adjoint (Hermitian). -/
lemma isSymmetric_spinZ (α : Fin L) : (spinZ α).IsSymmetric := by
  intro φ ψ
  simp only [spinZ_def, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
  rw [isSymmetric_pauliZOp α φ ψ]
  simp [map_ofNat]

/-- The adjoint of $S^+_\alpha$ is $S^-_\alpha$. -/
lemma inner_spinPlus_left (α : Fin L) (φ ψ : QubitSpace L) :
    ⟪spinPlus α φ, ψ⟫_ℂ = ⟪φ, spinMinus α ψ⟫_ℂ := by
  simp only [spinPlus_def, spinMinus_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right]
  rw [isSymmetric_spinX α φ ψ, isSymmetric_spinY α φ ψ, Complex.conj_I, neg_mul, sub_eq_add_neg]

/-- The adjoint of $S^-_\alpha$ is $S^+_\alpha$. -/
lemma inner_spinMinus_left (α : Fin L) (φ ψ : QubitSpace L) :
    ⟪spinMinus α φ, ψ⟫_ℂ = ⟪φ, spinPlus α ψ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_spinPlus_left α ψ φ, inner_conj_symm]

@[simp]
lemma adjoint_spinPlus (α : Fin L) : LinearMap.adjoint (spinPlus α) = spinMinus α := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_spinPlus_left]

@[simp]
lemma adjoint_spinMinus (α : Fin L) : LinearMap.adjoint (spinMinus α) = spinPlus α := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_spinMinus_left]

/-- Same-site nilpotency $(S^+_\alpha)^2 = 0$. -/
@[simp]
lemma spinPlus_comp_spinPlus_same (α : Fin L) : spinPlus α ∘ₗ spinPlus α = 0 := by
  ext ψ x
  cases h : x α <;> simp [h]

/-- Same-site nilpotency $(S^-_\alpha)^2 = 0$. -/
@[simp]
lemma spinMinus_comp_spinMinus_same (α : Fin L) : spinMinus α ∘ₗ spinMinus α = 0 := by
  ext ψ x
  cases h : x α <;> simp [h]

/-- Same-site Lie relation $[S^+_\alpha, S^-_\alpha] = 2 S^{(3)}_\alpha$. -/
lemma commutatorOp_spinPlus_spinMinus_same (α : Fin L) :
    commutatorOp (spinPlus α) (spinMinus α) = (2 : ℂ) • spinZ α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinPlus_apply, spinMinus_apply,
    LinearMap.smul_apply, PiLp.smul_apply, spinZ_apply, smul_eq_mul]
  cases h : x α <;> simp [h]

/-- Same-site Lie relation $[S^{(3)}_\alpha, S^+_\alpha] = S^+_\alpha$. -/
lemma commutatorOp_spinZ_spinPlus_same (α : Fin L) :
    commutatorOp (spinZ α) (spinPlus α) = spinPlus α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinZ_apply, spinPlus_apply]
  cases h : x α
  · simp [h]; ring
  · simp

/-- Same-site Lie relation $[S^{(3)}_\alpha, S^-_\alpha] = -S^-_\alpha$. -/
lemma commutatorOp_spinZ_spinMinus_same (α : Fin L) :
    commutatorOp (spinZ α) (spinMinus α) = -spinMinus α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinZ_apply, spinMinus_apply,
    LinearMap.neg_apply, PiLp.neg_apply]
  cases h : x α
  · simp
  · simp [h]; ring

/-- Same-site Lie relation $[S^{(1)}_\alpha, S^{(2)}_\alpha] = i S^{(3)}_\alpha$. -/
lemma commutatorOp_spinX_spinY_same (α : Fin L) :
    commutatorOp (spinX α) (spinY α) = Complex.I • spinZ α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinX_apply, spinY_apply, LinearMap.smul_apply,
    PiLp.smul_apply, spinZ_apply, smul_eq_mul]
  cases h : x α <;> simp [h] <;> ring

/-- Same-site Lie relation $[S^{(2)}_\alpha, S^{(3)}_\alpha] = i S^{(1)}_\alpha$. -/
lemma commutatorOp_spinY_spinZ_same (α : Fin L) :
    commutatorOp (spinY α) (spinZ α) = Complex.I • spinX α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinY_apply, spinZ_apply, LinearMap.smul_apply,
    PiLp.smul_apply, spinX_apply, smul_eq_mul]
  cases h : x α <;> simp [h] <;> ring

/-- Same-site Lie relation $[S^{(3)}_\alpha, S^{(1)}_\alpha] = i S^{(2)}_\alpha$. -/
lemma commutatorOp_spinZ_spinX_same (α : Fin L) :
    commutatorOp (spinZ α) (spinX α) = Complex.I • spinY α := by
  ext ψ x
  simp only [commutatorOp_apply, PiLp.sub_apply, spinZ_apply, spinX_apply, LinearMap.smul_apply,
    PiLp.smul_apply, spinY_apply, smul_eq_mul]
  cases h : x α
  · simp only [bitFlip_same, h, Bool.not_false, bitSpin_false, bitSpin_true,
      Complex.ofReal_one, Complex.ofReal_neg]
    linear_combination (1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq
  · simp only [bitFlip_same, h, Bool.not_true, bitSpin_false, bitSpin_true,
      Complex.ofReal_one, Complex.ofReal_neg]
    linear_combination -(1 / 2 : ℂ) * ψ.ofLp (bitFlip α x) * Complex.I_sq

/-- All single-site $S^+_\alpha$ operators commute pairwise. -/
lemma spinPlus_comm (α β : Fin L) : spinPlus α ∘ₗ spinPlus β = spinPlus β ∘ₗ spinPlus α := by
  ext ψ x
  by_cases h : α = β
  · subst h; rfl
  · simp only [LinearMap.comp_apply, spinPlus_apply, bitFlip_ne x h, bitFlip_ne x (Ne.symm h)]
    cases x α <;> cases x β <;> simp [bitFlip_comm]

/-- All single-site $S^-_\alpha$ operators commute pairwise. -/
lemma spinMinus_comm (α β : Fin L) : spinMinus α ∘ₗ spinMinus β = spinMinus β ∘ₗ spinMinus α := by
  ext ψ x
  by_cases h : α = β
  · subst h; rfl
  · simp only [LinearMap.comp_apply, spinMinus_apply, bitFlip_ne x h, bitFlip_ne x (Ne.symm h)]
    cases x α <;> cases x β <;> simp [bitFlip_comm]

/-- All single-site $S^{(3)}_\alpha$ operators commute pairwise. -/
lemma spinZ_comm (α β : Fin L) : spinZ α ∘ₗ spinZ β = spinZ β ∘ₗ spinZ α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinZ_apply]
  ring

/-- All single-site $S^{(1)}_\alpha$ operators commute pairwise. -/
lemma spinX_comm (α β : Fin L) : spinX α ∘ₗ spinX β = spinX β ∘ₗ spinX α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinX_apply, bitFlip_comm]

/-- All single-site $S^{(2)}_\alpha$ operators commute pairwise. -/
lemma spinY_comm (α β : Fin L) : spinY α ∘ₗ spinY β = spinY β ∘ₗ spinY α := by
  ext ψ x
  by_cases h : α = β
  · subst h; rfl
  · simp only [LinearMap.comp_apply, spinY_apply, bitFlip_ne x h, bitFlip_ne x (Ne.symm h),
      bitFlip_comm]
    ring

/-- Distinct-site operators $S^+_\alpha$ and $S^-_\beta$ commute. -/
lemma spinPlus_spinMinus_comm {α β : Fin L} (h : α ≠ β) :
    spinPlus α ∘ₗ spinMinus β = spinMinus β ∘ₗ spinPlus α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinPlus_apply, spinMinus_apply, bitFlip_ne x h,
    bitFlip_ne x h.symm]
  cases x α <;> cases x β <;> simp [bitFlip_comm]

/-- Distinct-site operators $S^{(3)}_\alpha$ and $S^+_\beta$ commute. -/
lemma spinZ_spinPlus_comm {α β : Fin L} (h : α ≠ β) :
    spinZ α ∘ₗ spinPlus β = spinPlus β ∘ₗ spinZ α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinZ_apply, spinPlus_apply, bitFlip_ne x h]
  cases x β <;> simp

/-- Distinct-site operators $S^{(3)}_\alpha$ and $S^-_\beta$ commute. -/
lemma spinZ_spinMinus_comm {α β : Fin L} (h : α ≠ β) :
    spinZ α ∘ₗ spinMinus β = spinMinus β ∘ₗ spinZ α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinZ_apply, spinMinus_apply, bitFlip_ne x h]
  cases x β <;> simp

/-- Distinct-site operators $S^{(1)}_\alpha$ and $S^{(2)}_\beta$ commute. -/
lemma spinX_spinY_comm {α β : Fin L} (h : α ≠ β) :
    spinX α ∘ₗ spinY β = spinY β ∘ₗ spinX α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinX_apply, spinY_apply, bitFlip_ne x h.symm, bitFlip_comm]
  ring

/-- Distinct-site operators $S^{(2)}_\alpha$ and $S^{(3)}_\beta$ commute. -/
lemma spinY_spinZ_comm {α β : Fin L} (h : α ≠ β) :
    spinY α ∘ₗ spinZ β = spinZ β ∘ₗ spinY α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinY_apply, spinZ_apply, bitFlip_ne x h.symm]
  ring

/-- Distinct-site operators $S^{(3)}_\alpha$ and $S^{(1)}_\beta$ commute. -/
lemma spinZ_spinX_comm {α β : Fin L} (h : α ≠ β) :
    spinZ α ∘ₗ spinX β = spinX β ∘ₗ spinZ α := by
  ext ψ x
  simp only [LinearMap.comp_apply, spinZ_apply, spinX_apply, bitFlip_ne x h]
  ring

end SingleSite

/-! ### Total spin operators and Casimir operator -/

section TotalSpin

/-- Total $x$-spin operator $S^{(1)}_{\mathrm{tot}} = \sum_{\alpha} S^{(1)}_\alpha$. -/
noncomputable def totalSpinX (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, spinX α

/-- Total $y$-spin operator $S^{(2)}_{\mathrm{tot}} = \sum_{\alpha} S^{(2)}_\alpha$. -/
noncomputable def totalSpinY (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, spinY α

/-- Total $z$-spin operator $S^{(3)}_{\mathrm{tot}} = \sum_{\alpha} S^{(3)}_\alpha$. -/
noncomputable def totalSpinZ (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, spinZ α

/-- Total spin-raising operator $S^+_{\mathrm{tot}} = \sum_{\alpha} S^+_\alpha$. -/
noncomputable def totalSpinPlus (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, spinPlus α

/-- Total spin-lowering operator $S^-_{\mathrm{tot}} = \sum_{\alpha} S^-_\alpha$. -/
noncomputable def totalSpinMinus (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ∑ α : Fin L, spinMinus α

/-- The total spin Casimir operator
$\mathcal{C}_{\mathrm{tot}} = (S^{(1)}_{\mathrm{tot}})^2 + (S^{(2)}_{\mathrm{tot}})^2 +
(S^{(3)}_{\mathrm{tot}})^2$. -/
noncomputable def casimirOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  totalSpinX L ∘ₗ totalSpinX L + totalSpinY L ∘ₗ totalSpinY L + totalSpinZ L ∘ₗ totalSpinZ L

lemma totalSpinX_def (L : ℕ) : totalSpinX L = ∑ α : Fin L, spinX α := by rfl
lemma totalSpinY_def (L : ℕ) : totalSpinY L = ∑ α : Fin L, spinY α := by rfl
lemma totalSpinZ_def (L : ℕ) : totalSpinZ L = ∑ α : Fin L, spinZ α := by rfl
lemma totalSpinPlus_def (L : ℕ) : totalSpinPlus L = ∑ α : Fin L, spinPlus α := by rfl
lemma totalSpinMinus_def (L : ℕ) : totalSpinMinus L = ∑ α : Fin L, spinMinus α := by rfl
lemma casimirOp_def (L : ℕ) :
    casimirOp L = totalSpinX L ∘ₗ totalSpinX L + totalSpinY L ∘ₗ totalSpinY L +
      totalSpinZ L ∘ₗ totalSpinZ L := by rfl

lemma totalSpinPlus_eq (L : ℕ) :
    totalSpinPlus L = totalSpinX L + Complex.I • totalSpinY L := by
  simp only [totalSpinPlus_def, totalSpinX_def, totalSpinY_def, spinPlus_def,
    Finset.sum_add_distrib, Finset.smul_sum]

lemma totalSpinMinus_eq (L : ℕ) :
    totalSpinMinus L = totalSpinX L - Complex.I • totalSpinY L := by
  simp only [totalSpinMinus_def, totalSpinX_def, totalSpinY_def, spinMinus_def,
    Finset.sum_sub_distrib, Finset.smul_sum]

lemma isSymmetric_totalSpinX (L : ℕ) : (totalSpinX L).IsSymmetric :=
  isSymmetric_finset_sum Finset.univ _ fun α _ ↦ isSymmetric_spinX α

lemma isSymmetric_totalSpinY (L : ℕ) : (totalSpinY L).IsSymmetric :=
  isSymmetric_finset_sum Finset.univ _ fun α _ ↦ isSymmetric_spinY α

lemma isSymmetric_totalSpinZ (L : ℕ) : (totalSpinZ L).IsSymmetric :=
  isSymmetric_finset_sum Finset.univ _ fun α _ ↦ isSymmetric_spinZ α

lemma isSymmetric_casimirOp (L : ℕ) : (casimirOp L).IsSymmetric := by
  intro φ ψ
  simp only [casimirOp_def, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left,
    inner_add_right]
  rw [isSymmetric_totalSpinX L, isSymmetric_totalSpinX L, isSymmetric_totalSpinY L,
    isSymmetric_totalSpinY L, isSymmetric_totalSpinZ L, isSymmetric_totalSpinZ L]

lemma inner_totalSpinPlus_left (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪totalSpinPlus L φ, ψ⟫_ℂ = ⟪φ, totalSpinMinus L ψ⟫_ℂ := by
  simp only [totalSpinPlus_def, totalSpinMinus_def, LinearMap.sum_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun α _ ↦ inner_spinPlus_left α φ ψ

lemma inner_totalSpinMinus_left (L : ℕ) (φ ψ : QubitSpace L) :
    ⟪totalSpinMinus L φ, ψ⟫_ℂ = ⟪φ, totalSpinPlus L ψ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_totalSpinPlus_left L ψ φ, inner_conj_symm]

@[simp]
lemma adjoint_totalSpinPlus (L : ℕ) :
    LinearMap.adjoint (totalSpinPlus L) = totalSpinMinus L := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_totalSpinPlus_left]

@[simp]
lemma adjoint_totalSpinMinus (L : ℕ) :
    LinearMap.adjoint (totalSpinMinus L) = totalSpinPlus L := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.adjoint_inner_right, inner_totalSpinMinus_left]

private lemma commutatorOp_sum_sum {L : ℕ}
    (f g : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L) :
    commutatorOp (∑ α : Fin L, f α) (∑ β : Fin L, g β) =
      ∑ α : Fin L, ∑ β : Fin L, commutatorOp (f α) (g β) := by
  rw [commutatorOp_def, linearMap_sum_comp, linearMap_sum_comp]
  simp_rw [linearMap_comp_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun β α ↦ g β ∘ₗ f α)]
  simp only [← Finset.sum_sub_distrib, commutatorOp_def]

/-- Global $\mathfrak{su}(2)$ commutation relation
$[S^{(1)}_{\mathrm{tot}}, S^{(2)}_{\mathrm{tot}}] = i S^{(3)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinX_totalSpinY (L : ℕ) :
    commutatorOp (totalSpinX L) (totalSpinY L) = Complex.I • totalSpinZ L := by
  rw [totalSpinX_def, totalSpinY_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinX α) (spinY β)) =
      ∑ α : Fin L, Complex.I • spinZ α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinX_spinY_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinX_spinY_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, ← Finset.smul_sum, ← totalSpinZ_def]

/-- Global $\mathfrak{su}(2)$ commutation relation
$[S^{(2)}_{\mathrm{tot}}, S^{(3)}_{\mathrm{tot}}] = i S^{(1)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinY_totalSpinZ (L : ℕ) :
    commutatorOp (totalSpinY L) (totalSpinZ L) = Complex.I • totalSpinX L := by
  rw [totalSpinY_def, totalSpinZ_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinY α) (spinZ β)) =
      ∑ α : Fin L, Complex.I • spinX α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinY_spinZ_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinY_spinZ_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, ← Finset.smul_sum, ← totalSpinX_def]

/-- Global $\mathfrak{su}(2)$ commutation relation
$[S^{(3)}_{\mathrm{tot}}, S^{(1)}_{\mathrm{tot}}] = i S^{(2)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinZ_totalSpinX (L : ℕ) :
    commutatorOp (totalSpinZ L) (totalSpinX L) = Complex.I • totalSpinY L := by
  rw [totalSpinZ_def, totalSpinX_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinZ α) (spinX β)) =
      ∑ α : Fin L, Complex.I • spinY α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinZ_spinX_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinZ_spinX_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, ← Finset.smul_sum, ← totalSpinY_def]

/-- Global ladder relation $[S^+_{\mathrm{tot}}, S^-_{\mathrm{tot}}] = 2 S^{(3)}_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinPlus_totalSpinMinus (L : ℕ) :
    commutatorOp (totalSpinPlus L) (totalSpinMinus L) = (2 : ℂ) • totalSpinZ L := by
  rw [totalSpinPlus_def, totalSpinMinus_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinPlus α) (spinMinus β)) =
      ∑ α : Fin L, (2 : ℂ) • spinZ α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinPlus_spinMinus_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinPlus_spinMinus_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, ← Finset.smul_sum, ← totalSpinZ_def]

/-- Global ladder relation $[S^{(3)}_{\mathrm{tot}}, S^+_{\mathrm{tot}}] = S^+_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinZ_totalSpinPlus (L : ℕ) :
    commutatorOp (totalSpinZ L) (totalSpinPlus L) = totalSpinPlus L := by
  rw [totalSpinZ_def, totalSpinPlus_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinZ α) (spinPlus β)) =
      ∑ α : Fin L, spinPlus α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinZ_spinPlus_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinZ_spinPlus_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, ← totalSpinPlus_def]

/-- Global ladder relation
$[S^{(3)}_{\mathrm{tot}}, S^-_{\mathrm{tot}}] = -S^-_{\mathrm{tot}}$. -/
lemma commutatorOp_totalSpinZ_totalSpinMinus (L : ℕ) :
    commutatorOp (totalSpinZ L) (totalSpinMinus L) = -totalSpinMinus L := by
  rw [totalSpinZ_def, totalSpinMinus_def, commutatorOp_sum_sum]
  have hdiag : (∑ α : Fin L, ∑ β : Fin L, commutatorOp (spinZ α) (spinMinus β)) =
      ∑ α : Fin L, -spinMinus α := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single α]
    · exact commutatorOp_spinZ_spinMinus_same α
    · intro β _ hβα
      rw [commutatorOp_def, spinZ_spinMinus_comm hβα.symm, sub_self]
    · intro h; exact absurd (Finset.mem_univ α) h
  rw [hdiag, Finset.sum_neg_distrib, ← totalSpinMinus_def]

/-- Casimir ladder identity
$\mathcal{C}_{\mathrm{tot}} = (S^{(3)}_{\mathrm{tot}})^2 + S^{(3)}_{\mathrm{tot}} +
S^-_{\mathrm{tot}} S^+_{\mathrm{tot}}$. -/
lemma casimirOp_eq_z_sq_add_z_add_minus_plus (L : ℕ) :
    casimirOp L = totalSpinZ L ∘ₗ totalSpinZ L + totalSpinZ L +
      totalSpinMinus L ∘ₗ totalSpinPlus L := by
  have hXY := commutatorOp_totalSpinX_totalSpinY L
  rw [commutatorOp_def] at hXY
  have hmp : totalSpinMinus L ∘ₗ totalSpinPlus L =
      totalSpinX L ∘ₗ totalSpinX L + totalSpinY L ∘ₗ totalSpinY L - totalSpinZ L := by
    rw [totalSpinMinus_eq, totalSpinPlus_eq]
    ext ψ x
    have hXYx : (totalSpinX L (totalSpinY L ψ)).ofLp x - (totalSpinY L (totalSpinX L ψ)).ofLp x =
        Complex.I * (totalSpinZ L ψ).ofLp x := by
      have := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hXY ψ)
      simpa using this
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, map_add, map_smul, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination Complex.I * hXYx +
      ((totalSpinZ L ψ).ofLp x - (totalSpinY L (totalSpinY L ψ)).ofLp x) * Complex.I_sq
  rw [casimirOp_def, hmp]
  abel

/-- Norm difference identity
$\|S^-_{\mathrm{tot}}\psi\|^2 - \|S^+_{\mathrm{tot}}\psi\|^2 =
2 \mathrm{Re}\langle\psi, S^{(3)}_{\mathrm{tot}}\psi\rangle$. -/
lemma norm_sq_totalSpinMinus_sub_totalSpinPlus (L : ℕ) (ψ : QubitSpace L) :
    ‖totalSpinMinus L ψ‖ ^ 2 - ‖totalSpinPlus L ψ‖ ^ 2 =
      2 * (⟪ψ, totalSpinZ L ψ⟫_ℂ).re := by
  have h1 : ((‖totalSpinMinus L ψ‖ ^ 2 : ℝ) : ℂ) =
      ⟪ψ, (totalSpinPlus L ∘ₗ totalSpinMinus L) ψ⟫_ℂ := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (totalSpinMinus L ψ)
    rw [inner_totalSpinMinus_left] at h
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, LinearMap.comp_apply]
      using h.symm
  have h2 : ((‖totalSpinPlus L ψ‖ ^ 2 : ℝ) : ℂ) =
      ⟪ψ, (totalSpinMinus L ∘ₗ totalSpinPlus L) ψ⟫_ℂ := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (totalSpinPlus L ψ)
    rw [inner_totalSpinPlus_left] at h
    simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, LinearMap.comp_apply]
      using h.symm
  have hdiff : ((‖totalSpinMinus L ψ‖ ^ 2 - ‖totalSpinPlus L ψ‖ ^ 2 : ℝ) : ℂ) =
      (2 : ℂ) * ⟪ψ, totalSpinZ L ψ⟫_ℂ := by
    rw [Complex.ofReal_sub, h1, h2, ← inner_sub_right]
    have hcomm := LinearMap.congr_fun (commutatorOp_totalSpinPlus_totalSpinMinus L) ψ
    rw [commutatorOp_apply, LinearMap.smul_apply] at hcomm
    change ⟪ψ, (totalSpinPlus L (totalSpinMinus L ψ) -
      totalSpinMinus L (totalSpinPlus L ψ))⟫_ℂ = _
    rw [hcomm, inner_smul_right]
  have hre := congr_arg Complex.re hdiff
  simpa only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] using hre

/-- Number of spin-down (`true`) sites in a bitstring $x : \mathrm{Fin}\,L \to \mathrm{Bool}$. -/
def downCount {L : ℕ} (x : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun α : Fin L ↦ x α = true).card

lemma downCount_def {L : ℕ} (x : Fin L → Bool) :
    downCount x = (Finset.univ.filter fun α : Fin L ↦ x α = true).card := by rfl

/-- Total $z$-spin eigenvalue of a computational basis ket $|x\rangle$ is
$L/2 - \#\{i : x_i = \mathrm{true}\}$. -/
lemma totalSpinZ_ket {L : ℕ} (x : Fin L → Bool) :
    totalSpinZ L (ket x) = (((L : ℝ) / 2 - (downCount x : ℝ)) : ℂ) • ket x := by
  rw [totalSpinZ_def, LinearMap.sum_apply]
  have hsum : ∑ α : Fin L, spinZ α (ket x) =
      (∑ α : Fin L, ((1 / 2 : ℂ) * (bitSpin (x α) : ℂ))) • ket x := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun α _ ↦ spinZ_ket α x
  rw [hsum]
  congr 1
  have hbit : ∀ α : Fin L, ((1 / 2 : ℂ) * (bitSpin (x α) : ℂ)) =
      (1 / 2 : ℂ) - if x α = true then 1 else 0 := by
    intro α
    cases x α
    · simp
    · simp; ring
  simp_rw [hbit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_boole, downCount_def]
  push_cast
  ring

lemma commutatorOp_casimirOp_totalSpinX (L : ℕ) :
    commutatorOp (casimirOp L) (totalSpinX L) = 0 := by
  have h1 := commutatorOp_totalSpinX_totalSpinY L
  have h3 := commutatorOp_totalSpinZ_totalSpinX L
  rw [commutatorOp_def] at h1 h3 ⊢
  ext ψ x
  have h1a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h1 (totalSpinY L ψ))
  have h1b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinY L φ).ofLp x)
    (LinearMap.congr_fun h1 ψ)
  have h3a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h3 (totalSpinZ L ψ))
  have h3b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinZ L φ).ofLp x)
    (LinearMap.congr_fun h3 ψ)
  simp only [casimirOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_sub, map_smul, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply,
    smul_eq_mul] at h1a h1b h3a h3b ⊢
  linear_combination -h1a - h1b + h3a + h3b

lemma commutatorOp_casimirOp_totalSpinY (L : ℕ) :
    commutatorOp (casimirOp L) (totalSpinY L) = 0 := by
  have h1 := commutatorOp_totalSpinX_totalSpinY L
  have h2 := commutatorOp_totalSpinY_totalSpinZ L
  rw [commutatorOp_def] at h1 h2 ⊢
  ext ψ x
  have h1a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h1 (totalSpinX L ψ))
  have h1b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinX L φ).ofLp x)
    (LinearMap.congr_fun h1 ψ)
  have h2a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h2 (totalSpinZ L ψ))
  have h2b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinZ L φ).ofLp x)
    (LinearMap.congr_fun h2 ψ)
  simp only [casimirOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_sub, map_smul, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply,
    smul_eq_mul] at h1a h1b h2a h2b ⊢
  linear_combination h1a + h1b - h2a - h2b

lemma commutatorOp_casimirOp_totalSpinZ (L : ℕ) :
    commutatorOp (casimirOp L) (totalSpinZ L) = 0 := by
  have h2 := commutatorOp_totalSpinY_totalSpinZ L
  have h3 := commutatorOp_totalSpinZ_totalSpinX L
  rw [commutatorOp_def] at h2 h3 ⊢
  ext ψ x
  have h2a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h2 (totalSpinY L ψ))
  have h2b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinY L φ).ofLp x)
    (LinearMap.congr_fun h2 ψ)
  have h3a := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x)
    (LinearMap.congr_fun h3 (totalSpinX L ψ))
  have h3b := congr_arg (fun φ : QubitSpace L ↦ (totalSpinX L φ).ofLp x)
    (LinearMap.congr_fun h3 ψ)
  simp only [casimirOp_def, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, map_add, map_sub, map_smul, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply,
    smul_eq_mul] at h2a h2b h3a h3b ⊢
  linear_combination h2a + h2b - h3a - h3b

lemma commutatorOp_casimirOp_totalSpinPlus (L : ℕ) :
    commutatorOp (casimirOp L) (totalSpinPlus L) = 0 := by
  have hx := commutatorOp_casimirOp_totalSpinX L
  have hy := commutatorOp_casimirOp_totalSpinY L
  rw [commutatorOp_def] at hx hy ⊢
  rw [totalSpinPlus_eq]
  ext ψ x
  have hxx := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hx ψ)
  have hyx := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hy ψ)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_add, map_smul, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul] at hxx hyx ⊢
  linear_combination hxx + Complex.I * hyx

lemma commutatorOp_casimirOp_totalSpinMinus (L : ℕ) :
    commutatorOp (casimirOp L) (totalSpinMinus L) = 0 := by
  have hx := commutatorOp_casimirOp_totalSpinX L
  have hy := commutatorOp_casimirOp_totalSpinY L
  rw [commutatorOp_def] at hx hy ⊢
  rw [totalSpinMinus_eq]
  ext ψ x
  have hxx := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hx ψ)
  have hyx := congr_arg (fun φ : QubitSpace L ↦ φ.ofLp x) (LinearMap.congr_fun hy ψ)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_zero,
    Pi.zero_apply, smul_eq_mul] at hxx hyx ⊢
  linear_combination hxx - Complex.I * hyx

end TotalSpin

end Papers.arxiv_2307_12773
