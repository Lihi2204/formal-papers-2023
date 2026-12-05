module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharat Kumar, Deepmala, A. K. Das, "New
   Relaxation Modulus Based Iterative Method for Large and Sparse Implicit Complementarity
   Problem", arXiv:2306.03563, https://arxiv.org/abs/2306.03563. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03563.Method

/-!
# Structured Splitting Specializations (`NRM`, `NRMM`, `NRMAOR`, `NRMSOR`, `NRMGS`, `NRMJ`)

This module formalizes the structured matrix-splitting specializations of Method 3.1 in Section 3
of `arXiv:2306.03563`:

1. **Accelerated overrelaxation (`AOR`) splitting**: `aorM`, `aorN`, splitting identity
   `aorM_sub_aorN`, and specializations to `SOR`, Gauss–Seidel, and Jacobi (`aorM_self_eq_sorM`,
   `aorN_self_eq_sorN`, `aorM_one_one`, `aorN_one_one`, `aorM_one_zero`, `aorN_one_zero`).
2. **Stationary and relaxation specializations**: `NRM` (`nrmSpecialStep`, `nrmSpecialIterSeq`,
   `mulVec_nrmSpecialStep`), `NRMM` (`nrmmStep`, `nrmmIterSeq`, `nrmmStep_one`,
   `mulVec_nrmmStep`), `NRMAOR` (`nrmaorStep`, `nrmaorIterSeq`, `mulVec_nrmaorStep`), `NRMSOR`
   (`nrmsorStep`, `nrmsorIterSeq`, `nrmsorStep_one`), `NRMGS` (`nrmgsStep`, `nrmgsIterSeq`),
   and `NRMJ` (`nrmjStep`, `nrmjIterSeq`).

## Main declarations

- `aorM`, `aorN`, `aorM_sub_aorN`, `aorM_self_eq_sorM`, `aorN_self_eq_sorN`.
- `nrmSpecialStep`, `nrmSpecialIterSeq`, `mulVec_nrmSpecialStep`.
- `nrmmStep`, `nrmmIterSeq`, `nrmmStep_one`, `mulVec_nrmmStep`.
- `nrmaorStep`, `nrmaorIterSeq`, `mulVec_nrmaorStep`.
- `nrmsorStep`, `nrmsorIterSeq`, `nrmsorStep_one`, `nrmgsStep`, `nrmgsIterSeq`, `nrmjStep`,
  `nrmjIterSeq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`), Section 3
(`main.tex:270–295`):
- Specialization (1) `NRM` (`main.tex:272–276`): `nrmSpecialStep`, `nrmSpecialIterSeq`,
  `mulVec_nrmSpecialStep`.
- Specialization (2) `NRMM` (`main.tex:277–281`): `nrmmStep`, `nrmmIterSeq`, `nrmmStep_one`,
  `mulVec_nrmmStep`.
- Specialization (3) `NRMAOR` (`main.tex:282–289`): `aorM`, `aorN`, `aorM_sub_aorN`,
  `nrmaorStep`, `nrmaorIterSeq`, `mulVec_nrmaorStep`.
- Subcases `NRMSOR`, `NRMGS`, `NRMJ` (`main.tex:290–295`): `nrmsorStep`, `nrmsorIterSeq`,
  `nrmgsStep`, `nrmgsIterSeq`, `nrmjStep`, `nrmjIterSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Matrix

/-! ### Accelerated overrelaxation (`AOR`) matrix splitting -/

section AOR

variable {ι : Type*} [LinearOrder ι]

/-- Preconditioner `M_{α,β} = α⁻¹ • (D - β • L)` of the accelerated overrelaxation (`AOR`)
splitting of `A = D - L - U`. -/
noncomputable def aorM (A : Matrix ι ι ℝ) (α β : ℝ) : Matrix ι ι ℝ :=
  α⁻¹ • (A.diagPart - β • A.strictLowerNegPart)

/-- Definitional expansion of `aorM`. -/
theorem aorM_def (A : Matrix ι ι ℝ) (α β : ℝ) :
    aorM A α β = α⁻¹ • (A.diagPart - β • A.strictLowerNegPart) := rfl

/-- Remainder matrix `N_{α,β} = α⁻¹ • ((1 - α) • D + (α - β) • L + α • U)` of the `AOR`
splitting of `A = D - L - U`. -/
noncomputable def aorN (A : Matrix ι ι ℝ) (α β : ℝ) : Matrix ι ι ℝ :=
  α⁻¹ • ((1 - α) • A.diagPart + (α - β) • A.strictLowerNegPart + α • A.strictUpperNegPart)

/-- Definitional expansion of `aorN`. -/
theorem aorN_def (A : Matrix ι ι ℝ) (α β : ℝ) :
    aorN A α β =
      α⁻¹ • ((1 - α) • A.diagPart + (α - β) • A.strictLowerNegPart + α • A.strictUpperNegPart) :=
  rfl

/-- For any `α ≠ 0`, `(aorM A α β, aorN A α β)` satisfies `aorM A α β - aorN A α β = A`. -/
theorem aorM_sub_aorN (A : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    aorM A α β - aorN A α β = A := by
  conv_rhs => rw [eq_diagPart_sub_strictLowerNegPart_sub_strictUpperNegPart A]
  ext i j
  simp only [aorM_def, aorN_def, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  field_simp [hα]
  ring

/-- For `α ≠ 0` and `β = α`, `aorM A α α` coincides with the `SOR` preconditioner `A.sorM α`. -/
theorem aorM_self_eq_sorM (A : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0) :
    aorM A α α = A.sorM α := by
  ext i j
  simp only [aorM_def, sorM_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hα]

/-- For `α ≠ 0` and `β = α`, `aorN A α α` coincides with the `SOR` remainder `A.sorN α`. -/
theorem aorN_self_eq_sorN (A : Matrix ι ι ℝ) {α : ℝ} (hα : α ≠ 0) :
    aorN A α α = A.sorN α := by
  ext i j
  simp only [aorN_def, sorN_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sub_self,
    zero_mul, add_zero]
  field_simp [hα]

@[simp]
theorem aorM_one_one (A : Matrix ι ι ℝ) :
    aorM A 1 1 = A.diagPart - A.strictLowerNegPart := by
  simp [aorM_def]

@[simp]
theorem aorN_one_one (A : Matrix ι ι ℝ) :
    aorN A 1 1 = A.strictUpperNegPart := by
  simp [aorN_def]

@[simp]
theorem aorM_one_zero (A : Matrix ι ι ℝ) :
    aorM A 1 0 = A.diagPart := by
  simp [aorM_def]

@[simp]
theorem aorN_one_zero (A : Matrix ι ι ℝ) :
    aorN A 1 0 = A.strictLowerNegPart + A.strictUpperNegPart := by
  simp [aorN_def]

end AOR

/-! ### Named specializations (`NRM`, `NRMM`, `NRMAOR`, `NRMSOR`, `NRMGS`, `NRMJ`) -/

section Specializations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One modulus step of the **NRM** method (`M = A`, `N = 0`, `Ω₁ = 1`, `Ω₂ = 1`). -/
noncomputable def nrmSpecialStep (A : Matrix ι ι ℝ) (φ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmStep A A 0 φ 1 1 γ q ζ x

/-- Definitional expansion of `nrmSpecialStep`. -/
theorem nrmSpecialStep_def (A : Matrix ι ι ℝ) (φ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmSpecialStep A φ γ q ζ x = nrmStep A A 0 φ 1 1 γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRM** method. -/
noncomputable def nrmSpecialIterSeq (A : Matrix ι ι ℝ) (φ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmIterSeq A A 0 φ 1 1 γ q ζ x₀ k

/-- Definitional expansion of `nrmSpecialIterSeq`. -/
theorem nrmSpecialIterSeq_def (A : Matrix ι ι ℝ) (φ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmSpecialIterSeq A φ γ q ζ x₀ k = nrmIterSeq A A 0 φ 1 1 γ q ζ x₀ k := rfl

/-- Linear-system form of the **NRM** step:
`(1 + A + diagonal φ) *ᵥ x^{(k+1)} =
  diagonal φ *ᵥ x^{(k)} + (1 - A) *ᵥ |x^{(k)}| - γ • (A *ᵥ ζ (z^{(k)})) - γ • q`. -/
theorem mulVec_nrmSpecialStep {A : Matrix ι ι ℝ} {φ : ι → ℝ}
    (hu : IsUnit ((1 : Matrix ι ι ℝ) + A + diagonal φ)) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    ((1 : Matrix ι ι ℝ) + A + diagonal φ) *ᵥ nrmSpecialStep A φ γ q ζ x =
      diagonal φ *ᵥ x + ((1 : Matrix ι ι ℝ) - A) *ᵥ vecAbs x -
        γ • (A *ᵥ ζ (zStep A 1 γ q x)) - γ • q := by
  have hd1 : diagonal (1 : ι → ℝ) = (1 : Matrix ι ι ℝ) := diagonal_one
  have hu' : IsUnit (diagonal (1 : ι → ℝ) + A * diagonal (1 : ι → ℝ) +
      diagonal φ * diagonal (1 : ι → ℝ)) := by
    simpa [hd1] using hu
  have h := mulVec_nrmStep (A := A) (M := A) (N := 0) hu' γ q ζ x
  simpa [nrmSpecialStep_def, hd1] using h

/-- One modulus step of the **NRMM** method (`M = A`, `N = 0`, `Ω₁ = 1`, `Ω₂ = α • 1`). -/
noncomputable def nrmmStep (A : Matrix ι ι ℝ) (φ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmStep A A 0 φ 1 (fun _ ↦ α) γ q ζ x

/-- Definitional expansion of `nrmmStep`. -/
theorem nrmmStep_def (A : Matrix ι ι ℝ) (φ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmmStep A φ α γ q ζ x = nrmStep A A 0 φ 1 (fun _ ↦ α) γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRMM** method. -/
noncomputable def nrmmIterSeq (A : Matrix ι ι ℝ) (φ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmIterSeq A A 0 φ 1 (fun _ ↦ α) γ q ζ x₀ k

/-- Definitional expansion of `nrmmIterSeq`. -/
theorem nrmmIterSeq_def (A : Matrix ι ι ℝ) (φ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmmIterSeq A φ α γ q ζ x₀ k = nrmIterSeq A A 0 φ 1 (fun _ ↦ α) γ q ζ x₀ k := rfl

@[simp]
theorem nrmmStep_one (A : Matrix ι ι ℝ) (φ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmmStep A φ 1 γ q ζ x = nrmSpecialStep A φ γ q ζ x := rfl

/-- Linear-system form of the **NRMM** step:
`(α • 1 + A + diagonal φ) *ᵥ x^{(k+1)} =
  diagonal φ *ᵥ x^{(k)} + (α • 1 - A) *ᵥ |x^{(k)}| - γ • (A *ᵥ ζ (z^{(k)})) - γ • q`. -/
theorem mulVec_nrmmStep {A : Matrix ι ι ℝ} {φ : ι → ℝ} {α : ℝ}
    (hu : IsUnit (α • (1 : Matrix ι ι ℝ) + A + diagonal φ)) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    (α • (1 : Matrix ι ι ℝ) + A + diagonal φ) *ᵥ nrmmStep A φ α γ q ζ x =
      diagonal φ *ᵥ x + (α • (1 : Matrix ι ι ℝ) - A) *ᵥ vecAbs x -
        γ • (A *ᵥ ζ (zStep A (fun _ ↦ α) γ q x)) - γ • q := by
  have hd1 : diagonal (1 : ι → ℝ) = (1 : Matrix ι ι ℝ) := diagonal_one
  have hdα : diagonal (fun _ : ι ↦ α) = α • (1 : Matrix ι ι ℝ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hu' : IsUnit (diagonal (fun _ : ι ↦ α) + A * diagonal (1 : ι → ℝ) +
      diagonal φ * diagonal (1 : ι → ℝ)) := by
    simpa [hd1, hdα] using hu
  have h := mulVec_nrmStep (A := A) (M := A) (N := 0) hu' γ q ζ x
  simpa [nrmmStep_def, hd1, hdα] using h

section LinearOrderSpecializations

variable [LinearOrder ι]

/-- One modulus step of the **NRMAOR** method (`M = aorM A α β`, `N = aorN A α β`). -/
noncomputable def nrmaorStep (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α β γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmStep A (aorM A α β) (aorN A α β) φ ω₁ ω₂ γ q ζ x

/-- Definitional expansion of `nrmaorStep`. -/
theorem nrmaorStep_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α β γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmaorStep A φ ω₁ ω₂ α β γ q ζ x =
      nrmStep A (aorM A α β) (aorN A α β) φ ω₁ ω₂ γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRMAOR** method. -/
noncomputable def nrmaorIterSeq (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α β γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmIterSeq A (aorM A α β) (aorN A α β) φ ω₁ ω₂ γ q ζ x₀ k

/-- Definitional expansion of `nrmaorIterSeq`. -/
theorem nrmaorIterSeq_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α β γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmaorIterSeq A φ ω₁ ω₂ α β γ q ζ x₀ k =
      nrmIterSeq A (aorM A α β) (aorN A α β) φ ω₁ ω₂ γ q ζ x₀ k := rfl

/-- Scaled linear-system form of the **NRMAOR** step when `α ≠ 0` and
`diagonal ω₂ + aorM A α β * diagonal ω₁ + diagonal φ * diagonal ω₁` is invertible. -/
theorem mulVec_nrmaorStep {A : Matrix ι ι ℝ} {φ ω₁ ω₂ : ι → ℝ} {α β : ℝ} (hα : α ≠ 0)
    (hu : IsUnit (diagonal ω₂ + aorM A α β * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (γ : ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    (α • diagonal ω₂ + (A.diagPart * diagonal ω₁ - β • (A.strictLowerNegPart * diagonal ω₁)) +
        α • (diagonal φ * diagonal ω₁)) *ᵥ nrmaorStep A φ ω₁ ω₂ α β γ q ζ x =
      ((1 - α) • (A.diagPart * diagonal ω₁) +
          (α - β) • (A.strictLowerNegPart * diagonal ω₁) +
          α • (A.strictUpperNegPart * diagonal ω₁) +
          α • (diagonal φ * diagonal ω₁)) *ᵥ x +
        α • ((diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x) -
        (α * γ) • (A *ᵥ ζ (zStep A ω₂ γ q x)) - (γ * α) • q := by
  have h := congrArg (α • ·) (mulVec_nrmStep (A := A) (M := aorM A α β) (N := aorN A α β)
    hu γ q ζ x)
  have hM : α • (aorM A α β * diagonal ω₁) =
      A.diagPart * diagonal ω₁ - β • (A.strictLowerNegPart * diagonal ω₁) := by
    rw [aorM_def, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hα, one_smul, sub_mul,
      smul_mul_assoc]
    ext i j; by_cases hij : i = j <;> simp [diagPart_def, hij]
  have hN : α • (aorN A α β * diagonal ω₁) =
      (1 - α) • (A.diagPart * diagonal ω₁) +
        (α - β) • (A.strictLowerNegPart * diagonal ω₁) +
        α • (A.strictUpperNegPart * diagonal ω₁) := by
    rw [aorN_def, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hα, one_smul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    ext i j; by_cases hij : i = j <;> simp [diagPart_def, hij]
  rw [← nrmaorStep_def] at h
  have hlhs : α • ((diagonal ω₂ + aorM A α β * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ
      nrmaorStep A φ ω₁ ω₂ α β γ q ζ x) =
      (α • diagonal ω₂ + (A.diagPart * diagonal ω₁ - β • (A.strictLowerNegPart * diagonal ω₁)) +
        α • (diagonal φ * diagonal ω₁)) *ᵥ nrmaorStep A φ ω₁ ω₂ α β γ q ζ x := by
    rw [← smul_mulVec, smul_add, smul_add, hM]
  rw [hlhs] at h
  rw [h]
  ext i
  have hNi := congrFun (congrArg (· *ᵥ x) hN) i
  simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hNi ⊢
  linarith

/-- One modulus step of the **NRMSOR** method (`β = α`). -/
noncomputable def nrmsorStep (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmaorStep A φ ω₁ ω₂ α α γ q ζ x

/-- Definitional expansion of `nrmsorStep`. -/
theorem nrmsorStep_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmsorStep A φ ω₁ ω₂ α γ q ζ x = nrmaorStep A φ ω₁ ω₂ α α γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRMSOR** method. -/
noncomputable def nrmsorIterSeq (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmaorIterSeq A φ ω₁ ω₂ α α γ q ζ x₀ k

/-- Definitional expansion of `nrmsorIterSeq`. -/
theorem nrmsorIterSeq_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (α γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmsorIterSeq A φ ω₁ ω₂ α γ q ζ x₀ k = nrmaorIterSeq A φ ω₁ ω₂ α α γ q ζ x₀ k := rfl

/-- One modulus step of the **NRMGS** (Gauss–Seidel) method (`(α, β) = (1, 1)`). -/
noncomputable def nrmgsStep (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmaorStep A φ ω₁ ω₂ 1 1 γ q ζ x

/-- Definitional expansion of `nrmgsStep`. -/
theorem nrmgsStep_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmgsStep A φ ω₁ ω₂ γ q ζ x = nrmaorStep A φ ω₁ ω₂ 1 1 γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRMGS** method. -/
noncomputable def nrmgsIterSeq (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmaorIterSeq A φ ω₁ ω₂ 1 1 γ q ζ x₀ k

/-- Definitional expansion of `nrmgsIterSeq`. -/
theorem nrmgsIterSeq_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmgsIterSeq A φ ω₁ ω₂ γ q ζ x₀ k = nrmaorIterSeq A φ ω₁ ω₂ 1 1 γ q ζ x₀ k := rfl

@[simp]
theorem nrmsorStep_one (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmsorStep A φ ω₁ ω₂ 1 γ q ζ x = nrmgsStep A φ ω₁ ω₂ γ q ζ x := rfl

/-- One modulus step of the **NRMJ** (Jacobi) method (`(α, β) = (1, 0)`). -/
noncomputable def nrmjStep (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  nrmaorStep A φ ω₁ ω₂ 1 0 γ q ζ x

/-- Definitional expansion of `nrmjStep`. -/
theorem nrmjStep_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmjStep A φ ω₁ ω₂ γ q ζ x = nrmaorStep A φ ω₁ ω₂ 1 0 γ q ζ x := rfl

/-- Complementarity iterate sequence `z^{(k)}` of the **NRMJ** method. -/
noncomputable def nrmjIterSeq (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  nrmaorIterSeq A φ ω₁ ω₂ 1 0 γ q ζ x₀ k

/-- Definitional expansion of `nrmjIterSeq`. -/
theorem nrmjIterSeq_def (A : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmjIterSeq A φ ω₁ ω₂ γ q ζ x₀ k = nrmaorIterSeq A φ ω₁ ω₂ 1 0 γ q ζ x₀ k := rfl

end LinearOrderSpecializations

end Specializations

end Papers.arxiv_2306_03563
