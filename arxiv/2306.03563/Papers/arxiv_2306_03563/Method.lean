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

public import Papers.arxiv_2306_03563.Preliminaries

/-!
# Relaxation Modulus Fixed-Point Reformulation and Iterative Method

This module formalizes Theorem 3.1 and Method 3.1 of Section 3 of `arXiv:2306.03563`:

1. **Two-parameter relaxation modulus fixed-point equivalence**: `icpToModulus`, forward and
   converse equivalence theorems `relaxationModulusEq_of_isICPSolution`,
   `isICPSolution_of_relaxationModulusEq`, and `isICPSolution_iff_exists_relaxationModulusEq`.
2. **Relaxation modulus iterative scheme and residual**: candidate recovery map `zStep`, Euclidean
   complementarity residual `icpResidual` with zero-residual characterization
   `icpResidual_eq_zero_iff`, modulus update `nrmStep`, iteration sequences `nrmModulusSeq` and
   `nrmIterSeq`, and fixed-point bijection lemmas `nrmStep_icpToModulus_eq` and
   `isICPSolution_zStep_of_nrmStep_eq`.

## Main declarations

- `icpToModulus`, `relaxationModulusEq_of_isICPSolution`,
  `isICPSolution_of_relaxationModulusEq`, `isICPSolution_iff_exists_relaxationModulusEq`.
- `zStep`, `abs_zStep_sub_le`, `icpResidual`, `icpResidual_eq_zero_iff`, `nrmStep`,
  `nrmModulusSeq`, `nrmIterSeq`, `nrmStep_icpToModulus_eq`,
  `isICPSolution_zStep_of_nrmStep_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2306.03563`), Section 3
(`\label{sec2}`):
- Theorem 3.1, `\label{thm0}`, `\label{eq2}` (`main.tex:224–245`):
  `relaxationModulusEq_of_isICPSolution`, `isICPSolution_of_relaxationModulusEq`,
  `isICPSolution_iff_exists_relaxationModulusEq`.
- Method 3.1, `\label{mthd1}`, `\label{eq4}` (`main.tex:247–269`):
  `zStep`, `icpResidual`, `icpResidual_eq_zero_iff`, `nrmStep`, `nrmModulusSeq`, `nrmIterSeq`,
  `nrmStep_icpToModulus_eq`, `isICPSolution_zStep_of_nrmStep_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2306_03563

open Matrix

/-! ### Two-parameter relaxation modulus fixed-point reformulation -/

section FixedPointEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_diagonal_eq {d : ι → ℝ} (hd : ∀ i, d i ≠ 0) :
    (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hd i]
  · simp [hij]

/-- Canonical modulus encoding
`x = (γ / 2) • ((diagonal ω₁)⁻¹ *ᵥ (z - ζ z) - (diagonal ω₂)⁻¹ *ᵥ (A *ᵥ z + q))`
associated with an implicit complementarity vector `z`. -/
noncomputable def icpToModulus (A : Matrix ι ι ℝ) (ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) : ι → ℝ :=
  (γ / 2) • ((diagonal ω₁)⁻¹ *ᵥ (z - ζ z) - (diagonal ω₂)⁻¹ *ᵥ (A *ᵥ z + q))

/-- Definitional expansion of `icpToModulus`. -/
theorem icpToModulus_def (A : Matrix ι ι ℝ) (ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    icpToModulus A ω₁ ω₂ γ q ζ z =
      (γ / 2) • ((diagonal ω₁)⁻¹ *ᵥ (z - ζ z) - (diagonal ω₂)⁻¹ *ᵥ (A *ᵥ z + q)) := rfl

/-- Coordinatewise formula for `icpToModulus` when `ω₁` and `ω₂` have nonzero entries. -/
theorem icpToModulus_apply_of_ne_zero {A : Matrix ι ι ℝ} {ω₁ ω₂ : ι → ℝ}
    (hω₁ : ∀ i, ω₁ i ≠ 0) (hω₂ : ∀ i, ω₂ i ≠ 0) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) (i : ι) :
    icpToModulus A ω₁ ω₂ γ q ζ z i =
      (γ / 2) * ((ω₁ i)⁻¹ * (z - ζ z) i - (ω₂ i)⁻¹ * (A *ᵥ z + q) i) := by
  rw [icpToModulus_def, inv_diagonal_eq hω₁, inv_diagonal_eq hω₂]
  simp [mulVec_diagonal]

/-- **Relaxation modulus fixed-point equivalence (forward direction)**:
if `A = M - N`, `ω₁, ω₂ > 0`, `γ > 0`, `φ : ι → ℝ`, and `z` solves `ICP(q, A, ζ)`, then
`x := icpToModulus A ω₁ ω₂ γ q ζ z` satisfies
`z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x))`,
`A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x))`, and
`(diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
  (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
    (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q`. -/
theorem relaxationModulusEq_of_isICPSolution {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    (φ : ι → ℝ) {ω₁ ω₂ : ι → ℝ} (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ}
    (hγ : 0 < γ) {q : ι → ℝ} {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ}
    (hz : IsICPSolution A q ζ z) :
    let x := icpToModulus A ω₁ ω₂ γ q ζ z
    z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)) ∧
      A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) ∧
      (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
        (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
          (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q := by
  intro x
  have hx_eq : ∀ i, x i =
      (γ / 2) * ((ω₁ i)⁻¹ * (z - ζ z) i) - (γ / 2) * ((ω₂ i)⁻¹ * (A *ᵥ z + q) i) := fun i ↦ by
    dsimp only [x]
    rw [icpToModulus_apply_of_ne_zero (A := A) (fun j ↦ (hω₁ j).ne') (fun j ↦ (hω₂ j).ne')]; ring
  have habs_eq : ∀ i, vecAbs x i =
      (γ / 2) * ((ω₁ i)⁻¹ * (z - ζ z) i) + (γ / 2) * ((ω₂ i)⁻¹ * (A *ᵥ z + q) i) := fun i ↦ by
    rw [vecAbs_apply, hx_eq i]
    refine abs_sub_eq_add_of_nonneg_of_mul_eq_zero
      (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (hω₁ i).le) (hz.sub_nonneg i)))
      (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (hω₂ i).le) (hz.add_nonneg i))) ?_
    have hmul := hz.mul_eq_zero i
    calc
      ((γ / 2) * ((ω₁ i)⁻¹ * (z - ζ z) i)) * ((γ / 2) * ((ω₂ i)⁻¹ * (A *ᵥ z + q) i))
          = ((γ / 2) ^ 2 * (ω₁ i)⁻¹ * (ω₂ i)⁻¹) * ((z - ζ z) i * (A *ᵥ z + q) i) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  have hz_rec : z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)) := by
    ext i
    have hω₁i : ω₁ i ≠ 0 := (hω₁ i).ne'
    have hsub : (z - ζ z) i = z i - ζ z i := rfl
    simp only [Pi.add_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, habs_eq i, hx_eq i, hsub]
    field_simp [hγ.ne', hω₁i]
    ring
  have hw_rec : A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) := by
    ext i
    have hω₂i : ω₂ i ≠ 0 := (hω₂ i).ne'
    simp only [Pi.smul_apply, mulVec_diagonal, Pi.sub_apply, smul_eq_mul, habs_eq i, hx_eq i]
    field_simp [hγ.ne', hω₂i]
    ring
  refine ⟨hz_rec, hw_rec, ?_⟩
  have hAz : A *ᵥ z = A *ᵥ ζ z + γ⁻¹ • ((A * diagonal ω₁) *ᵥ (vecAbs x + x)) := by
    conv_lhs => rw [hz_rec]
    rw [mulVec_add, mulVec_smul, Matrix.mulVec_mulVec]
  have hMN : (M * diagonal ω₁) *ᵥ x - (N * diagonal ω₁) *ᵥ x = (A * diagonal ω₁) *ᵥ x := by
    rw [hsplit, sub_mul, sub_mulVec]
  ext i
  have hwi := congrFun hw_rec i
  have hAzi := congrFun hAz i
  have hMNi := congrFun hMN i
  simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul] at hwi hAzi hMNi ⊢
  rw [hAzi] at hwi
  have hscaled : γ * (A *ᵥ ζ z) i + ((A * diagonal ω₁) *ᵥ vecAbs x) i +
      ((A * diagonal ω₁) *ᵥ x) i + γ * q i =
      (diagonal ω₂ *ᵥ vecAbs x) i - (diagonal ω₂ *ᵥ x) i := by
    have h1 := congrArg (γ * ·) hwi
    field_simp [hγ.ne'] at h1
    linarith
  linarith [hMNi, hscaled]

/-- **Relaxation modulus fixed-point equivalence (converse direction)**:
if `A = M - N`, `ω₁, ω₂ > 0`, `γ > 0`, `z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x))`, and
`(diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
  (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
    (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q`,
then `A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x))`, `z` solves `ICP(q, A, ζ)`, and
`x = icpToModulus A ω₁ ω₂ γ q ζ z`. -/
theorem isICPSolution_of_relaxationModulusEq {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    {φ ω₁ ω₂ : ι → ℝ} (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ)
    {q : ι → ℝ} {ζ : (ι → ℝ) → (ι → ℝ)} {z x : ι → ℝ}
    (hz_eq : z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)))
    (hfp : (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
        (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q) :
    A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) ∧
      IsICPSolution A q ζ z ∧
      x = icpToModulus A ω₁ ω₂ γ q ζ z := by
  have hu : z - ζ z = γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)) := by
    ext i
    have hi := congrFun hz_eq i
    simp only [Pi.add_apply] at hi
    simp only [Pi.sub_apply]
    linarith
  have hAz : A *ᵥ z = A *ᵥ ζ z + γ⁻¹ • ((A * diagonal ω₁) *ᵥ (vecAbs x + x)) := by
    conv_lhs => rw [hz_eq]
    rw [mulVec_add, mulVec_smul, Matrix.mulVec_mulVec]
  have hMN : (M * diagonal ω₁) *ᵥ x - (N * diagonal ω₁) *ᵥ x = (A * diagonal ω₁) *ᵥ x := by
    rw [hsplit, sub_mul, sub_mulVec]
  have hw : A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) := by
    ext i
    have hfpi := congrFun hfp i
    have hAzi := congrFun hAz i
    have hMNi := congrFun hMN i
    change (A *ᵥ z + q) i = _
    simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hfpi hAzi hMNi ⊢
    have h1 : γ * (A *ᵥ z) i =
        γ * (A *ᵥ ζ z) i + (((A * diagonal ω₁) *ᵥ vecAbs x) i + ((A * diagonal ω₁) *ᵥ x) i) := by
      have hmul := congrArg (γ * ·) hAzi
      field_simp [hγ.ne'] at hmul
      linarith
    have hsum : γ * ((A *ᵥ z) i + q i) =
        (diagonal ω₂ *ᵥ vecAbs x) i - (diagonal ω₂ *ᵥ x) i := by
      linarith [hfpi, hMNi, h1]
    exact (eq_inv_mul_iff_mul_eq₀ hγ.ne').mpr hsum
  have hicp : IsICPSolution A q ζ z := by
    rw [isICPSolution_iff_mul_eq_zero]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [hw]
      simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hγ.le)
        (mul_nonneg (hω₂ i).le (vecAbs_sub_self_nonneg x i))
    · rw [hu]
      simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hγ.le)
        (mul_nonneg (hω₁ i).le (vecAbs_add_self_nonneg x i))
    · rw [hu, hw]
      simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
      calc
        (γ⁻¹ * (ω₁ i * (vecAbs x + x) i)) * (γ⁻¹ * (ω₂ i * (vecAbs x - x) i))
            = (γ⁻¹ * γ⁻¹ * ω₁ i * ω₂ i) * ((vecAbs x + x) i * (vecAbs x - x) i) := by ring
        _ = 0 := by rw [vecAbs_add_self_mul_vecAbs_sub_self, mul_zero]
  refine ⟨hw, hicp, ?_⟩
  ext i
  rw [icpToModulus_apply_of_ne_zero (fun j ↦ (hω₁ j).ne') (fun j ↦ (hω₂ j).ne')]
  have hui := congrFun hu i
  have hwi := congrFun hw i
  have hω₁i : ω₁ i ≠ 0 := (hω₁ i).ne'
  have hω₂i : ω₂ i ≠ 0 := (hω₂ i).ne'
  simp only [Pi.smul_apply, mulVec_diagonal, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hui hwi
  change x i = (γ / 2) * ((ω₁ i)⁻¹ * (z i - ζ z i) - (ω₂ i)⁻¹ * ((A *ᵥ z) i + q i))
  rw [hui, hwi]
  field_simp [hγ.ne', hω₁i, hω₂i]
  ring

/-- **Two-parameter relaxation modulus characterization of `ICP(q, A, ζ)`**:
for any splitting `A = M - N`, positive diagonal vectors `ω₁, ω₂ > 0`, relaxation diagonal `φ`,
and `γ > 0`, `z` solves `ICP(q, A, ζ)` if and only if there exists `x : ι → ℝ` satisfying
`z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x))` and the relaxation modulus equation
`(diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
  (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
    (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q`. -/
theorem isICPSolution_iff_exists_relaxationModulusEq {A M N : Matrix ι ι ℝ} (hsplit : A = M - N)
    (φ : ι → ℝ) {ω₁ ω₂ : ι → ℝ} (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ}
    (hγ : 0 < γ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    IsICPSolution A q ζ z ↔
      ∃ x : ι → ℝ,
        z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)) ∧
          (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
            (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
              (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q := by
  constructor
  · intro hz
    obtain ⟨hz_rec, _, hfp⟩ := relaxationModulusEq_of_isICPSolution hsplit φ hω₁ hω₂ hγ hz
    exact ⟨icpToModulus A ω₁ ω₂ γ q ζ z, hz_rec, hfp⟩
  · rintro ⟨x, hz_rec, hfp⟩
    exact (isICPSolution_of_relaxationModulusEq hsplit hω₁ hω₂ hγ hz_rec hfp).2.1

end FixedPointEquivalence

/-! ### Relaxation modulus iterative method and residual -/

section IterationMethod

variable {ι : Type*} [Fintype ι]

/-- Euclidean minimum-function residual `Res(z) = ‖min(z - ζ(z), A z + q)‖₂` of `ICP(q, A, ζ)`. -/
noncomputable def icpResidual (A : Matrix ι ι ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ))
    (z : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (fun i ↦ min ((z - ζ z) i) ((A *ᵥ z + q) i))‖

/-- Definitional expansion of `icpResidual`. -/
theorem icpResidual_def (A : Matrix ι ι ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    icpResidual A q ζ z =
      ‖WithLp.toLp 2 (fun i ↦ min ((z - ζ z) i) ((A *ᵥ z + q) i))‖ := rfl

/-- Nonnegativity of `icpResidual`. -/
theorem icpResidual_nonneg (A : Matrix ι ι ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    0 ≤ icpResidual A q ζ z :=
  norm_nonneg _

/-- Squared Euclidean residual formula
`icpResidual A q ζ z ^ 2 = ∑ i, min ((z - ζ z) i) ((A *ᵥ z + q) i) ^ 2`. -/
theorem icpResidual_sq_eq_sum (A : Matrix ι ι ℝ) (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ))
    (z : ι → ℝ) :
    icpResidual A q ζ z ^ 2 = ∑ i : ι, min ((z - ζ z) i) ((A *ᵥ z + q) i) ^ 2 := by
  rw [icpResidual_def, EuclideanSpace.real_norm_sq_eq]

/-- Exact stopping-criterion characterization: `icpResidual A q ζ z = 0` if and only if `z` solves
`ICP(q, A, ζ)`. -/
theorem icpResidual_eq_zero_iff {A : Matrix ι ι ℝ} {q : ι → ℝ} {ζ : (ι → ℝ) → (ι → ℝ)}
    {z : ι → ℝ} :
    icpResidual A q ζ z = 0 ↔ IsICPSolution A q ζ z := by
  rw [icpResidual_def, norm_eq_zero, isICPSolution_iff_mul_eq_zero]
  constructor
  · intro h0
    have hmin : ∀ i, min ((z - ζ z) i) ((A *ᵥ z + q) i) = 0 := fun i ↦
      congrFun (congrArg WithLp.ofLp h0) i
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hi := min_le_right ((z - ζ z) i) ((A *ᵥ z + q) i)
      rwa [hmin i] at hi
    · have hi := min_le_left ((z - ζ z) i) ((A *ᵥ z + q) i)
      rwa [hmin i] at hi
    · rcases min_cases ((z - ζ z) i) ((A *ᵥ z + q) i) with ⟨h1, _⟩ | ⟨h2, _⟩
      · rw [hmin i] at h1; rw [← h1, zero_mul]
      · rw [hmin i] at h2; rw [← h2, mul_zero]
  · rintro ⟨hw, hu, hmul⟩
    ext i
    change min ((z - ζ z) i) ((A *ᵥ z + q) i) = 0
    rcases mul_eq_zero.mp (hmul i) with h0 | h0
    · rw [h0, min_eq_left (hw i)]
    · rw [h0, min_eq_right (hu i)]

section Decidable

variable [DecidableEq ι]

/-- Candidate iterate map `z(x) = A⁻¹ *ᵥ (γ⁻¹ • (diagonal ω₂ *ᵥ (|x| - x)) - q)` solving
`A z = γ⁻¹ • Ω₂ (|x| - x) - q` when `A` is invertible. -/
noncomputable def zStep (A : Matrix ι ι ℝ) (ω₂ : ι → ℝ) (γ : ℝ) (q x : ι → ℝ) : ι → ℝ :=
  A⁻¹ *ᵥ (γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) - q)

/-- Definitional expansion of `zStep`. -/
theorem zStep_def (A : Matrix ι ι ℝ) (ω₂ : ι → ℝ) (γ : ℝ) (q x : ι → ℝ) :
    zStep A ω₂ γ q x = A⁻¹ *ᵥ (γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) - q) := rfl

/-- When `A` is invertible, `zStep A ω₂ γ q x` solves the linear system
`A *ᵥ z = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) - q`. -/
theorem mulVec_zStep {A : Matrix ι ι ℝ} (hA : IsUnit A) (ω₂ : ι → ℝ) (γ : ℝ) (q x : ι → ℝ) :
    A *ᵥ zStep A ω₂ γ q x = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) - q := by
  rw [zStep_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA),
    Matrix.one_mulVec]

/-- When `A` is invertible, `A *ᵥ zStep A ω₂ γ q x + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x))`. -/
theorem mulVec_zStep_add {A : Matrix ι ι ℝ} (hA : IsUnit A) (ω₂ : ι → ℝ) (γ : ℝ) (q x : ι → ℝ) :
    A *ᵥ zStep A ω₂ γ q x + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) := by
  rw [mulVec_zStep hA, sub_add_cancel]

/-- Continuity of `zStep` in the modulus vector `x`. -/
theorem continuous_zStep (A : Matrix ι ι ℝ) (ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ) :
    Continuous (zStep A ω₂ γ q) := by
  have habs : Continuous (vecAbs : (ι → ℝ) → (ι → ℝ)) :=
    continuous_pi fun i ↦ continuous_abs.comp (continuous_apply i)
  have hmv : ∀ M : Matrix ι ι ℝ, Continuous (fun v : ι → ℝ ↦ M *ᵥ v) := fun M ↦
    continuous_pi fun i ↦ by simp only [mulVec, dotProduct]; fun_prop
  unfold zStep
  exact (hmv A⁻¹).comp (((hmv (diagonal ω₂)).comp (habs.sub continuous_id)).const_smul γ⁻¹ |>.sub
    continuous_const)

/-- Entrywise Lipschitz sensitivity bound
`|(zStep A ω₂ γ q x - zStep A ω₂ γ q y) i| ≤
  (2 / γ) * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) i`
for `0 < γ` and `0 ≤ ω₂`. -/
theorem abs_zStep_sub_le (A : Matrix ι ι ℝ) {ω₂ : ι → ℝ} (hω₂ : ∀ i, 0 ≤ ω₂ i) {γ : ℝ}
    (hγ : 0 < γ) (q x y : ι → ℝ) (i : ι) :
    |(zStep A ω₂ γ q x - zStep A ω₂ γ q y) i| ≤
      (2 / γ) * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) i := by
  have hdiff : zStep A ω₂ γ q x - zStep A ω₂ γ q y =
      γ⁻¹ • (A⁻¹ *ᵥ (diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y)))) := by
    simp only [zStep_def, ← mulVec_sub, sub_sub_sub_cancel_right, ← smul_sub, mulVec_smul]
  rw [hdiff, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
  have hcoord : ∀ j, |(diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y))) j| ≤
      2 * (ω₂ j * vecAbs (x - y) j) := fun j ↦ by
    simp only [mulVec_diagonal, Pi.sub_apply, vecAbs_apply, abs_mul, abs_of_nonneg (hω₂ j)]
    have h1 : |(|x j| - x j) - (|y j| - y j)| ≤ 2 * |x j - y j| := by
      have htri : |(|x j| - |y j|) - (x j - y j)| ≤ |(|x j| - |y j|)| + |x j - y j| :=
        abs_sub _ _
      have habs : |(|x j| - |y j|)| ≤ |x j - y j| := abs_abs_sub_abs_le_abs_sub (x j) (y j)
      have heq : (|x j| - x j) - (|y j| - y j) = (|x j| - |y j|) - (x j - y j) := by ring
      rw [heq]
      linarith
    calc
      ω₂ j * |(|x j| - x j) - (|y j| - y j)| ≤ ω₂ j * (2 * |x j - y j|) :=
        mul_le_mul_of_nonneg_left h1 (hω₂ j)
      _ = 2 * (ω₂ j * |x j - y j|) := by ring
  have hmv := A⁻¹.entrywiseAbs_mulVec_le (diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y))) i
  simp only [Real.norm_eq_abs] at hmv
  have hstep : (A⁻¹.entrywiseAbs *ᵥ
      fun j ↦ |(diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y))) j|) i ≤
      2 * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) i := by
    rw [← Matrix.mulVec_mulVec]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiag : (diagonal ω₂ *ᵥ vecAbs (x - y)) j = ω₂ j * vecAbs (x - y) j :=
      mulVec_diagonal ω₂ (vecAbs (x - y)) j
    simp only [mulVec, dotProduct] at hdiag
    calc
      A⁻¹.entrywiseAbs i j * |∑ k, diagonal ω₂ j k * ((vecAbs x - x) - (vecAbs y - y)) k|
          = A⁻¹.entrywiseAbs i j * |(diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y))) j| := rfl
      _ ≤ A⁻¹.entrywiseAbs i j * (2 * (ω₂ j * vecAbs (x - y) j)) :=
        mul_le_mul_of_nonneg_left (hcoord j) (A⁻¹.entrywiseAbs_isEntrywiseNonneg i j)
      _ = ∑ k, 2 * (A⁻¹.entrywiseAbs i j * (diagonal ω₂ j k * vecAbs (x - y) k)) := by
        rw [← hdiag]; simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    γ⁻¹ * |(A⁻¹ *ᵥ (diagonal ω₂ *ᵥ ((vecAbs x - x) - (vecAbs y - y)))) i|
        ≤ γ⁻¹ * (2 * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) i) :=
      mul_le_mul_of_nonneg_left (hmv.trans hstep) (inv_nonneg.mpr hγ.le)
    _ = (2 / γ) * ((A⁻¹.entrywiseAbs * diagonal ω₂) *ᵥ vecAbs (x - y)) i := by ring

/-- One step
`x ↦ (Ω₂ + M Ω₁ + φ Ω₁)⁻¹ *ᵥ ((N Ω₁ + φ Ω₁) *ᵥ x + (Ω₂ - A Ω₁) *ᵥ |x| - γ • A *ᵥ ζ(z(x)) - γ • q)`
of the relaxation modulus-based iterative method. -/
noncomputable def nrmStep (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ι → ℝ :=
  (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹ *ᵥ
    ((N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
      (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x -
      γ • (A *ᵥ ζ (zStep A ω₂ γ q x)) - γ • q)

/-- Definitional expansion of `nrmStep`. -/
theorem nrmStep_def (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    nrmStep A M N φ ω₁ ω₂ γ q ζ x =
      (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)⁻¹ *ᵥ
        ((N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
          (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x -
          γ • (A *ᵥ ζ (zStep A ω₂ γ q x)) - γ • q) := rfl

/-- Linear-system form of `nrmStep` when `Ω₂ + M Ω₁ + φ Ω₁` is invertible. -/
theorem mulVec_nrmStep {A M N : Matrix ι ι ℝ} {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁)) (γ : ℝ)
    (q : ι → ℝ) (ζ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ
        nrmStep A M N φ ω₁ ω₂ γ q ζ x =
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
        (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x -
        γ • (A *ᵥ ζ (zStep A ω₂ γ q x)) - γ • q := by
  rw [nrmStep_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _
      ((diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁).isUnit_iff_isUnit_det.mp hu),
    Matrix.one_mulVec]

/-- Modulus sequence `x^{(k)} = (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x₀`. -/
noncomputable def nrmModulusSeq (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x₀

/-- Definitional expansion of `nrmModulusSeq`. -/
theorem nrmModulusSeq_def (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k = (nrmStep A M N φ ω₁ ω₂ γ q ζ)^[k] x₀ := rfl

@[simp, grind =]
theorem nrmModulusSeq_zero (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) :
    nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem nrmModulusSeq_succ (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ (k + 1) =
      nrmStep A M N φ ω₁ ω₂ γ q ζ (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k) :=
  Function.iterate_succ_apply' _ k x₀

/-- Complementarity iterate sequence `z^{(k)} = zStep A ω₂ γ q (x^{(k)})` generated by the
relaxation modulus-based iterative method. -/
noncomputable def nrmIterSeq (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  zStep A ω₂ γ q (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k)

/-- Definitional expansion of `nrmIterSeq`. -/
theorem nrmIterSeq_def (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) (k : ℕ) :
    nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀ k =
      zStep A ω₂ γ q (nrmModulusSeq A M N φ ω₁ ω₂ γ q ζ x₀ k) := rfl

@[simp, grind =]
theorem nrmIterSeq_zero (A M N : Matrix ι ι ℝ) (φ ω₁ ω₂ : ι → ℝ) (γ : ℝ) (q : ι → ℝ)
    (ζ : (ι → ℝ) → (ι → ℝ)) (x₀ : ι → ℝ) :
    nrmIterSeq A M N φ ω₁ ω₂ γ q ζ x₀ 0 = zStep A ω₂ γ q x₀ := rfl

/-- Every solution `z` of `ICP(q, A, ζ)` maps via `icpToModulus` to a fixed point `x` of `nrmStep`
satisfying `zStep A ω₂ γ q x = z`. -/
theorem nrmStep_icpToModulus_eq {A M N : Matrix ι ι ℝ} (hA : IsUnit A) (hsplit : A = M - N)
    {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hz : IsICPSolution A q ζ z) :
    let x := icpToModulus A ω₁ ω₂ γ q ζ z
    zStep A ω₂ γ q x = z ∧ nrmStep A M N φ ω₁ ω₂ γ q ζ x = x := by
  intro x
  obtain ⟨_, hw_rec, hfp⟩ := relaxationModulusEq_of_isICPSolution hsplit φ hω₁ hω₂ hγ hz
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hdetM : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁).det :=
    (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁).isUnit_iff_isUnit_det.mp hu
  have hz_step : zStep A ω₂ γ q x = z := by
    rw [zStep_def, ← hw_rec, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec]
  refine ⟨hz_step, ?_⟩
  rw [nrmStep_def, hz_step, ← hfp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM,
    Matrix.one_mulVec]

/-- Every fixed point `x` of `nrmStep` yields a solution `z := zStep A ω₂ γ q x` of `ICP(q, A, ζ)`
whose modulus encoding `icpToModulus A ω₁ ω₂ γ q ζ z` equals `x`. -/
theorem isICPSolution_zStep_of_nrmStep_eq {A M N : Matrix ι ι ℝ} (hA : IsUnit A)
    (hsplit : A = M - N) {φ ω₁ ω₂ : ι → ℝ}
    (hu : IsUnit (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁))
    (hω₁ : ∀ i, 0 < ω₁ i) (hω₂ : ∀ i, 0 < ω₂ i) {γ : ℝ} (hγ : 0 < γ) {q : ι → ℝ}
    {ζ : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (hfix : nrmStep A M N φ ω₁ ω₂ γ q ζ x = x) :
    IsICPSolution A q ζ (zStep A ω₂ γ q x) ∧
      icpToModulus A ω₁ ω₂ γ q ζ (zStep A ω₂ γ q x) = x := by
  set z := zStep A ω₂ γ q x
  have hfp : (diagonal ω₂ + M * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x =
      (N * diagonal ω₁ + diagonal φ * diagonal ω₁) *ᵥ x +
        (diagonal ω₂ - A * diagonal ω₁) *ᵥ vecAbs x - γ • (A *ᵥ ζ z) - γ • q := by
    have h := mulVec_nrmStep (A := A) (M := M) (N := N) hu γ q ζ x
    rwa [hfix] at h
  have hw : A *ᵥ z + q = γ⁻¹ • (diagonal ω₂ *ᵥ (vecAbs x - x)) := mulVec_zStep_add hA ω₂ γ q x
  have hMN : (M * diagonal ω₁) *ᵥ x - (N * diagonal ω₁) *ᵥ x = (A * diagonal ω₁) *ᵥ x := by
    rw [hsplit, sub_mul, sub_mulVec]
  have hAz_eq : A *ᵥ z = A *ᵥ (ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x))) := by
    rw [mulVec_add, mulVec_smul, Matrix.mulVec_mulVec]
    ext i
    have hfpi := congrFun hfp i
    have hwi := congrFun hw i
    have hMNi := congrFun hMN i
    simp only [add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hfpi hwi hMNi ⊢
    have h1 : γ * ((A *ᵥ z) i + q i) =
        (diagonal ω₂ *ᵥ vecAbs x) i - (diagonal ω₂ *ᵥ x) i := by
      have hmul := congrArg (γ * ·) hwi
      field_simp [hγ.ne'] at hmul
      linarith
    have h2 : γ * (A *ᵥ z) i =
        γ * (A *ᵥ ζ z) i + (((A * diagonal ω₁) *ᵥ vecAbs x) i + ((A * diagonal ω₁) *ᵥ x) i) := by
      linarith [hfpi, hMNi, h1]
    have h3 : (A *ᵥ z) i = (A *ᵥ ζ z) i +
        γ⁻¹ * (((A * diagonal ω₁) *ᵥ vecAbs x) i + ((A * diagonal ω₁) *ᵥ x) i) := by
      have hdiv := congrArg (γ⁻¹ * ·) h2
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul,
        ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hdiv
      exact hdiv
    exact h3
  have hz_eq : z = ζ z + γ⁻¹ • (diagonal ω₁ *ᵥ (vecAbs x + x)) :=
    (mulVec_injective_iff_isUnit.mpr hA) hAz_eq
  obtain ⟨_, hicp, hx_eq⟩ := isICPSolution_of_relaxationModulusEq hsplit hω₁ hω₂ hγ hz_eq hfp
  exact ⟨hicp, hx_eq.symm⟩

end Decidable

end IterationMethod

end Papers.arxiv_2306_03563
