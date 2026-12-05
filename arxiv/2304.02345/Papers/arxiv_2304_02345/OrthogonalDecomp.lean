module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2304_02345.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal Decomposition into Homogeneous Fourier Modes

Formalization of Section 3.1 ("Orthogonal decomposition", lines 162–181) of Lars Becker, *Sharp
Fourier extension for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Diagonal shifts `R_t`, `R`**: `diagShift`, `diagRotate`, `diagShift_isTwoPiPeriodic3`,
  `diagShift_isAntipodal3`, `diagShift_isLocalized3`.
- **Even-sum modes `Z_d`, subspaces `X_d`, `X_{d, ε}`, and projection `π_d`**: `evenSumModes`,
  `fourierMonomial3`, `IsHomogMode`, `IsLocalizedHomogMode`, `modeProj`,
  `modeProj_isLocalizedHomogMode`, `modeProj_eq_zero_of_odd`.
- **Orthogonality and `L²((0, 2π)³)` spectral decomposition**: `orthogonal_of_isHomogMode_ne`,
  `hasSum_modeProj_Lp`, `sesquilinear_self_eq_tsum_modeProj`,
  `sesquilinear_self_re_nonneg_of_even_localizedHomogMode`.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Diagonal Rotation and Shift Operators `R_t` and `R` -/

/-- Simultaneous diagonal angle shift `(R_t f)(θ) = f(θ₀ + t, θ₁ + t, θ₂ + t)` on `(S¹)³`. -/
def diagShift (t : ℝ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) : ℂ :=
  f (fun i ↦ θ i + t)

theorem diagShift_def (t : ℝ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    diagShift t f θ = f (fun i ↦ θ i + t) := rfl

@[simp, grind =]
theorem diagShift_apply (t : ℝ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    diagShift t f θ = f (fun i ↦ θ i + t) := rfl

/-- Simultaneous unit-angle diagonal rotation `(R f)(θ) = f(θ₀ + 1, θ₁ + 1, θ₂ + 1)`. -/
def diagRotate (f : (Fin 3 → ℝ) → ℂ) : (Fin 3 → ℝ) → ℂ := diagShift 1 f

theorem diagRotate_def (f : (Fin 3 → ℝ) → ℂ) : diagRotate f = diagShift 1 f := rfl

@[simp, grind =]
theorem diagRotate_apply (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    diagRotate f θ = f (fun i ↦ θ i + 1) := rfl

@[simp]
theorem diagShift_zero (f : (Fin 3 → ℝ) → ℂ) : diagShift 0 f = f := by
  ext θ; simp [diagShift]

theorem diagShift_add (s t : ℝ) (f : (Fin 3 → ℝ) → ℂ) :
    diagShift (s + t) f = diagShift s (diagShift t f) := by
  ext θ; simp only [diagShift_apply, add_assoc]

@[simp]
theorem diagShift_neg_add (t : ℝ) (f : (Fin 3 → ℝ) → ℂ) :
    diagShift (-t) (diagShift t f) = f := by
  rw [← diagShift_add, neg_add_cancel, diagShift_zero]

@[simp]
theorem diagShift_smul (t : ℝ) (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) :
    diagShift t (c • f) = c • diagShift t f := rfl

theorem diagShift_const_mul (t : ℝ) (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) :
    diagShift t (fun θ ↦ c * f θ) = fun θ ↦ c * diagShift t f θ := rfl

@[simp]
theorem diagShift_add_fun (t : ℝ) (f g : (Fin 3 → ℝ) → ℂ) :
    diagShift t (f + g) = diagShift t f + diagShift t g := rfl

@[simp]
theorem diagShift_sub_fun (t : ℝ) (f g : (Fin 3 → ℝ) → ℂ) :
    diagShift t (f - g) = diagShift t f - diagShift t g := rfl

private lemma add_const_eq_three_updates (θ : Fin 3 → ℝ) (c : ℝ) :
    (fun i ↦ θ i + c) =
      let θ₀ := Function.update θ 0 (θ 0 + c)
      let θ₁ := Function.update θ₀ 1 (θ₀ 1 + c)
      Function.update θ₁ 2 (θ₁ 2 + c) := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise `2π`-periodic functions are invariant under `diagShift (2 * Real.pi)`. -/
theorem diagShift_two_pi {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) :
    diagShift (2 * Real.pi) f = f := by
  ext θ; rw [diagShift_apply, add_const_eq_three_updates]; dsimp only; rw [hf, hf, hf]

theorem diagShift_add_two_pi {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) (t : ℝ) :
    diagShift (t + 2 * Real.pi) f = diagShift t f := by
  rw [diagShift_add, diagShift_two_pi hf]

/-- Antipodal functions are invariant under `diagShift Real.pi`. -/
theorem diagShift_pi {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) :
    diagShift Real.pi f = f := by
  ext θ; rw [diagShift_apply, add_const_eq_three_updates]; dsimp only; rw [hf, hf, hf]

theorem diagShift_add_pi {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) (t : ℝ) :
    diagShift (t + Real.pi) f = diagShift t f := by
  rw [diagShift_add, diagShift_pi hf]

/-- Diagonal shift preserves coordinatewise `2π`-periodicity. -/
theorem diagShift_isTwoPiPeriodic3 {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) (t : ℝ) :
    IsTwoPiPeriodic3 (diagShift t f) := by
  intro θ i
  have hupd : (fun j ↦ Function.update θ i (θ i + 2 * Real.pi) j + t) =
      Function.update (fun j ↦ θ j + t) i ((fun j ↦ θ j + t) i + 2 * Real.pi) := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; ring
    · simp [hji]
  simp only [diagShift_apply, hupd]; exact hf (fun j ↦ θ j + t) i

/-- Diagonal shift preserves antipodality (`π`-periodicity in each coordinate). -/
theorem diagShift_isAntipodal3 {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) (t : ℝ) :
    IsAntipodal3 (diagShift t f) := by
  intro θ i
  have hupd : (fun j ↦ Function.update θ i (θ i + Real.pi) j + t) =
      Function.update (fun j ↦ θ j + t) i ((fun j ↦ θ j + t) i + Real.pi) := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; ring
    · simp [hji]
  simp only [diagShift_apply, hupd]; exact hf (fun j ↦ θ j + t) i

/-- Membership in `periodicCylinder ε` is invariant under translation along `diagVec3`. -/
theorem add_smul_diagVec3_mem_periodicCylinder_iff (ε : ℝ) (θ : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : θ + t • diagVec3 ∈ periodicCylinder ε ↔ θ ∈ periodicCylinder ε := by
  simp only [mem_periodicCylinder_iff_projH, projH_add_diagVec3]

/-- Diagonal shift preserves cylindrical support localization `IsLocalized3 ε`. -/
theorem diagShift_isLocalized3 {ε : ℝ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsLocalized3 ε f) (t : ℝ) :
    IsLocalized3 ε (diagShift t f) := by
  intro θ hθ
  have hθt : θ + t • diagVec3 ∉ periodicCylinder ε := by
    rwa [add_smul_diagVec3_mem_periodicCylinder_iff]
  have hcoe : (⇑(θ + t • diagVec3) : Fin 3 → ℝ) = fun i ↦ θ i + t := by
    ext i; simp [PiLp.add_apply, PiLp.smul_apply]
  rw [diagShift_apply, ← hcoe]; exact hf (θ + t • diagVec3) hθt

/-! ### 2. Even-Sum Modes `Z_d`, Homogeneous Spaces `X_d`, and Projection `π_d` -/

/-- Even-sum Fourier index set `Z_d = {(k₀, k₁, k₂) ∈ (2ℤ)³ | k₀ + k₁ + k₂ = d}`. -/
def evenSumModes (d : ℤ) : Set (Fin 3 → ℤ) :=
  {k | (∀ i, Even (k i)) ∧ k 0 + k 1 + k 2 = d}

@[simp, grind =]
theorem mem_evenSumModes_iff (d : ℤ) (k : Fin 3 → ℤ) :
    k ∈ evenSumModes d ↔ (∀ i, Even (k i)) ∧ k 0 + k 1 + k 2 = d := Iff.rfl

/-- For odd `d`, the even-sum mode set `Z_d` is empty. -/
theorem evenSumModes_eq_empty_of_odd {d : ℤ} (hd : ¬ Even d) : evenSumModes d = ∅ := by
  ext k; simp only [mem_evenSumModes_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro heven hsum; apply hd; rw [← hsum]; exact ((heven 0).add (heven 1)).add (heven 2)

/-- Trigonometric Fourier monomial `θ ↦ exp(i (k₀ θ₀ + k₁ θ₁ + k₂ θ₂))` on `(S¹)³`. -/
noncomputable def fourierMonomial3 (k : Fin 3 → ℤ) (θ : Fin 3 → ℝ) : ℂ :=
  Complex.exp (((k 0 : ℝ) * θ 0 + (k 1 : ℝ) * θ 1 + (k 2 : ℝ) * θ 2) * Complex.I)

theorem fourierMonomial3_def (k : Fin 3 → ℤ) (θ : Fin 3 → ℝ) :
    fourierMonomial3 k θ =
      Complex.exp (((k 0 : ℝ) * θ 0 + (k 1 : ℝ) * θ 1 + (k 2 : ℝ) * θ 2) * Complex.I) := rfl

@[simp, grind =]
theorem fourierMonomial3_apply (k : Fin 3 → ℤ) (θ : Fin 3 → ℝ) :
    fourierMonomial3 k θ =
      Complex.exp (((k 0 : ℝ) * θ 0 + (k 1 : ℝ) * θ 1 + (k 2 : ℝ) * θ 2) * Complex.I) := rfl

/-- Every Fourier monomial `fourierMonomial3 k` is coordinatewise `2π`-periodic. -/
theorem fourierMonomial3_isTwoPiPeriodic3 (k : Fin 3 → ℤ) :
    IsTwoPiPeriodic3 (fourierMonomial3 k) := by
  intro θ i
  have hphase :
      (((k 0 : ℝ) * Function.update θ i (θ i + 2 * Real.pi) 0 +
          (k 1 : ℝ) * Function.update θ i (θ i + 2 * Real.pi) 1 +
          (k 2 : ℝ) * Function.update θ i (θ i + 2 * Real.pi) 2) : ℂ) * Complex.I =
        (((k 0 : ℝ) * θ 0 + (k 1 : ℝ) * θ 1 + (k 2 : ℝ) * θ 2) : ℂ) * Complex.I +
          (k i : ℂ) * (2 * Real.pi * Complex.I) := by
    fin_cases i <;> simp [Function.update_self] <;> ring
  simp only [fourierMonomial3_apply]
  rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Predicate characterizing the homogeneous eigenspace `X_d`: `R_t f = e^{i d t} f`. -/
def IsHomogMode (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  ∀ t : ℝ, ∀ θ : Fin 3 → ℝ, diagShift t f θ = Complex.exp (d * t * Complex.I) * f θ

@[simp, grind =]
theorem isHomogMode_iff (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) :
    IsHomogMode d f ↔
      ∀ t : ℝ, ∀ θ : Fin 3 → ℝ, diagShift t f θ = Complex.exp (d * t * Complex.I) * f θ :=
  Iff.rfl

theorem IsHomogMode.diagShift_eq {d : ℤ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f) (t : ℝ) :
    diagShift t f = Complex.exp (d * t * Complex.I) • f := by ext θ; exact hf t θ

theorem IsHomogMode.diagRotate_eq {d : ℤ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f) :
    diagRotate f = Complex.exp (d * Complex.I) • f := by
  simpa [diagRotate] using hf.diagShift_eq 1

theorem IsHomogMode.zero (d : ℤ) : IsHomogMode d 0 := fun _ _ ↦ by simp

theorem IsHomogMode.add {d : ℤ} {f g : (Fin 3 → ℝ) → ℂ}
    (hf : IsHomogMode d f) (hg : IsHomogMode d g) : IsHomogMode d (f + g) := fun t θ ↦ by
  simp only [diagShift_add_fun, Pi.add_apply, hf t θ, hg t θ, mul_add]

theorem IsHomogMode.sub {d : ℤ} {f g : (Fin 3 → ℝ) → ℂ}
    (hf : IsHomogMode d f) (hg : IsHomogMode d g) : IsHomogMode d (f - g) := fun t θ ↦ by
  simp only [diagShift_sub_fun, Pi.sub_apply, hf t θ, hg t θ, mul_sub]

theorem IsHomogMode.smul {d : ℤ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f) (c : ℂ) :
    IsHomogMode d (c • f) := fun t θ ↦ by
  simp only [diagShift_smul, Pi.smul_apply, smul_eq_mul, hf t θ]; ring

/-- A Fourier monomial `fourierMonomial3 k` belongs to `X_d` iff `k₀ + k₁ + k₂ = d`. -/
theorem fourierMonomial3_isHomogMode_iff (d : ℤ) (k : Fin 3 → ℤ) :
    IsHomogMode d (fourierMonomial3 k) ↔ k 0 + k 1 + k 2 = d := by
  constructor
  · intro hk
    have h1 : Complex.exp (((k 0 : ℂ) + (k 1 : ℂ) + (k 2 : ℂ)) * Complex.I) =
        Complex.exp ((d : ℂ) * Complex.I) := by simpa using hk 1 0
    rcases Complex.exp_eq_exp_iff_exists_int.mp h1 with ⟨n₁, hn₁⟩
    have hre₁ : ((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ)) - (d : ℝ) = 2 * Real.pi * (n₁ : ℝ) := by
      have him := congr_arg Complex.im hn₁; simp at him; linarith
    by_cases hn0 : n₁ = 0
    · subst hn0; rw [Int.cast_zero, mul_zero] at hre₁; exact_mod_cast sub_eq_zero.mp hre₁
    · exfalso; let t₀ : ℝ := 1 / (2 * (n₁ : ℝ))
      have ht : Complex.exp ((((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ)) * t₀ : ℝ) * Complex.I) =
          Complex.exp (((d : ℝ) * t₀ : ℝ) * Complex.I) := by simpa [add_mul] using hk t₀ 0
      rcases Complex.exp_eq_exp_iff_exists_int.mp ht with ⟨n₂, hn₂⟩
      have hre₂ : (((k 0 : ℝ) + (k 1 : ℝ) + (k 2 : ℝ)) - (d : ℝ)) * t₀ =
          2 * Real.pi * (n₂ : ℝ) := by
        have him := congr_arg Complex.im hn₂; simp at him; linarith
      rw [hre₁] at hre₂
      have hn1R : (n₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h12 : (1 : ℝ) = 2 * (n₂ : ℝ) := by dsimp only [t₀] at hre₂; field_simp at hre₂; linarith
      have h12Z : (1 : ℤ) = 2 * n₂ := by exact_mod_cast h12
      omega
  · intro hsum t θ; simp only [diagShift_apply, fourierMonomial3_apply]; push_cast
    have hsumC : ((k 0 : ℂ) + (k 1 : ℂ) + (k 2 : ℂ)) = (d : ℂ) := by exact_mod_cast hsum
    have hphase : ((k 0 : ℂ) * ((θ 0 : ℂ) + (t : ℂ)) + (k 1 : ℂ) * ((θ 1 : ℂ) + (t : ℂ)) +
        (k 2 : ℂ) * ((θ 2 : ℂ) + (t : ℂ))) * Complex.I = (d : ℂ) * (t : ℂ) * Complex.I +
          ((k 0 : ℂ) * (θ 0 : ℂ) + (k 1 : ℂ) * (θ 1 : ℂ) + (k 2 : ℂ) * (θ 2 : ℂ)) *
            Complex.I := by
      calc _ = ((k 0 : ℂ) + (k 1 : ℂ) + (k 2 : ℂ)) * (t : ℂ) * Complex.I +
              ((k 0 : ℂ) * (θ 0 : ℂ) + (k 1 : ℂ) * (θ 1 : ℂ) + (k 2 : ℂ) * (θ 2 : ℂ)) *
                Complex.I := by ring
        _ = _ := by rw [hsumC]
    rw [hphase, Complex.exp_add]

/-- Localized antipodal homogeneous mode subspace `X_{d, ε} = V_ε ∩ X_d`. -/
def IsLocalizedHomogMode (d : ℤ) (ε : ℝ) (f : (Fin 3 → ℝ) → ℂ) : Prop :=
  IsTwoPiPeriodic3 f ∧ IsAntipodal3 f ∧ IsLocalized3 ε f ∧ IsHomogMode d f

@[simp, grind =]
theorem isLocalizedHomogMode_iff (d : ℤ) (ε : ℝ) (f : (Fin 3 → ℝ) → ℂ) :
    IsLocalizedHomogMode d ε f ↔
      IsTwoPiPeriodic3 f ∧ IsAntipodal3 f ∧ IsLocalized3 ε f ∧ IsHomogMode d f :=
  Iff.rfl

/-- Orthogonal projection `(π_d f)(θ) = ∫₀¹ exp(-2π i d t) f(θ₀ + 2π t, θ₁ + 2π t, θ₂ + 2π t) dt`
onto the homogeneous mode space `X_d`. -/
noncomputable def modeProj (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    Complex.exp (-2 * Real.pi * Complex.I * d * t) * f (fun i ↦ θ i + 2 * Real.pi * t)

theorem modeProj_def (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    modeProj d f θ =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * d * t) * f (fun i ↦ θ i + 2 * Real.pi * t) := rfl

@[simp, grind =]
theorem modeProj_apply (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    modeProj d f θ =
      ∫ t in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * d * t) * f (fun i ↦ θ i + 2 * Real.pi * t) := rfl

/-- Identification of `modeProj d f θ` with the `d`-th 1D Fourier coefficient on `(0, 1]` of
`t ↦ f (θ + 2π t)`. -/
theorem modeProj_eq_fourierCoeffOn (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) (θ : Fin 3 → ℝ) :
    modeProj d f θ =
      fourierCoeffOn zero_lt_one (fun t ↦ f (fun i ↦ θ i + 2 * Real.pi * t)) d := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, fourier_coe_apply, smul_eq_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_; congr 2; push_cast; ring

@[simp]
theorem modeProj_zero (d : ℤ) : modeProj d 0 = 0 := by ext θ; simp [modeProj]

@[simp]
theorem modeProj_smul (d : ℤ) (c : ℂ) (f : (Fin 3 → ℝ) → ℂ) :
    modeProj d (c • f) = c • modeProj d f := by
  ext θ; simp only [modeProj_apply, Pi.smul_apply, smul_eq_mul]
  have hmul : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * d * t) *
      (c * f (fun i ↦ θ i + 2 * Real.pi * t))) = fun t : ℝ ↦
      c * (Complex.exp (-2 * Real.pi * Complex.I * d * t) *
        f (fun i ↦ θ i + 2 * Real.pi * t)) := by ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul]

/-- `modeProj d` preserves coordinatewise `2π`-periodicity. -/
theorem modeProj_isTwoPiPeriodic3 {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) (d : ℤ) :
    IsTwoPiPeriodic3 (modeProj d f) := by
  intro θ i; simp only [modeProj_apply]; congr 1 with t
  have hupd : (fun j ↦ Function.update θ i (θ i + 2 * Real.pi) j + 2 * Real.pi * t) =
      Function.update (fun j ↦ θ j + 2 * Real.pi * t) i
        ((fun j ↦ θ j + 2 * Real.pi * t) i + 2 * Real.pi) := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; ring
    · simp [hji]
  rw [hupd, hf]

/-- `modeProj d` preserves antipodality (`π`-periodicity in each coordinate). -/
theorem modeProj_isAntipodal3 {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) (d : ℤ) :
    IsAntipodal3 (modeProj d f) := by
  intro θ i; simp only [modeProj_apply]; congr 1 with t
  have hupd : (fun j ↦ Function.update θ i (θ i + Real.pi) j + 2 * Real.pi * t) =
      Function.update (fun j ↦ θ j + 2 * Real.pi * t) i
        ((fun j ↦ θ j + 2 * Real.pi * t) i + Real.pi) := by
    ext j; by_cases hji : j = i
    · subst hji; simp only [Function.update_self]; ring
    · simp [hji]
  rw [hupd, hf]

/-- `modeProj d` preserves cylindrical support localization (`π_d(V_ε) ⊂ V_ε`). -/
theorem modeProj_isLocalized3 {ε : ℝ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsLocalized3 ε f) (d : ℤ) :
    IsLocalized3 ε (modeProj d f) := by
  intro θ hθ
  have hzero : ∀ t : ℝ, f (fun i ↦ θ i + 2 * Real.pi * t) = 0 := by
    intro t
    have hθt : θ + (2 * Real.pi * t) • diagVec3 ∉ periodicCylinder ε := by
      rwa [add_smul_diagVec3_mem_periodicCylinder_iff]
    have hcoe : (⇑(θ + (2 * Real.pi * t) • diagVec3) : Fin 3 → ℝ) =
        fun i ↦ θ i + 2 * Real.pi * t := by ext i; simp [PiLp.add_apply, PiLp.smul_apply]
    rw [← hcoe]; exact hf (θ + (2 * Real.pi * t) • diagVec3) hθt
  simp [modeProj_apply, hzero]

/-- For every `2π`-periodic function `f`, `modeProj d f` lies in the homogeneous eigenspace
`X_d`. -/
theorem modeProj_isHomogMode {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) (d : ℤ) :
    IsHomogMode d (modeProj d f) := by
  intro s θ
  let τ : ℝ := s / (2 * Real.pi)
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (-2 * Real.pi * Complex.I * d * u) * f (fun i ↦ θ i + 2 * Real.pi * u)
  have hf2pi : ∀ ψ : Fin 3 → ℝ, f (fun i ↦ ψ i + 2 * Real.pi) = f ψ :=
    fun ψ ↦ congr_fun (diagShift_two_pi hf) ψ
  have hper : Function.Periodic g 1 := by
    intro u
    have harg : (-2 * Real.pi * Complex.I * d * ((u + 1 : ℝ) : ℂ) : ℂ) =
        -2 * Real.pi * Complex.I * d * u + (-d : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    have hfarg : (fun i ↦ θ i + 2 * Real.pi * (u + 1)) =
        fun i ↦ (θ i + 2 * Real.pi * u) + 2 * Real.pi := by ext i; ring
    dsimp only [g]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hfarg, hf2pi]
  have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hrew : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * d * t) *
      f (fun i ↦ (θ i + s) + 2 * Real.pi * t)) =
      fun t : ℝ ↦ Complex.exp (d * s * Complex.I) * g (t + τ) := by
    ext t
    have hshift : (fun i ↦ (θ i + s) + 2 * Real.pi * t) =
        fun i ↦ θ i + 2 * Real.pi * (t + τ) := by ext i; dsimp only [τ]; field_simp; ring
    have hexp : Complex.exp (-2 * Real.pi * Complex.I * d * t) = Complex.exp (d * s * Complex.I) *
        Complex.exp (-2 * Real.pi * Complex.I * d * ((t + τ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [τ]
      have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi_ne
      push_cast; field_simp; ring
    dsimp only [g]; rw [hshift, hexp, mul_assoc]
  rw [diagShift_apply, modeProj_apply, hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_right]
  have h1 : 1 + τ = (0 + τ) + 1 := by ring
  rw [h1, hper.intervalIntegral_add_eq (0 + τ) 0]; simp [g, modeProj_apply]

/-- For every `f ∈ V_ε`, `modeProj d f` belongs to `X_{d, ε} = V_ε ∩ X_d`. -/
theorem modeProj_isLocalizedHomogMode {ε : ℝ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_per : IsTwoPiPeriodic3 f) (hf_anti : IsAntipodal3 f) (hf_loc : IsLocalized3 ε f)
    (d : ℤ) : IsLocalizedHomogMode d ε (modeProj d f) :=
  ⟨modeProj_isTwoPiPeriodic3 hf_per d, modeProj_isAntipodal3 hf_anti d,
    modeProj_isLocalized3 hf_loc d, modeProj_isHomogMode hf_per d⟩

/-- For any antipodal function `f` and odd `d`, the projection `modeProj d f` vanishes identically
(`X_{d, ε} = {0}` for odd `d`). -/
theorem modeProj_eq_zero_of_odd {f : (Fin 3 → ℝ) → ℂ} (hf : IsAntipodal3 f) {d : ℤ}
    (hd : ¬ Even d) : modeProj d f = 0 := by
  ext θ
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (-2 * Real.pi * Complex.I * d * u) * f (fun i ↦ θ i + 2 * Real.pi * u)
  have hfpi : ∀ ψ : Fin 3 → ℝ, f (fun i ↦ ψ i + Real.pi) = f ψ :=
    fun ψ ↦ congr_fun (diagShift_pi hf) ψ
  have hhalf : ∀ u : ℝ, g (u + 1 / 2) = -g u := by
    intro u
    have hfarg : (fun i ↦ θ i + 2 * Real.pi * (u + 1 / 2)) =
        fun i ↦ (θ i + 2 * Real.pi * u) + Real.pi := by ext i; ring
    have hexp_odd : Complex.exp (-(Real.pi * Complex.I * d)) = -1 := by
      rcases Int.not_even_iff_odd.mp hd with ⟨m, rfl⟩
      have harg : -(Real.pi * Complex.I * ((2 * m + 1 : ℤ) : ℂ)) =
          Real.pi * Complex.I + ((-m - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have harg : (-2 * Real.pi * Complex.I * d * ((u + 1 / 2 : ℝ) : ℂ) : ℂ) =
        -2 * Real.pi * Complex.I * d * u + -(Real.pi * Complex.I * d) := by push_cast; ring
    dsimp only [g]
    rw [hfarg, hfpi, harg, Complex.exp_add, hexp_odd, mul_neg_one, neg_mul]
  change ∫ u in (0 : ℝ)..1, g u = 0
  by_cases hint : IntervalIntegrable g volume 0 1
  · have h1 : IntervalIntegrable g volume 0 (1 / 2) :=
      hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    have h2 : IntervalIntegrable g volume (1 / 2) 1 :=
      hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hshift : ∫ u in (1 / 2 : ℝ)..1, g u = ∫ u in (0 : ℝ)..(1 / 2), g (u + 1 / 2) := by
      have h := intervalIntegral.integral_comp_add_right g (1 / 2 : ℝ) (a := 0) (b := 1 / 2)
      have h12 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
      rw [zero_add, h12] at h; exact h.symm
    rw [hshift]; simp_rw [hhalf, intervalIntegral.integral_neg]; ring
  · exact intervalIntegral.integral_undef hint

/-- `modeProj d` acts as the identity on `X_d`. -/
theorem modeProj_of_isHomogMode_self {d : ℤ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f) :
    modeProj d f = f := by
  ext θ
  have hrew : (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * d * t) *
      f (fun i ↦ θ i + 2 * Real.pi * t)) = fun _ : ℝ ↦ f θ := by
    ext t; have h := hf (2 * Real.pi * t) θ; rw [diagShift_apply] at h
    rw [h, ← mul_assoc, ← Complex.exp_add]
    have hzero : (-2 * Real.pi * Complex.I * d * t +
        (d : ℂ) * ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) = 0 := by push_cast; ring
    rw [hzero, Complex.exp_zero, one_mul]
  rw [modeProj_apply, hrew]; simp

/-- `modeProj d'` annihilates `X_d` whenever `d' ≠ d`. -/
theorem modeProj_of_isHomogMode_ne {d d' : ℤ} {f : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f)
    (hdd' : d' ≠ d) : modeProj d' f = 0 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ext θ; rw [modeProj_eq_fourierCoeffOn]
  have hrew : (fun t : ℝ ↦ f (fun i ↦ θ i + 2 * Real.pi * t)) =
      fun t : ℝ ↦ f θ * fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ)) := by
    ext t; have h := hf (2 * Real.pi * t) θ; rw [diagShift_apply] at h
    rw [h, mul_comm, fourier_coe_apply]; congr 2
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one, div_one]; ring
  have hconst := fourierCoeffOn.const_mul
    (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ))) (f θ) d' zero_lt_one
  have hcoeff := fourierCoeff_liftIoc_eq (T := (1 : ℝ)) (a := (0 : ℝ))
    (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ))) d'
  rw [hrew, hconst]
  have hlift : AddCircle.liftIoc (1 : ℝ) 0
      (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ))) =
      fourier (T := (1 : ℝ)) d := by
    ext z; induction z using QuotientAddGroup.induction_on with
    | H x =>
      exact congr_arg (fourier (T := (1 : ℝ)) d)
        (AddCircle.coe_equivIoc (y := (x : AddCircle (1 : ℝ))))
  have hzero : fourierCoeffOn zero_lt_one
      (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ))) d' = 0 := by
    have hcoeff' : fourierCoeff
        (AddCircle.liftIoc (1 : ℝ) 0
          (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ)))) d' =
        fourierCoeffOn zero_lt_one
          (fun t : ℝ ↦ fourier (T := (1 : ℝ)) d (t : AddCircle (1 : ℝ))) d' := by
      simpa [zero_add] using hcoeff
    rw [← hcoeff', hlift, fourierCoeff_fourier, Pi.single_eq_of_ne hdd']
  rw [hzero, mul_zero]; rfl

/-- `modeProj d` is idempotent on `2π`-periodic functions (`π_d ∘ π_d = π_d`). -/
theorem modeProj_idem {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) (d : ℤ) :
    modeProj d (modeProj d f) = modeProj d f :=
  modeProj_of_isHomogMode_self (modeProj_isHomogMode hf d)

/-- Distinct mode projections annihilate each other (`π_{d'} ∘ π_d = 0` for `d' ≠ d`). -/
theorem modeProj_modeProj_ne {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f) {d d' : ℤ}
    (hdd' : d' ≠ d) : modeProj d' (modeProj d f) = 0 :=
  modeProj_of_isHomogMode_ne (modeProj_isHomogMode hf d) hdd'

/-! ### 3. Orthogonality of Distinct Homogeneous Modes -/

/-- Distinct homogeneous eigenspaces `X_d` and `X_{d'}` (`d ≠ d'`) are orthogonal with respect to
any sesquilinear form `B` invariant under simultaneous diagonal shifts `diagShift t`. -/
theorem orthogonal_of_isHomogMode_ne {d d' : ℤ} (hdd' : d ≠ d')
    {f g : (Fin 3 → ℝ) → ℂ} (hf : IsHomogMode d f) (hg : IsHomogMode d' g)
    (B : ((Fin 3 → ℝ) → ℂ) → ((Fin 3 → ℝ) → ℂ) → ℂ)
    (hinv : ∀ t : ℝ, B (diagShift t f) (diagShift t g) = B f g)
    (hleft : ∀ (c : ℂ) u v, B (c • u) v = c * B u v)
    (hright : ∀ (c : ℂ) u v, B u (c • v) = star c * B u v) :
    B f g = 0 := by
  have hdiff : ((d : ℝ) - (d' : ℝ)) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hdd')
  let t : ℝ := Real.pi / ((d : ℝ) - (d' : ℝ))
  have hstep := hinv t
  rw [hf.diagShift_eq t, hg.diagShift_eq t, hleft, hright] at hstep
  have hstar : star (Complex.exp ((d' : ℂ) * (t : ℂ) * Complex.I)) =
      Complex.exp (-(d' : ℂ) * (t : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  rw [hstar, ← mul_assoc, ← Complex.exp_add] at hstep
  have hphase : ((d : ℂ) * (t : ℂ) * Complex.I + -(d' : ℂ) * (t : ℂ) * Complex.I) =
      Real.pi * Complex.I := by
    have hdiffC : ((d : ℂ) - (d' : ℂ)) ≠ 0 := by exact_mod_cast hdiff
    dsimp only [t]; push_cast; field_simp; ring
  rw [hphase, Complex.exp_pi_mul_I, neg_one_mul] at hstep
  exact add_self_eq_zero.mp (by calc B f g + B f g = -B f g + B f g := by nth_rw 1 [← hstep]
    _ = 0 := neg_add_cancel _)

/-! ### 4. `L²((0, 2π)³)` Orthogonal Decomposition and Diagonalization of `B` -/

/-- Fundamental coordinate cube `(0, 2π]³` in `Fin 3 → ℝ`. -/
noncomputable def cube2Pi3 : Set (Fin 3 → ℝ) :=
  Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)

theorem cube2Pi3_def :
    cube2Pi3 = Set.univ.pi fun _ : Fin 3 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi) := rfl

theorem measurableSet_cube2Pi3 : MeasurableSet cube2Pi3 :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

theorem cube2Pi3_ae_eq_Ioo :
    (Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) (2 * Real.pi)) =ᵐ[volume] cube2Pi3 :=
  Measure.pi_Ioo_ae_eq_pi_Ioc

/-- `L²((0, 2π]³; ℂ)` Hilbert space of square-integrable complex functions on the 3-torus. -/
noncomputable abbrev CubeL2 : Type := Lp ℂ 2 (volume.restrict cube2Pi3)

private abbrev Torus3 : Type := Fin 3 → AddCircle (2 * Real.pi)

private noncomputable def μCircle2Pi : Measure (AddCircle (2 * Real.pi)) :=
  @volume (AddCircle (2 * Real.pi)) (@AddCircle.measureSpace (2 * Real.pi) ⟨Real.two_pi_pos⟩)

private instance instIsFiniteMeasureμCircle2Pi : IsFiniteMeasure μCircle2Pi :=
  @AddCircle.isFiniteMeasure (2 * Real.pi) ⟨Real.two_pi_pos⟩

private noncomputable def μTorus : Measure Torus3 := Measure.pi fun _ : Fin 3 ↦ μCircle2Pi

private instance instIsFiniteMeasureμTorus : IsFiniteMeasure μTorus :=
  Measure.pi.instIsFiniteMeasure _

private noncomputable def mkTorus (θ : Fin 3 → ℝ) : Torus3 :=
  fun i ↦ (θ i : AddCircle (2 * Real.pi))

private noncomputable def invTorus (z : Torus3) : Fin 3 → ℝ := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact fun i ↦ (AddCircle.equivIoc (2 * Real.pi) 0 (z i) : ℝ)

private lemma mkTorus_invTorus (z : Torus3) : mkTorus (invTorus z) = z := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  ext i; dsimp only [mkTorus, invTorus]; exact AddCircle.coe_equivIoc (hp := h2pi) (y := z i)

private theorem measurePreserving_mkTorus :
    MeasurePreserving mkTorus (volume.restrict cube2Pi3) μTorus := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmk_meas : Measurable ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  refine ⟨Measurable.of_eval fun i ↦ hmk_meas.comp (measurable_pi_apply i), ?_⟩
  rw [cube2Pi3, volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle (2 * Real.pi))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) μCircle2Pi := by
    have h := AddCircle.measurePreserving_mk (hT := h2pi) (2 * Real.pi) 0
    rw [zero_add] at h; exact h
  change (Measure.pi fun _ : Fin 3 ↦ volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).map
    (fun θ : Fin 3 → ℝ ↦ fun i ↦ ((θ i : ℝ) : AddCircle (2 * Real.pi))) =
    Measure.pi fun _ : Fin 3 ↦ μCircle2Pi
  rw [Measure.pi_map_pi fun _ ↦ hmp.measurable.aemeasurable]; congr 1; funext i; exact hmp.map_eq

private theorem measurePreserving_invTorus :
    MeasurePreserving invTorus μTorus (volume.restrict cube2Pi3) := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hcoord : Measurable (fun y : AddCircle (2 * Real.pi) ↦
      (AddCircle.equivIoc (2 * Real.pi) 0 y : ℝ)) :=
    measurable_subtype_coe.comp
      (AddCircle.measurableEquivIoc (hT := h2pi) (T := 2 * Real.pi) 0).measurable
  have hmeas : Measurable invTorus :=
    Measurable.of_eval fun i ↦ by dsimp only [invTorus]; exact hcoord.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  rw [← measurePreserving_mkTorus.map_eq,
    Measure.map_map hmeas measurePreserving_mkTorus.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_cube2Pi3] with θ hθ
  ext i
  dsimp only [Function.comp_apply, invTorus, mkTorus]
  have hi : θ i ∈ Set.Ioc (0 : ℝ) (0 + 2 * Real.pi) := by
    rw [zero_add]; exact hθ i trivial
  exact congr_arg Subtype.val (AddCircle.equivIoc_coe_eq hi)

private noncomputable def liftTorus (f : (Fin 3 → ℝ) → ℂ) (z : Torus3) : ℂ := f (invTorus z)

private lemma periodic_add_zsmul_coord {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f)
    (θ : Fin 3 → ℝ) (i : Fin 3) (n : ℤ) :
    f (Function.update θ i (θ i + n • (2 * Real.pi))) = f θ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hupd : Function.update θ i (θ i + (k + 1 : ℤ) • (2 * Real.pi)) =
        Function.update (Function.update θ i (θ i + (k : ℤ) • (2 * Real.pi))) i
          (Function.update θ i (θ i + (k : ℤ) • (2 * Real.pi)) i + 2 * Real.pi) := by
      rw [Function.update_self, Function.update_idem]; congr 1
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]; ring
    rw [hupd, hf, ih]
  | pred k ih =>
    have hupd : Function.update θ i (θ i + (-k : ℤ) • (2 * Real.pi)) =
        Function.update (Function.update θ i (θ i + (-k - 1 : ℤ) • (2 * Real.pi))) i
          (Function.update θ i (θ i + (-k - 1 : ℤ) • (2 * Real.pi)) i + 2 * Real.pi) := by
      rw [Function.update_self, Function.update_idem]; congr 1
      simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
    rw [← ih, hupd, hf]

private lemma liftTorus_mkTorus {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f)
    (θ : Fin 3 → ℝ) : liftTorus f (mkTorus θ) = f θ := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hk : ∀ i : Fin 3, ∃ n : ℤ, invTorus (mkTorus θ) i = θ i + n • (2 * Real.pi) := by
    intro i
    have hq : ((invTorus (mkTorus θ) i : ℝ) : AddCircle (2 * Real.pi)) =
        (θ i : AddCircle (2 * Real.pi)) := by
      dsimp only [invTorus, mkTorus]; exact AddCircle.coe_equivIoc (y := mkTorus θ i)
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at hq
    rcases hq with ⟨n, hn⟩; exact ⟨n, by linarith⟩
  choose n hn using hk
  have hvec : invTorus (mkTorus θ) =
      let θ₀ := Function.update θ 0 (θ 0 + n 0 • (2 * Real.pi))
      let θ₁ := Function.update θ₀ 1 (θ₀ 1 + n 1 • (2 * Real.pi))
      Function.update θ₁ 2 (θ₁ 2 + n 2 • (2 * Real.pi)) := by
    ext i; fin_cases i <;> simp [hn]
  dsimp only [liftTorus]; rw [hvec]; dsimp only
  rw [periodic_add_zsmul_coord hf, periodic_add_zsmul_coord hf, periodic_add_zsmul_coord hf]

private noncomputable def torusRot (z : Torus3) (t : ℝ) : Torus3 :=
  z + fun _ : Fin 3 ↦ ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi))

private lemma torusRot_mkTorus (θ : Fin 3 → ℝ) (t : ℝ) :
    torusRot (mkTorus θ) t = mkTorus (fun i ↦ θ i + 2 * Real.pi * t) := by
  ext i; simp [torusRot, mkTorus, QuotientAddGroup.mk_add]

private theorem measurePreserving_torusAddConst (c : AddCircle (2 * Real.pi)) :
    MeasurePreserving (fun z : Torus3 ↦ z + fun _ : Fin 3 ↦ c) μTorus μTorus := by
  have h2pi : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hmp1 : MeasurePreserving (fun y : AddCircle (2 * Real.pi) ↦ y + c)
      μCircle2Pi μCircle2Pi := by
    dsimp only [μCircle2Pi]; exact measurePreserving_add_right volume c
  refine ⟨measurable_add_const _, ?_⟩
  change (Measure.pi fun _ : Fin 3 ↦ μCircle2Pi).map (fun z : Torus3 ↦ fun i ↦ z i + c) =
    Measure.pi fun _ : Fin 3 ↦ μCircle2Pi
  rw [Measure.pi_map_pi fun _ ↦ hmp1.measurable.aemeasurable]; congr 1; funext i; exact hmp1.map_eq

private theorem measurePreserving_torusRot :
    MeasurePreserving (fun p : Torus3 × ℝ ↦ torusRot p.1 p.2)
      (μTorus.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) μTorus := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hmk_meas : Measurable ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    (AddCircle.continuous_mk' (2 * Real.pi)).measurable
  have hmeas : Measurable (fun p : Torus3 × ℝ ↦ torusRot p.1 p.2) :=
    Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).add
      (hmk_meas.comp (measurable_const.mul measurable_snd))
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.prod_apply_symm (hmeas hs)]
  have hslice : ∀ t : ℝ, μTorus {z : Torus3 | torusRot z t ∈ s} = μTorus s := fun t ↦
    (measurePreserving_torusAddConst
      ((2 * Real.pi * t : ℝ) : AddCircle (2 * Real.pi))).measure_preimage hs.nullMeasurableSet
  change ∫⁻ t : ℝ, μTorus {z : Torus3 | torusRot z t ∈ s} ∂μI = μTorus s
  simp_rw [hslice]; rw [lintegral_const]; simp [μI, Real.volume_Ioc]

private noncomputable def modeProjTorus (d : ℤ) (g : Torus3 → ℂ) (z : Torus3) : ℂ :=
  fourierCoeffOn zero_lt_one (fun t ↦ g (torusRot z t)) d

private lemma modeProjTorus_mkTorus {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f)
    (d : ℤ) (θ : Fin 3 → ℝ) :
    modeProjTorus d (liftTorus f) (mkTorus θ) = modeProj d f θ := by
  rw [modeProj_eq_fourierCoeffOn]; dsimp only [modeProjTorus]
  congr 1 with t; rw [torusRot_mkTorus, liftTorus_mkTorus hf]

private lemma modeProjTorus_eq_liftTorus {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f)
    (d : ℤ) : modeProjTorus d (liftTorus f) = liftTorus (modeProj d f) := by
  ext z; obtain ⟨θ, rfl⟩ : ∃ θ : Fin 3 → ℝ, mkTorus θ = z := ⟨invTorus z, mkTorus_invTorus z⟩
  rw [modeProjTorus_mkTorus hf, liftTorus_mkTorus (modeProj_isTwoPiPeriodic3 hf d)]

private lemma modeProjTorus_torusRot {f : (Fin 3 → ℝ) → ℂ} (hf : IsTwoPiPeriodic3 f)
    (d : ℤ) (z : Torus3) (t : ℝ) :
    modeProjTorus d (liftTorus f) (torusRot z t) =
      modeProjTorus d (liftTorus f) z * Complex.exp (2 * Real.pi * Complex.I * d * t) := by
  obtain ⟨θ, rfl⟩ : ∃ θ : Fin 3 → ℝ, mkTorus θ = z := ⟨invTorus z, mkTorus_invTorus z⟩
  rw [torusRot_mkTorus, modeProjTorus_mkTorus hf, modeProjTorus_mkTorus hf]
  have h := modeProj_isHomogMode hf d (2 * Real.pi * t) θ
  rw [diagShift_apply] at h; rw [h, mul_comm]; congr 2; push_cast; ring

private lemma norm_sq_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h := congr_arg RCLike.re (MeasureTheory.L2.inner_def (𝕜 := ℂ) (hg.toLp g) (hg.toLp g))
  rw [← integral_re (L2.integrable_inner _ _)] at h; simp only [← norm_sq_eq_re_inner] at h; rw [h]
  refine integral_congr_ae ?_; filter_upwards [hg.coeFn_toLp] with x hx; rw [hx]

private lemma coeFn_sum_fourierLp (s : Finset ℤ) (c : ℤ → ℂ) :
    (↑(∑ d ∈ s, c d • fourierLp (T := (1 : ℝ)) 2 d) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[AddCircle.haarAddCircle] fun z ↦ ∑ d ∈ s, c d * fourier (T := (1 : ℝ)) d z := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • fourierLp (T := (1 : ℝ)) 2 a)
      (∑ d ∈ s', c d • fourierLp (T := (1 : ℝ)) 2 d),
      Lp.coeFn_smul (c a) (fourierLp (T := (1 : ℝ)) 2 a),
      coeFn_fourierLp (T := (1 : ℝ)) 2 a, ih] with z hadd hsmul hfour hih
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hfour, hih, smul_eq_mul, Finset.sum_insert ha]

private lemma fourierPartialSum_L2_error {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) (s : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖g t - ∑ d ∈ s, fourierCoeffOn zero_lt_one g d *
        Complex.exp (2 * Real.pi * Complex.I * d * t)‖ ^ 2) =
      (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) - ∑ d ∈ s, ‖fourierCoeffOn zero_lt_one g d‖ ^ 2 := by
  have h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let gL : AddCircle (1 : ℝ) → ℂ := AddCircle.liftIoc 1 0 g
  have hgL : MemLp gL 2 AddCircle.haarAddCircle :=
    (by simpa using hg :
      MemLp g 2 (volume.restrict (Set.Ioc 0 (0 + (1 : ℝ))))).memLp_liftIoc.haarAddCircle
  let φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) := hgL.toLp gL
  let c : ℤ → ℂ := fun d ↦ fourierCoeffOn zero_lt_one g d
  let P : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    ∑ d ∈ s, c d • fourierLp (T := (1 : ℝ)) 2 d
  have hinner : ∀ d : ℤ, ⟪fourierLp (T := (1 : ℝ)) 2 d, φ⟫_ℂ = c d := fun d ↦ by
    rw [← coe_fourierBasis, ← fourierBasis.repr_apply_apply, fourierBasis_repr,
      fourierCoeff_congr_ae hgL.coeFn_toLp]
    simpa [c, zero_add] using fourierCoeff_liftIoc_eq (T := (1 : ℝ)) (a := (0 : ℝ)) g d
  have horth := orthonormal_fourier (T := (1 : ℝ)) (hT := h1)
  have hPnorm : ‖P‖ ^ 2 = ∑ d ∈ s, ‖c d‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; dsimp only [P]; rw [sum_inner]
    have hterm : ∀ d ∈ s, ⟪c d • fourierLp (T := (1 : ℝ)) 2 d,
        ∑ d' ∈ s, c d' • fourierLp (T := (1 : ℝ)) 2 d'⟫_ℂ = (‖c d‖ ^ 2 : ℂ) := by
      intro d hd; rw [inner_sum, Finset.sum_eq_single d]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, horth.1 d]
        simp [RCLike.conj_mul, ← Complex.ofReal_pow]
      · intro d' _ hd'; rw [inner_smul_left, inner_smul_right, horth.2 hd'.symm]; simp
      · intro hnd; exact absurd hd hnd
    rw [Finset.sum_congr rfl hterm]; exact_mod_cast rfl
  have hinnerP : ⟪φ, P⟫_ℂ = ∑ d ∈ s, (‖c d‖ ^ 2 : ℂ) := by
    dsimp only [P]; rw [inner_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm, hinner d]; simp [RCLike.mul_conj, ← Complex.ofReal_pow]
  have hnormSub : ‖φ - P‖ ^ 2 = ‖φ‖ ^ 2 - ∑ d ∈ s, ‖c d‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hinnerP, hPnorm]
    have hre : RCLike.re (∑ d ∈ s, (‖c d‖ ^ 2 : ℂ)) = ∑ d ∈ s, ‖c d‖ ^ 2 := by norm_cast
    rw [hre]; ring
  have hφ_int : ‖φ‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 := by
    dsimp only [φ]; rw [norm_sq_toLp hgL]
    have hlift_int := AddCircle.integral_liftIoc_eq_intervalIntegral (T := (1 : ℝ)) (t := 0)
      (f := (fun y : ℂ ↦ ‖y‖ ^ 2) ∘ g)
    have hcomp : AddCircle.liftIoc (1 : ℝ) 0 ((fun y : ℂ ↦ ‖y‖ ^ 2) ∘ g) =
        fun z ↦ ‖gL z‖ ^ 2 := by ext z; rw [AddCircle.liftIoc_comp_apply]
    rw [hcomp, zero_add] at hlift_int; simpa [AddCircle.integral_haarAddCircle] using hlift_int
  have hsub_int : ‖φ - P‖ ^ 2 = ∫ t in (0 : ℝ)..1,
      ‖g t - ∑ d ∈ s, c d * Complex.exp (2 * Real.pi * Complex.I * d * t)‖ ^ 2 := by
    have h := congr_arg RCLike.re
      (@L2.inner_def (AddCircle (1 : ℝ)) ℂ ℂ _ _ _ _ _ (φ - P) (φ - P))
    rw [← integral_re (L2.integrable_inner (φ - P) (φ - P))] at h
    simp only [← norm_sq_eq_re_inner] at h; dsimp only [φ, P] at h ⊢; rw [h]
    rw [integral_congr_ae (by
      filter_upwards [Lp.coeFn_sub (hgL.toLp gL) (∑ d ∈ s, c d • fourierLp (T := (1 : ℝ)) 2 d),
        hgL.coeFn_toLp, coeFn_sum_fourierLp s c] with z hsub hzφ hzP
      rw [hsub, Pi.sub_apply, hzφ, hzP])]
    let diffFn : ℝ → ℂ := fun t ↦
      g t - ∑ d ∈ s, c d * Complex.exp (2 * Real.pi * Complex.I * d * t)
    have hlift_int := AddCircle.integral_liftIoc_eq_intervalIntegral (T := (1 : ℝ)) (t := 0)
      (f := (fun y : ℂ ↦ ‖y‖ ^ 2) ∘ diffFn)
    have hcomp : AddCircle.liftIoc (1 : ℝ) 0 ((fun y : ℂ ↦ ‖y‖ ^ 2) ∘ diffFn) =
        fun z ↦ ‖gL z - ∑ d ∈ s, c d * fourier (T := (1 : ℝ)) d z‖ ^ 2 := by
      ext z; rw [AddCircle.liftIoc_comp_apply]; congr 2
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        dsimp only [diffFn, gL]
        let y : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) : ℝ)
        change g y - ∑ d ∈ s, c d * Complex.exp (2 * Real.pi * Complex.I * d * y) =
          g y - ∑ d ∈ s, c d * fourier (T := (1 : ℝ)) d (x : AddCircle (1 : ℝ))
        congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_; congr 1
        rw [← (AddCircle.coe_equivIoc (a := (0 : ℝ)) (y := (x : AddCircle (1 : ℝ)))),
          fourier_coe_apply]
        congr 1; simp only [Complex.ofReal_one, div_one]; ring
    rw [hcomp, zero_add] at hlift_int
    simpa [AddCircle.integral_haarAddCircle, diffFn] using hlift_int
  rw [← hsub_int, ← hφ_int, hnormSub]

private lemma memLp_liftTorus_iff {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f) :
    MemLp (liftTorus f) 2 μTorus ↔ MemLp f 2 (volume.restrict cube2Pi3) :=
  ⟨fun hgT ↦ (funext (liftTorus_mkTorus hf_per) : liftTorus f ∘ mkTorus = f) ▸
    hgT.comp_measurePreserving measurePreserving_mkTorus,
   fun hf ↦ hf.comp_measurePreserving measurePreserving_invTorus⟩

/-- `diagShift t` preserves `L²((0, 2π]³)` membership for `2π`-periodic functions. -/
theorem memLp_diagShift_cube2Pi3 {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (t : ℝ) :
    MemLp (diagShift t f) 2 (volume.restrict cube2Pi3) := by
  rw [← memLp_liftTorus_iff (diagShift_isTwoPiPeriodic3 hf_per t)]
  have hgT : MemLp (liftTorus f) 2 μTorus := (memLp_liftTorus_iff hf_per).mpr hf_L2
  have hshift : liftTorus (diagShift t f) =
      liftTorus f ∘ fun z : Torus3 ↦ z + fun _ : Fin 3 ↦ (t : AddCircle (2 * Real.pi)) := by
    ext z; obtain ⟨θ, rfl⟩ : ∃ θ : Fin 3 → ℝ, mkTorus θ = z := ⟨invTorus z, mkTorus_invTorus z⟩
    have hmk : mkTorus θ + (fun _ : Fin 3 ↦ (t : AddCircle (2 * Real.pi))) =
        mkTorus (fun i ↦ θ i + t) := by ext i; simp [mkTorus, QuotientAddGroup.mk_add]
    simp only [Function.comp_apply, hmk, liftTorus_mkTorus hf_per,
      liftTorus_mkTorus (diagShift_isTwoPiPeriodic3 hf_per t), diagShift_apply]
  rw [hshift]
  exact hgT.comp_measurePreserving (measurePreserving_torusAddConst (t : AddCircle (2 * Real.pi)))

/-- `modeProj d` preserves `L²((0, 2π]³)` membership for `2π`-periodic functions. -/
theorem memLp_modeProj_cube2Pi3 {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (d : ℤ) :
    MemLp (modeProj d f) 2 (volume.restrict cube2Pi3) := by
  have hcomp : modeProjTorus d (liftTorus f) ∘ mkTorus = modeProj d f :=
    funext (modeProjTorus_mkTorus hf_per d)
  rw [← hcomp]; refine MemLp.comp_measurePreserving ?_ measurePreserving_mkTorus
  have hgT : MemLp (liftTorus f) 2 μTorus := (memLp_liftTorus_iff hf_per).mpr hf_L2
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hprobI : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hprod_L2 : MemLp (fun p : Torus3 × ℝ ↦ liftTorus f (torusRot p.1 p.2)) 2 (μTorus.prod μI) :=
    hgT.comp_measurePreserving measurePreserving_torusRot
  have hmeas_proj : AEStronglyMeasurable (modeProjTorus d (liftTorus f)) μTorus := by
    have hcont : Continuous (fun p : Torus3 × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * d * p.2)) := by fun_prop
    have heq : modeProjTorus d (liftTorus f) = fun z : Torus3 ↦ ∫ t : ℝ,
        Complex.exp (-2 * Real.pi * Complex.I * d * t) * liftTorus f (torusRot z t) ∂μI := by
      ext z; rw [modeProjTorus, fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul, fourier_coe_apply, smul_eq_mul,
        intervalIntegral.integral_of_le zero_le_one, μI]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_; congr 2; push_cast; ring
    rw [heq]
    exact (hcont.aestronglyMeasurable.mul hprod_L2.aestronglyMeasurable).integral_prod_right'
  have hsq_int : Integrable (fun p : Torus3 × ℝ ↦ ‖liftTorus f (torusRot p.1 p.2)‖ ^ 2)
      (μTorus.prod μI) :=
    (memLp_two_iff_integrable_sq_norm hprod_L2.aestronglyMeasurable).mp hprod_L2
  have hdom : ∀ᵐ z ∂μTorus,
      ‖modeProjTorus d (liftTorus f) z‖ ^ 2 ≤ ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ^ 2 ∂μI := by
    filter_upwards [hsq_int.prod_right_ae, hprod_L2.aestronglyMeasurable.prodMk_left] with z hz hm_s
    have hnorm_le :
        ‖modeProjTorus d (liftTorus f) z‖ ≤ ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ∂μI := by
      rw [modeProjTorus, fourierCoeffOn_eq_integral]
      simp only [sub_zero, div_one, one_smul, fourier_coe_apply, smul_eq_mul,
        intervalIntegral.integral_of_le zero_le_one]
      calc ‖∫ t in Set.Ioc (0 : ℝ) 1,
              Complex.exp (2 * Real.pi * Complex.I * ((-d : ℤ) : ℂ) * t / 1) *
                liftTorus f (torusRot z t)‖ ≤
            ∫ t in Set.Ioc (0 : ℝ) 1,
              ‖Complex.exp (2 * Real.pi * Complex.I * ((-d : ℤ) : ℂ) * t / 1) *
                liftTorus f (torusRot z t)‖ := norm_integral_le_integral_norm _
        _ = ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ∂μI := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_; rw [norm_mul]
          have harg : (2 * Real.pi * Complex.I * ((-d : ℤ) : ℂ) * t / 1 : ℂ) =
              ((2 * Real.pi * (-d : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    let m : ℝ := ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ∂μI
    have h1_int : Integrable (fun t : ℝ ↦ ‖liftTorus f (torusRot z t)‖) μI :=
      (((memLp_two_iff_integrable_sq_norm hm_s).mpr hz).integrable one_le_two).norm
    have hint_sub : Integrable
        (fun t : ℝ ↦ ‖liftTorus f (torusRot z t)‖ ^ 2 - 2 * m * ‖liftTorus f (torusRot z t)‖) μI :=
      hz.sub (h1_int.const_mul (2 * m))
    have hvar : 0 ≤ ∫ t : ℝ, (‖liftTorus f (torusRot z t)‖ ^ 2 -
        2 * m * ‖liftTorus f (torusRot z t)‖ + m ^ 2) ∂μI :=
      (integral_nonneg fun t ↦ sq_nonneg (‖liftTorus f (torusRot z t)‖ - m)).trans_eq
        (integral_congr_ae (ae_of_all _ fun t ↦ by ring))
    rw [integral_add hint_sub (integrable_const (m ^ 2)),
      integral_sub hz (h1_int.const_mul (2 * m)), integral_const_mul, integral_const] at hvar
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hvar
    have hm_sq : m ^ 2 ≤ ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ^ 2 ∂μI := by
      dsimp only [m] at hvar ⊢; linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hm_sq
  rw [memLp_two_iff_integrable_sq_norm hmeas_proj]
  refine Integrable.mono' hsq_int.integral_prod_left (hmeas_proj.norm.pow 2) (by
    filter_upwards [hdom] with z hz; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)

private lemma memLp_finset_sum_modes {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (s : Finset ℤ) {g : ℤ → α → ℂ} (hg : ∀ d ∈ s, MemLp (g d) 2 μ) :
    MemLp (fun x ↦ ∑ d ∈ s, g d x) 2 μ := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : α ↦ ∑ d ∈ (∅ : Finset ℤ), g d x) = 0 := by ext; simp
    rw [h0]; exact MemLp.zero
  | insert a s' ha ih =>
    have hrew : (fun x ↦ ∑ d ∈ insert a s', g d x) = g a + fun x ↦ ∑ d ∈ s', g d x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hrew]; exact (hg a (Finset.mem_insert_self a s')).add
      (ih fun d hd ↦ hg d (Finset.mem_insert_of_mem hd))

/-- `L²((0, 2π]³)` convergence of partial homogeneous mode sums `∑ d ∈ s, modeProj d f → f`. -/
theorem tendsto_integral_sq_sub_sum_modeProj {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    Tendsto (fun s : Finset ℤ ↦ ∫ θ in cube2Pi3, ‖f θ - ∑ d ∈ s, modeProj d f θ‖ ^ 2)
      Filter.atTop (nhds 0) := by
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hprobI : IsProbabilityMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hmp_rot : MeasurePreserving (fun p : Torus3 × ℝ ↦ torusRot p.1 p.2)
      (μTorus.prod μI) μTorus := measurePreserving_torusRot
  have hgT : MemLp (liftTorus f) 2 μTorus := (memLp_liftTorus_iff hf_per).mpr hf_L2
  have hprod_L2 : MemLp (fun p : Torus3 × ℝ ↦ liftTorus f (torusRot p.1 p.2)) 2 (μTorus.prod μI) :=
    hgT.comp_measurePreserving hmp_rot
  have hsq_int : Integrable (fun p : Torus3 × ℝ ↦ ‖liftTorus f (torusRot p.1 p.2)‖ ^ 2)
      (μTorus.prod μI) :=
    (memLp_two_iff_integrable_sq_norm hprod_L2.aestronglyMeasurable).mp hprod_L2
  let domFn : Torus3 → ℝ := fun z ↦ ∫ t : ℝ, ‖liftTorus f (torusRot z t)‖ ^ 2 ∂μI
  let errT : Finset ℤ → Torus3 → ℝ := fun s z ↦
    ∫ t : ℝ, ‖liftTorus f (torusRot z t) - ∑ d ∈ s, modeProjTorus d (liftTorus f) z *
      Complex.exp (2 * Real.pi * Complex.I * d * t)‖ ^ 2 ∂μI
  have hae_L2_slice :
      ∀ᵐ z ∂μTorus, MemLp (fun t : ℝ ↦ liftTorus f (torusRot z t)) 2 μI := by
    filter_upwards [hprod_L2.aestronglyMeasurable.prodMk_left, hsq_int.prod_right_ae] with z hm hs
    exact (memLp_two_iff_integrable_sq_norm hm).mpr hs
  have hae_bound : ∀ s : Finset ℤ, ∀ᵐ z ∂μTorus, ‖errT s z‖ ≤ domFn z := fun s ↦ by
    filter_upwards [hae_L2_slice] with z hz
    have herr_eq := fourierPartialSum_L2_error hz s
    rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ sq_nonneg _)]
    dsimp only [errT, domFn, modeProjTorus]
    simp only [intervalIntegral.integral_of_le zero_le_one] at herr_eq ⊢
    rw [herr_eq]; exact sub_le_self _ (Finset.sum_nonneg fun d _ ↦ sq_nonneg _)
  have hae_lim : ∀ᵐ z ∂μTorus, Tendsto (fun s : Finset ℤ ↦ errT s z) Filter.atTop (nhds 0) := by
    filter_upwards [hae_L2_slice] with z hz
    have hparseval := hasSum_sq_fourierCoeffOn zero_lt_one hz
    rw [HasSum, sub_zero, inv_one, one_smul] at hparseval
    have hsub' :=
      (tendsto_const_nhds (x := ∫ t in (0 : ℝ)..1, ‖liftTorus f (torusRot z t)‖ ^ 2)).sub
        hparseval
    rw [sub_self] at hsub'
    refine hsub'.congr fun s ↦ ?_
    have herr_eq := fourierPartialSum_L2_error hz s
    dsimp only [errT, modeProjTorus]
    simp only [intervalIntegral.integral_of_le zero_le_one] at herr_eq ⊢; exact herr_eq.symm
  have hae_meas : ∀ s : Finset ℤ, AEStronglyMeasurable (errT s) μTorus := fun s ↦ by
    have hproj_L2 : ∀ d : ℤ, MemLp (modeProjTorus d (liftTorus f)) 2 μTorus := fun d ↦ by
      rw [modeProjTorus_eq_liftTorus hf_per d,
        memLp_liftTorus_iff (modeProj_isTwoPiPeriodic3 hf_per d)]
      exact memLp_modeProj_cube2Pi3 hf_per hf_L2 d
    have hdiff_L2 : MemLp (fun p : Torus3 × ℝ ↦ liftTorus f (torusRot p.1 p.2) -
        ∑ d ∈ s, modeProjTorus d (liftTorus f) p.1 *
          Complex.exp (2 * Real.pi * Complex.I * d * p.2)) 2 (μTorus.prod μI) := by
      refine hprod_L2.sub (memLp_finset_sum_modes s fun d _ ↦ ?_)
      have h1 : MemLp (fun p : Torus3 × ℝ ↦ modeProjTorus d (liftTorus f) p.1) 2 (μTorus.prod μI) :=
        (hproj_L2 d).comp_measurePreserving (measurePreserving_fst (μ := μTorus) (ν := μI))
      have hcont : Continuous (fun p : Torus3 × ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * d * p.2)) := by fun_prop
      have haesm : AEStronglyMeasurable
          (fun p : Torus3 × ℝ ↦ modeProjTorus d (liftTorus f) p.1 *
            Complex.exp (2 * Real.pi * Complex.I * d * p.2)) (μTorus.prod μI) :=
        h1.aestronglyMeasurable.mul hcont.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm haesm]
      refine ((memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).mp h1).congr
        (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [norm_mul]
      have harg : (2 * Real.pi * Complex.I * d * p.2 : ℂ) =
          ((2 * Real.pi * (d : ℝ) * p.2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact ((memLp_two_iff_integrable_sq_norm
      hdiff_L2.aestronglyMeasurable).mp hdiff_L2).integral_prod_left.aestronglyMeasurable
  have htend_torus :
      Tendsto (fun s : Finset ℤ ↦ ∫ z : Torus3, errT s z ∂μTorus) Filter.atTop (nhds 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence domFn
      (Eventually.of_forall hae_meas) (Eventually.of_forall hae_bound) hsq_int.integral_prod_left
      hae_lim
  refine htend_torus.congr fun s ↦ ?_
  let diffT : Torus3 → ℂ := fun z ↦ liftTorus f z - ∑ d ∈ s, modeProjTorus d (liftTorus f) z
  have hdiffT_L2 : MemLp diffT 2 μTorus := by
    refine hgT.sub (memLp_finset_sum_modes s fun d _ ↦ ?_)
    rw [modeProjTorus_eq_liftTorus hf_per d,
      memLp_liftTorus_iff (modeProj_isTwoPiPeriodic3 hf_per d)]
    exact memLp_modeProj_cube2Pi3 hf_per hf_L2 d
  have hdiffT_sq_meas : AEStronglyMeasurable (fun z : Torus3 ↦ ‖diffT z‖ ^ 2) μTorus :=
    hdiffT_L2.aestronglyMeasurable.norm.pow 2
  have hmeas_map1 : AEStronglyMeasurable (fun z : Torus3 ↦ ‖diffT z‖ ^ 2)
      ((volume.restrict cube2Pi3).map mkTorus) := by
    rw [measurePreserving_mkTorus.map_eq]; exact hdiffT_sq_meas
  have hcube_eq : (∫ θ in cube2Pi3, ‖f θ - ∑ d ∈ s, modeProj d f θ‖ ^ 2) =
      ∫ z : Torus3, ‖diffT z‖ ^ 2 ∂μTorus := by
    calc _ = ∫ θ in cube2Pi3, ‖diffT (mkTorus θ)‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun θ ↦ by
            simp only [diffT, liftTorus_mkTorus hf_per, modeProjTorus_mkTorus hf_per])
      _ = ∫ z : Torus3, ‖diffT z‖ ^ 2 ∂((volume.restrict cube2Pi3).map mkTorus) :=
          (integral_map measurePreserving_mkTorus.measurable.aemeasurable hmeas_map1).symm
      _ = _ := by rw [measurePreserving_mkTorus.map_eq]
  have hmeas_map2 : AEStronglyMeasurable (fun z : Torus3 ↦ ‖diffT z‖ ^ 2)
      ((μTorus.prod μI).map fun p : Torus3 × ℝ ↦ torusRot p.1 p.2) := by
    rw [hmp_rot.map_eq]; exact hdiffT_sq_meas
  have hrot_int : ∫ z : Torus3, ‖diffT z‖ ^ 2 ∂μTorus =
      ∫ p : Torus3 × ℝ, ‖diffT (torusRot p.1 p.2)‖ ^ 2 ∂(μTorus.prod μI) := by
    calc _ = ∫ z : Torus3, ‖diffT z‖ ^ 2
            ∂((μTorus.prod μI).map fun p : Torus3 × ℝ ↦ torusRot p.1 p.2) := by
          rw [hmp_rot.map_eq]
      _ = _ := integral_map hmp_rot.measurable.aemeasurable hmeas_map2
  have hdiffT_rot_L2 := hdiffT_L2.comp_measurePreserving hmp_rot
  rw [hcube_eq, hrot_int, integral_prod (fun p : Torus3 × ℝ ↦ ‖diffT (torusRot p.1 p.2)‖ ^ 2)
    ((memLp_two_iff_integrable_sq_norm hdiffT_rot_L2.aestronglyMeasurable).mp hdiffT_rot_L2)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [errT, diffT]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  congr 3; refine Finset.sum_congr rfl fun d _ ↦ ?_
  exact (modeProjTorus_torusRot hf_per d z t).symm

private lemma sum_modeProj_toLp_eq {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (s : Finset ℤ)
    (hSL2 : MemLp (fun θ ↦ ∑ d ∈ s, modeProj d f θ) 2 (volume.restrict cube2Pi3)) :
    (∑ d ∈ s, (memLp_modeProj_cube2Pi3 hf_per hf_L2 d).toLp (modeProj d f)) =
      hSL2.toLp (fun θ ↦ ∑ d ∈ s, modeProj d f θ) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; ext1
    refine (Lp.coeFn_zero ℂ 2 (volume.restrict cube2Pi3)).trans ?_
    filter_upwards [MemLp.coeFn_toLp hSL2] with θ h0
    change (0 : ℂ) = (hSL2.toLp (fun θ ↦ ∑ d ∈ (∅ : Finset ℤ), modeProj d f θ)) θ; rw [h0]; simp
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    have hS' := memLp_finset_sum_modes s' fun d _ ↦ memLp_modeProj_cube2Pi3 hf_per hf_L2 d
    rw [ih hS']; ext1; refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_modeProj_cube2Pi3 hf_per hf_L2 a),
      MemLp.coeFn_toLp hS', MemLp.coeFn_toLp hSL2] with θ ha' hs' hsl'
    change ((memLp_modeProj_cube2Pi3 hf_per hf_L2 a).toLp (modeProj a f)) θ +
        (hS'.toLp (fun θ ↦ ∑ d ∈ s', modeProj d f θ)) θ =
      (hSL2.toLp (fun θ ↦ ∑ d ∈ insert a s', modeProj d f θ)) θ
    rw [ha', hs', hsl']; simp [Finset.sum_insert ha]

/-- Orthogonal decomposition in `CubeL2 = Lp ℂ 2 (volume.restrict cube2Pi3)`:
`f = ∑' d : ℤ, modeProj d f`. -/
theorem hasSum_modeProj_Lp {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    HasSum (fun d : ℤ ↦ (memLp_modeProj_cube2Pi3 hf_per hf_L2 d).toLp (modeProj d f))
      (hf_L2.toLp f) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun s : Finset ℤ ↦
      ‖(∑ d ∈ s, (memLp_modeProj_cube2Pi3 hf_per hf_L2 d).toLp (modeProj d f)) -
        hf_L2.toLp f‖ ^ 2) Filter.atTop (nhds 0) := by
    refine (tendsto_integral_sq_sub_sum_modeProj hf_per hf_L2).congr fun s ↦ ?_
    have hSL2 := memLp_finset_sum_modes s fun d _ ↦ memLp_modeProj_cube2Pi3 hf_per hf_L2 d
    rw [sum_modeProj_toLp_eq hf_per hf_L2 s hSL2, norm_sub_rev]
    have hdiff_L2 := hf_L2.sub hSL2
    have hdiff_toLp : hf_L2.toLp f - hSL2.toLp (fun θ ↦ ∑ d ∈ s, modeProj d f θ) =
        hdiff_L2.toLp (f - fun θ ↦ ∑ d ∈ s, modeProj d f θ) := by
      ext1; refine (Lp.coeFn_sub _ _).trans ?_
      filter_upwards [MemLp.coeFn_toLp hf_L2, MemLp.coeFn_toLp hSL2,
        MemLp.coeFn_toLp hdiff_L2] with θ h1 h2 h3
      change (hf_L2.toLp f) θ - (hSL2.toLp (fun θ ↦ ∑ d ∈ s, modeProj d f θ)) θ =
        (hdiff_L2.toLp (f - fun θ ↦ ∑ d ∈ s, modeProj d f θ)) θ
      rw [h1, h2, h3]; rfl
    rw [hdiff_toLp, norm_sq_toLp hdiff_L2]; rfl
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt; refine hsqrt.congr fun s ↦ Real.sqrt_sq (norm_nonneg _)

/-- Diagonalization of any `CubeL2`-continuous rotation-invariant sesquilinear form `B`:
`B(f, f) = ∑' d : ℤ, B(π_d f, π_d f)`. -/
theorem hasSum_sesquilinear_modeProj
    (B : ((Fin 3 → ℝ) → ℂ) → ((Fin 3 → ℝ) → ℂ) → ℂ)
    (BLp : CubeL2 → CubeL2 → ℂ)
    (hBLp_cont : Continuous fun p : CubeL2 × CubeL2 ↦ BLp p.1 p.2)
    (hB_eq : ∀ {u v : (Fin 3 → ℝ) → ℂ}
      (hu : MemLp u 2 (volume.restrict cube2Pi3)) (hv : MemLp v 2 (volume.restrict cube2Pi3)),
      B u v = BLp (hu.toLp u) (hv.toLp v))
    (hinv : ∀ t : ℝ, ∀ {u v : (Fin 3 → ℝ) → ℂ},
      IsTwoPiPeriodic3 u → IsTwoPiPeriodic3 v →
      MemLp u 2 (volume.restrict cube2Pi3) → MemLp v 2 (volume.restrict cube2Pi3) →
      B (diagShift t u) (diagShift t v) = B u v)
    (hadd_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_left : ∀ (c : ℂ) u v, B (c • u) v = c * B u v)
    (hadd_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_right : ∀ (c : ℂ) u v, B u (c • v) = star c * B u v)
    {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    HasSum (fun d : ℤ ↦ B (modeProj d f) (modeProj d f)) (B f f) := by
  have hsum := hasSum_modeProj_Lp hf_per hf_L2
  have hpair := hBLp_cont.continuousAt.tendsto.comp (hsum.prodMk_nhds hsum)
  rw [← hB_eq hf_L2 hf_L2] at hpair; rw [HasSum]
  refine hpair.congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  have hSL2 := memLp_finset_sum_modes s fun d _ ↦ memLp_modeProj_cube2Pi3 hf_per hf_L2 d
  rw [sum_modeProj_toLp_eq hf_per hf_L2 s hSL2, ← hB_eq hSL2 hSL2]
  have hS_eq : (fun θ ↦ ∑ d ∈ s, modeProj d f θ) = ∑ d ∈ s, modeProj d f := by ext θ; simp
  rw [hS_eq]
  have hbilin_left : ∀ (t : Finset ℤ) (v : (Fin 3 → ℝ) → ℂ),
      B (∑ d ∈ t, modeProj d f) v = ∑ d ∈ t, B (modeProj d f) v := fun t v ↦ by
    induction t using Finset.induction_on with
    | empty => have h0 := hsmul_left 0 0 v; simp at h0; simpa using h0
    | insert a t' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_left, ih]
  have hbilin_right : ∀ (u : (Fin 3 → ℝ) → ℂ) (t : Finset ℤ),
      B u (∑ d ∈ t, modeProj d f) = ∑ d ∈ t, B u (modeProj d f) := fun u t ↦ by
    induction t using Finset.induction_on with
    | empty => have h0 := hsmul_right 0 u 0; simp at h0; simpa using h0
    | insert a t' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd_right, ih]
  rw [hbilin_left]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hbilin_right, Finset.sum_eq_single d]
  · intro d' _ hdd'
    exact orthogonal_of_isHomogMode_ne hdd'.symm
      (modeProj_isHomogMode hf_per d) (modeProj_isHomogMode hf_per d') B
      (fun t ↦ hinv t (modeProj_isTwoPiPeriodic3 hf_per d) (modeProj_isTwoPiPeriodic3 hf_per d')
        (memLp_modeProj_cube2Pi3 hf_per hf_L2 d) (memLp_modeProj_cube2Pi3 hf_per hf_L2 d'))
      hsmul_left hsmul_right
  · intro hnd; exact absurd hd hnd

/-- `tsum` diagonalization `B(f, f) = ∑' d : ℤ, B(π_d f, π_d f)` for rotation-invariant
`CubeL2`-continuous sesquilinear forms `B`. -/
theorem sesquilinear_self_eq_tsum_modeProj
    (B : ((Fin 3 → ℝ) → ℂ) → ((Fin 3 → ℝ) → ℂ) → ℂ)
    (BLp : CubeL2 → CubeL2 → ℂ)
    (hBLp_cont : Continuous fun p : CubeL2 × CubeL2 ↦ BLp p.1 p.2)
    (hB_eq : ∀ {u v : (Fin 3 → ℝ) → ℂ}
      (hu : MemLp u 2 (volume.restrict cube2Pi3)) (hv : MemLp v 2 (volume.restrict cube2Pi3)),
      B u v = BLp (hu.toLp u) (hv.toLp v))
    (hinv : ∀ t : ℝ, ∀ {u v : (Fin 3 → ℝ) → ℂ},
      IsTwoPiPeriodic3 u → IsTwoPiPeriodic3 v →
      MemLp u 2 (volume.restrict cube2Pi3) → MemLp v 2 (volume.restrict cube2Pi3) →
      B (diagShift t u) (diagShift t v) = B u v)
    (hadd_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_left : ∀ (c : ℂ) u v, B (c • u) v = c * B u v)
    (hadd_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_right : ∀ (c : ℂ) u v, B u (c • v) = star c * B u v)
    {f : (Fin 3 → ℝ) → ℂ} (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    B f f = ∑' d : ℤ, B (modeProj d f) (modeProj d f) :=
  (hasSum_sesquilinear_modeProj B BLp hBLp_cont hB_eq hinv hadd_left hsmul_left
    hadd_right hsmul_right hf_per hf_L2).tsum_eq.symm

/-- Reduction of positive semi-definiteness of `B` on `V_ε` to the homogeneous subspaces
`X_{d, ε}` for even `d : ℤ` (since `π_d f = 0` for odd `d` when `f` is antipodal). -/
theorem sesquilinear_self_re_nonneg_of_even_localizedHomogMode
    (B : ((Fin 3 → ℝ) → ℂ) → ((Fin 3 → ℝ) → ℂ) → ℂ)
    (BLp : CubeL2 → CubeL2 → ℂ)
    (hBLp_cont : Continuous fun p : CubeL2 × CubeL2 ↦ BLp p.1 p.2)
    (hB_eq : ∀ {u v : (Fin 3 → ℝ) → ℂ}
      (hu : MemLp u 2 (volume.restrict cube2Pi3)) (hv : MemLp v 2 (volume.restrict cube2Pi3)),
      B u v = BLp (hu.toLp u) (hv.toLp v))
    (hinv : ∀ t : ℝ, ∀ {u v : (Fin 3 → ℝ) → ℂ},
      IsTwoPiPeriodic3 u → IsTwoPiPeriodic3 v →
      MemLp u 2 (volume.restrict cube2Pi3) → MemLp v 2 (volume.restrict cube2Pi3) →
      B (diagShift t u) (diagShift t v) = B u v)
    (hadd_left : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_left : ∀ (c : ℂ) u v, B (c • u) v = c * B u v)
    (hadd_right : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_right : ∀ (c : ℂ) u v, B u (c • v) = star c * B u v)
    {ε : ℝ}
    (hpos : ∀ d : ℤ, Even d → ∀ g : (Fin 3 → ℝ) → ℂ,
      IsLocalizedHomogMode d ε g → MemLp g 2 (volume.restrict cube2Pi3) → 0 ≤ (B g g).re)
    {f : (Fin 3 → ℝ) → ℂ}
    (hf_per : IsTwoPiPeriodic3 f) (hf_anti : IsAntipodal3 f) (hf_loc : IsLocalized3 ε f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) :
    0 ≤ (B f f).re := by
  have hre := Complex.reCLM.hasSum (hasSum_sesquilinear_modeProj B BLp hBLp_cont hB_eq hinv
    hadd_left hsmul_left hadd_right hsmul_right hf_per hf_L2)
  change 0 ≤ Complex.reCLM (B f f)
  rw [← hre.tsum_eq]; refine tsum_nonneg fun d ↦ ?_
  by_cases hd : Even d
  · exact hpos d hd (modeProj d f) (modeProj_isLocalizedHomogMode hf_per hf_anti hf_loc d)
      (memLp_modeProj_cube2Pi3 hf_per hf_L2 d)
  · rw [modeProj_eq_zero_of_odd hf_anti hd]
    have h0 := hsmul_left 0 0 0; simp at h0; simp [h0]

end Papers.arxiv_2304_02345
