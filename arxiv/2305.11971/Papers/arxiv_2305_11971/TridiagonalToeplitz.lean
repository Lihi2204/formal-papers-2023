module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Manrique-Mirón, "Condition Number of
   Random Tridiagonal Toeplitz Matrix", arXiv:2305.11971, https://arxiv.org/abs/2305.11971.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.PositiveConditionNumber
public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.Matrix.EigenMultiplicity
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Tridiagonal Toeplitz Matrices: Spectrum, Singular Values, and Condition Number

Formalizes the deterministic spectral, singular-value, normality, and condition-number theory
from Sections 1–2 of Paulo Manrique-Mirón, *"Condition Number of Random Tridiagonal Toeplitz
Matrix"* (`arXiv:2305.11971`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11971

open scoped Matrix.Norms.L2Operator

/-! ### 1. Tridiagonal and Symmetric Tridiagonal Toeplitz Matrices -/

/-- `n × n` tridiagonal Toeplitz matrix with diagonal `δ`, superdiagonal `τ`, subdiagonal `σ`,
implemented via canonical `Matrix.bandedToeplitz` (`PaperLib.Analysis.Toeplitz.Basic`). -/
public abbrev tridiagToeplitz (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.bandedToeplitz n 1 (fun _ ↦ σ) δ (fun _ ↦ τ)

/-- Definitional expansion of `tridiagToeplitz`. -/
theorem tridiagToeplitz_def (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) :
    tridiagToeplitz n δ τ σ = Matrix.bandedToeplitz n 1 (fun _ ↦ σ) δ (fun _ ↦ τ) := rfl

/-- Entrywise formula for `tridiagToeplitz`. -/
theorem tridiagToeplitz_apply (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) (i j : Fin n) :
    tridiagToeplitz n δ τ σ i j =
      if (i : ℤ) - j = 0 then δ else if (i : ℤ) - j = -1 then τ
      else if (i : ℤ) - j = 1 then σ else 0 := by
  rw [tridiagToeplitz_def]
  rcases Nat.lt_trichotomy i.1 j.1 with hij | hij | hij
  · by_cases h1 : j.1 - i.1 ≤ 1
    · rw [Matrix.bandedToeplitz_apply_upper _ _ _ hij h1]
      split_ifs <;> first | rfl | omega
    · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inl (by omega))]
      split_ifs <;> first | rfl | omega
  · rw [Fin.ext hij, Matrix.bandedToeplitz_apply_self]; simp
  · by_cases h1 : i.1 - j.1 ≤ 1
    · rw [Matrix.bandedToeplitz_apply_lower _ _ _ hij h1]
      split_ifs <;> first | rfl | omega
    · rw [Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by omega))]
      split_ifs <;> first | rfl | omega

/-- Every `tridiagToeplitz` matrix is tridiagonal. -/
theorem isTridiagonal_tridiagToeplitz (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) :
    (tridiagToeplitz n δ τ σ).IsTridiagonal := by
  rw [Matrix.isTridiagonal_iff]; intro i j hij
  exact Matrix.bandedToeplitz_apply_of_dist_gt _ _ _ (by omega)

/-- `tridiagToeplitz n δ τ σ` equals the bandwidth-`1` `Matrix.bandedToeplitz` matrix. -/
theorem tridiagToeplitz_eq_bandedToeplitz (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) :
    tridiagToeplitz n δ τ σ = Matrix.bandedToeplitz n 1 (fun _ ↦ σ) δ (fun _ ↦ τ) := rfl

private lemma tridiagToeplitz_transpose (n : ℕ) {R : Type*} [Zero R] (δ τ σ : R) :
    (tridiagToeplitz n δ τ σ).transpose = tridiagToeplitz n δ σ τ :=
  Matrix.bandedToeplitz_transpose (fun _ ↦ σ) δ (fun _ ↦ τ)

private lemma tridiagToeplitz_conjTranspose (n : ℕ) {R : Type*} [AddMonoid R] [StarAddMonoid R]
    (δ τ σ : R) :
    (tridiagToeplitz n δ τ σ).conjTranspose = tridiagToeplitz n (star δ) (star σ) (star τ) := by
  ext i j; simp only [Matrix.conjTranspose_apply, tridiagToeplitz_apply]
  split_ifs <;> simp <;> omega

/-- `n × n` symmetric tridiagonal Toeplitz matrix with main diagonal `δ` and off-diagonal `τ`. -/
public abbrev symmTridiagToeplitz (n : ℕ) {R : Type*} [Zero R] (δ τ : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.bandedToeplitz n 1 (fun _ ↦ τ) δ (fun _ ↦ τ)

/-- Definitional expansion of `symmTridiagToeplitz`. -/
theorem symmTridiagToeplitz_def (n : ℕ) {R : Type*} [Zero R] (δ τ : R) :
    symmTridiagToeplitz n δ τ = tridiagToeplitz n δ τ τ := rfl

/-- Entrywise formula for `symmTridiagToeplitz`. -/
theorem symmTridiagToeplitz_apply (n : ℕ) {R : Type*} [Zero R] (δ τ : R) (i j : Fin n) :
    symmTridiagToeplitz n δ τ i j =
      if (i : ℤ) - j = 0 then δ else if (i : ℤ) - j = -1 then τ
      else if (i : ℤ) - j = 1 then τ else 0 :=
  tridiagToeplitz_apply n δ τ τ i j

/-- `symmTridiagToeplitz` is symmetric. -/
theorem isSymm_symmTridiagToeplitz (n : ℕ) {R : Type*} [Zero R] (δ τ : R) :
    (symmTridiagToeplitz n δ τ).IsSymm :=
  Matrix.isSymm_bandedToeplitz_of_eq (fun _ ↦ τ) δ

/-- `symmTridiagToeplitz` with real parameters is Hermitian over `ℂ`. -/
theorem isHermitian_symmTridiagToeplitz_ofReal (n : ℕ) (x y : ℝ) :
    (symmTridiagToeplitz n (x : ℂ) (y : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, symmTridiagToeplitz_def, tridiagToeplitz_conjTranspose]; simp

/-! ### 2. Singular Values and Euclidean Condition Number -/

/-- Largest singular value `σ_max(A)` of a square complex matrix. -/
public abbrev maxSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  A.toEuclideanLin.maxSingularValue

/-- Definitional expansion of `maxSingularValue`. -/
theorem maxSingularValue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    maxSingularValue A = A.toEuclideanLin.singularValues 0 :=
  LinearMap.maxSingularValue_def A.toEuclideanLin

/-- `maxSingularValue A` equals the Euclidean operator norm `‖A‖`. -/
theorem maxSingularValue_eq_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    maxSingularValue A = ‖A‖ := by
  rw [maxSingularValue_def, ← Matrix.l2_opNorm_eq_singularValues_zero]

/-- Smallest singular value `σ_min(A)` of a square complex matrix. -/
public abbrev minSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Matrix.minSingularValue A

/-- Definitional expansion of `minSingularValue`. -/
theorem minSingularValue_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    minSingularValue A = Matrix.minSingularValue A := rfl

/-- Euclidean condition number `κ(A) = ‖A‖ * ‖A⁻¹‖` (canonical `Matrix.l2CondNumber`). -/
public abbrev condNumber {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Matrix.l2CondNumber A

/-- `maxSingularValue` is nonnegative. -/
theorem maxSingularValue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ maxSingularValue A :=
  LinearMap.maxSingularValue_nonneg A.toEuclideanLin

/-- `minSingularValue` is nonnegative. -/
theorem minSingularValue_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ minSingularValue A :=
  Matrix.minSingularValue_nonneg A

/-- `condNumber` is nonnegative. -/
theorem condNumber_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ condNumber A :=
  Matrix.l2CondNumber_nonneg A

/-- `minSingularValue A ≤ maxSingularValue A`. -/
theorem minSingularValue_le_maxSingularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    minSingularValue A ≤ maxSingularValue A := by
  rw [minSingularValue_def, maxSingularValue_def, Matrix.minSingularValue_def]
  exact A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)

private lemma injective_toEuclideanLin_iff_isUnit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Function.Injective A.toEuclideanLin ↔ IsUnit A := by
  refine ⟨fun hinj ↦ ?_, fun hA x y hxy ↦ ?_⟩
  · have hu : IsUnit (A.toEuclideanLin :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :=
      (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr hinj)
    have hclm : (Matrix.toEuclideanCLM (𝕜 := ℂ) A :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = A.toEuclideanLin := by
      ext x i
      exact congr_arg (fun y : EuclideanSpace ℂ (Fin n) ↦ y.ofLp i)
        (Matrix.toEuclideanCLM_apply A x)
    have hdet_clm : LinearMap.det (Matrix.toEuclideanCLM (𝕜 := ℂ) A :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) = A.det :=
      Matrix.det_toEuclideanCLM A
    have hdet_ne : A.det ≠ 0 := by
      rw [← hdet_clm, hclm]; exact isUnit_iff_ne_zero.mp (hu.map LinearMap.det)
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  · have hdet : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA)
    exact (Matrix.toEuclideanCLE A hdet).injective
      (by simpa [Matrix.toEuclideanCLE_apply] using hxy)

/-- For `0 < n`, `0 < minSingularValue A` holds if and only if `A` is invertible. -/
theorem minSingularValue_pos_iff_isUnit {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 < minSingularValue A ↔ IsUnit A := by
  rw [minSingularValue_def, Matrix.minSingularValue_pos_iff, and_iff_right ⟨⟨0, hn⟩⟩,
    injective_toEuclideanLin_iff_isUnit]

/-- Singular-value formula `κ(A) = σ_max(A) / σ_min(A)` for `condNumber`. -/
theorem condNumber_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    condNumber A = maxSingularValue A / minSingularValue A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Matrix.ext fun i _ ↦ i.elim0
    have hnorm : ‖A‖ = 0 := by rw [hA0, norm_zero]
    rw [condNumber, Matrix.l2CondNumber_def, hnorm, zero_mul, maxSingularValue_eq_opNorm, hnorm,
      minSingularValue, Matrix.minSingularValue_of_isEmpty, zero_div]
  · have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    by_cases hA : IsUnit A
    · rw [condNumber, Matrix.l2CondNumber_eq_div_singularValues hA, maxSingularValue_def,
        minSingularValue_def, Matrix.minSingularValue_def, Fintype.card_fin]
    · have hnot_det : ¬ IsUnit A.det := mt (Matrix.isUnit_iff_isUnit_det A).mpr hA
      have hdet0 : A.det = 0 := by_contra fun hne ↦ hnot_det (Ne.isUnit hne)
      have hmin0 : minSingularValue A = 0 := le_antisymm
        (not_lt.mp ((minSingularValue_pos_iff_isUnit hn A).not.mpr hA)) (minSingularValue_nonneg A)
      rw [condNumber, Matrix.l2CondNumber_eq_zero_of_det_eq_zero hdet0, hmin0, div_zero]

/-! ### 3. Eigenvalues and Characteristic Polynomial -/

/-- The `j`-th eigenvalue `δ + 2 √(τ σ) cos(π (j + 1) / (n + 1))` of `tridiagToeplitz n δ τ σ`. -/
@[expose] def tridiagEigenvalue (n : ℕ) (δ τ σ : ℂ) (j : Fin n) : ℂ :=
  δ + 2 * Complex.sqrt (τ * σ) * Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ))

/-- Definitional expansion of `tridiagEigenvalue`. -/
theorem tridiagEigenvalue_def (n : ℕ) (δ τ σ : ℂ) (j : Fin n) :
    tridiagEigenvalue n δ τ σ j =
      δ + 2 * Complex.sqrt (τ * σ) * Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) := rfl

private lemma sum_ite_val_eq {n : ℕ} (m : ℕ) (f : Fin n → ℂ) :
    (∑ l : Fin n, if l.1 = m then f l else 0) = if h : m < n then f ⟨m, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨m, h⟩ (Finset.mem_univ _)]
    · simp
    · intro l _ hl; exact ite_eq_right_iff.mpr fun hv ↦ absurd (Fin.ext hv) hl
  · exact Finset.sum_eq_zero fun l _ ↦ ite_eq_right_iff.mpr fun hv ↦ absurd (hv ▸ l.isLt) h

private lemma tridiag_row_sum {n : ℕ} (δ τ σ : ℂ) (f : Fin n → ℂ) (i : Fin n) :
    (∑ l : Fin n, tridiagToeplitz n δ τ σ i l * f l) =
      δ * f i + (if h : i.1 + 1 < n then τ * f ⟨i.1 + 1, h⟩ else 0) +
      (if h : 0 < i.1 then σ * f ⟨i.1 - 1, by omega⟩ else 0) := by
  have hentry : ∀ l : Fin n, tridiagToeplitz n δ τ σ i l * f l =
      (if l = i then δ * f i else 0) + (if l.1 = i.1 + 1 then τ * f l else 0) +
      (if l.1 = i.1 - 1 ∧ 0 < i.1 then σ * f l else 0) := by
    intro l; simp only [tridiagToeplitz_apply]
    by_cases hl : l = i
    · subst hl; split_ifs <;> first | omega | ring
    · have := l.isLt; have := i.isLt; have hne : l.1 ≠ i.1 := Fin.val_ne_of_ne hl
      split_ifs <;> first | omega | ring
  have hlo : (∑ l : Fin n, if l.1 = i.1 - 1 ∧ 0 < i.1 then σ * f l else 0) =
      if h : 0 < i.1 then σ * f ⟨i.1 - 1, by omega⟩ else 0 := by
    by_cases hi : 0 < i.1
    · simp only [hi, and_true, ↓reduceDIte]
      rw [sum_ite_val_eq (i.1 - 1) (fun l ↦ σ * f l)]; simp [show i.1 - 1 < n by omega]
    · simp [hi]
  simp_rw [hentry, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i (fun _ ↦ δ * f i),
    sum_ite_val_eq (i.1 + 1) (fun l ↦ τ * f l), hlo]
  simp only [Finset.mem_univ, ↓reduceIte]

private lemma sin_int_mul_pi_sub_half {n : ℕ} (m : ℤ)
    (hsin : Real.sin ((m : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) / 2) ≠ 0) :
    let γ := (m : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ)
    ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * γ) = if Even m then -1 else 0 := by
  intro γ; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have harg : ((n : ℝ) + 1 / 2) * γ = (m : ℝ) * Real.pi - γ / 2 := by
    dsimp [γ]; field_simp; push_cast; ring
  have hterm : ∀ k ∈ Finset.range n, 2 * Real.sin (γ / 2) * Real.cos (((k + 1 : ℕ) : ℝ) * γ) =
      Real.sin (((k + 1 : ℕ) : ℝ) * γ + γ / 2) - Real.sin ((k : ℝ) * γ + γ / 2) := fun k _ ↦ by
    rw [show (k : ℝ) * γ + γ / 2 = ((k + 1 : ℕ) : ℝ) * γ - γ / 2 by push_cast; ring,
      Real.sin_add, Real.sin_sub]; ring
  have htel : 2 * Real.sin (γ / 2) * ∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * γ) =
      Real.sin (((n : ℝ) + 1 / 2) * γ) - Real.sin (γ / 2) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm,
      Finset.sum_range_sub (fun k ↦ Real.sin ((k : ℝ) * γ + γ / 2))]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [show (n : ℝ) * γ + γ / 2 = ((n : ℝ) + 1 / 2) * γ by ring]
  have h2sin : 2 * Real.sin (γ / 2) ≠ 0 := mul_ne_zero two_ne_zero hsin
  split_ifs with hev
  · obtain ⟨q, hq⟩ := hev
    have hsin_eq : Real.sin (((n : ℝ) + 1 / 2) * γ) = -Real.sin (γ / 2) := by
      rw [harg, hq]; push_cast
      rw [show (q + q : ℝ) * Real.pi - γ / 2 = -(γ / 2) + (q : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    exact mul_left_cancel₀ h2sin (by linarith)
  · obtain ⟨q, hq⟩ := Int.not_even_iff_odd.mp hev
    have hsin_eq : Real.sin (((n : ℝ) + 1 / 2) * γ) = Real.sin (γ / 2) := by
      rw [harg, hq]; push_cast
      rw [show ((2 * q + 1 : ℝ)) * Real.pi - γ / 2 =
        (Real.pi - γ / 2) + (q : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
    rw [hsin_eq, sub_self, mul_eq_zero] at htel; exact htel.resolve_left h2sin

private lemma sine_mode_orthogonal {n : ℕ} {j j' : Fin n} (hjj : j ≠ j') :
    ∑ k : Fin n,
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ))) *
      Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j'.1 + 1 : ℝ) / (n + 1 : ℝ))) = 0 := by
  let θ₁ := Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ)
  let θ₂ := Real.pi * (j'.1 + 1 : ℝ) / (n + 1 : ℝ)
  have hprod : ∀ k : Fin n,
      2 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ₁) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ₂)) =
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * (θ₁ - θ₂)) -
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * (θ₁ + θ₂)) := fun k ↦ by
    rw [show ((k.1 + 1 : ℕ) : ℝ) * (θ₁ - θ₂) =
        ((k.1 + 1 : ℕ) : ℝ) * θ₁ - ((k.1 + 1 : ℕ) : ℝ) * θ₂ by ring,
      show ((k.1 + 1 : ℕ) : ℝ) * (θ₁ + θ₂) =
        ((k.1 + 1 : ℕ) : ℝ) * θ₁ + ((k.1 + 1 : ℕ) : ℝ) * θ₂ by ring,
      Real.cos_sub, Real.cos_add]; ring
  have hdouble :
      2 * ∑ k : Fin n, Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ₁) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ₂) =
        (∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * (θ₁ - θ₂))) -
        (∑ k ∈ Finset.range n, Real.cos (((k + 1 : ℕ) : ℝ) * (θ₁ + θ₂))) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun k _ ↦ hprod k), Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (((k + 1 : ℕ) : ℝ) * (θ₁ - θ₂))) n,
      Fin.sum_univ_eq_sum_range (fun k ↦ Real.cos (((k + 1 : ℕ) : ℝ) * (θ₁ + θ₂))) n]
  let m₁ : ℤ := (j.1 : ℤ) - j'.1; let m₂ : ℤ := (j.1 : ℤ) + j'.1 + 2
  have hj := j.isLt; have hj' := j'.isLt; have hne_val := Fin.val_ne_of_ne hjj
  have hsin_ne : ∀ m : ℤ, m ≠ 0 → -(2 * ((n : ℤ) + 1)) < m → m < 2 * ((n : ℤ) + 1) →
      Real.sin ((m : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) / 2) ≠ 0 := by
    intro m hm0 hmlo hmhi h0; obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp h0
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq_eq : (q : ℝ) * (2 * ((n + 1 : ℕ) : ℝ)) = (m : ℝ) := by
      have hmul := congrArg (· * (2 * ((n + 1 : ℕ) : ℝ))) hq; field_simp at hmul; linarith
    have hdvd : (2 * ((n : ℤ) + 1)) ∣ m := ⟨q, by
      have h' : q * (2 * ((n : ℤ) + 1)) = m := by exact_mod_cast hq_eq
      linarith⟩
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have := Int.le_of_dvd (by omega : 0 < -m) (dvd_neg.mpr hdvd); omega
    · exact hm0 rfl
    · have := Int.le_of_dvd hm_pos hdvd; omega
  have hγ₁ : θ₁ - θ₂ = (m₁ : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    dsimp [θ₁, θ₂, m₁]; push_cast; ring
  have hγ₂ : θ₁ + θ₂ = (m₂ : ℝ) * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    dsimp [θ₁, θ₂, m₂]; push_cast; ring
  rw [hγ₁, sin_int_mul_pi_sub_half m₁ (hsin_ne m₁ (by omega) (by omega) (by omega)),
    hγ₂, sin_int_mul_pi_sub_half m₂ (hsin_ne m₂ (by omega) (by omega) (by omega))] at hdouble
  have hev_iff : Even m₁ ↔ Even m₂ := by
    have hev_diff : Even (m₂ - m₁) := ⟨(j'.1 : ℤ) + 1, by dsimp [m₁, m₂]; ring⟩
    exact ⟨fun h1 ↦ by simpa using h1.add hev_diff, fun h2 ↦ by simpa using h2.sub hev_diff⟩
  by_cases h1 : Even m₁ <;> simp [h1, hev_iff.mp, mt hev_iff.mpr] at hdouble ⊢ <;> linarith

private lemma tridiag_eigenvector_mulVec {n : ℕ} (δ τ σ : ℂ) (hτ : τ ≠ 0) (j : Fin n) :
    let s := Complex.sqrt (τ * σ); let r := s / τ
    let v : Fin n → ℂ := fun k ↦
      r ^ k.1 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ))) : ℂ)
    Matrix.mulVec (tridiagToeplitz n δ τ σ) v = tridiagEigenvalue n δ τ σ j • v := by
  intro s r v; have hτr : τ * r = s := mul_div_cancel₀ s hτ
  have hσr : σ = s * r := mul_left_cancel₀ hτ (by
    calc τ * σ = s ^ 2 := (Complex.sq_sqrt (τ * σ)).symm
      _ = s * (τ * r) := by rw [hτr]; ring
      _ = τ * (s * r) := by ring)
  ext k
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.smul_apply, smul_eq_mul]
  rw [tridiag_row_sum]; let θ := Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ)
  have hup_term : (if h : k.1 + 1 < n then τ * v ⟨k.1 + 1, h⟩ else 0) =
      s * r ^ k.1 * (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ) := by
    split_ifs with h
    · dsimp [v, θ]; rw [pow_succ]
      calc τ * (r ^ k.1 * r * (Real.sin (((k.1 + 1 + 1 : ℕ) : ℝ) * θ) : ℂ))
        _ = (τ * r) * r ^ k.1 * (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ) := by ring
        _ = s * r ^ k.1 * (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ) := by rw [hτr]
    · have harg : ((k.1 + 2 : ℕ) : ℝ) * θ = ((j.1 + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [θ]; have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hk2 : ((k.1 + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast by omega
        rw [hk2]; field_simp; push_cast; ring
      rw [harg, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  have hlo_term : (if h : 0 < k.1 then σ * v ⟨k.1 - 1, by omega⟩ else 0) =
      s * r ^ k.1 * (Real.sin ((k.1 : ℝ) * θ) : ℂ) := by
    split_ifs with h
    · dsimp [v, θ]; have hk1 : k.1 - 1 + 1 = k.1 := Nat.sub_add_cancel h
      have hpow : r ^ k.1 = r * r ^ (k.1 - 1) := by conv_lhs => rw [← hk1, pow_succ']
      rw [hk1, hσr, hpow]; ring
    · have hk0 : k.1 = 0 := by omega
      simp [hk0]
  rw [hup_term, hlo_term]
  have htrig : (Real.sin ((k.1 : ℝ) * θ) : ℂ) + (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ) =
      2 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) : ℂ) * (Real.cos θ : ℂ) := by
    exact_mod_cast (by
      rw [show (k.1 : ℝ) * θ = ((k.1 + 1 : ℕ) : ℝ) * θ - θ by push_cast; ring,
        show ((k.1 + 2 : ℕ) : ℝ) * θ = ((k.1 + 1 : ℕ) : ℝ) * θ + θ by push_cast; ring,
        Real.sin_sub, Real.sin_add]; ring)
  dsimp [v, tridiagEigenvalue, s, θ]
  calc δ * (r ^ k.1 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) : ℂ)) +
      s * r ^ k.1 * (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ) +
      s * r ^ k.1 * (Real.sin ((k.1 : ℝ) * θ) : ℂ)
    _ = r ^ k.1 * (δ * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) : ℂ) +
          s * ((Real.sin ((k.1 : ℝ) * θ) : ℂ) +
            (Real.sin (((k.1 + 2 : ℕ) : ℝ) * θ) : ℂ))) := by ring
    _ = (δ + 2 * s * (Real.cos θ : ℂ)) *
          (r ^ k.1 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * θ) : ℂ)) := by rw [htrig]; ring

private lemma tridiag_eigenvectors_linearIndependent {n : ℕ} (r : ℂ) (hr : r ≠ 0) :
    LinearIndependent ℂ (fun (j : Fin n) (k : Fin n) ↦
      r ^ k.1 *
        (Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ))) : ℂ)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  let w : Fin n → Fin n → ℝ := fun j k ↦
    Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j.1 + 1 : ℝ) / (n + 1 : ℝ)))
  have hw_complex : ∀ k : Fin n, ∑ j : Fin n, c j * (w j k : ℂ) = 0 := by
    intro k; have hck := congr_fun hc k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hck
    have hfactor : r ^ k.1 * ∑ j : Fin n, c j * (w j k : ℂ) = 0 := by
      rw [Finset.mul_sum]
      exact Eq.trans (Finset.sum_congr rfl fun j _ ↦ by dsimp [w]; ring) hck
    exact (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero k.1 hr)
  have hw_real : ∀ (a : Fin n → ℝ), (∀ k : Fin n, ∑ j : Fin n, a j * w j k = 0) →
      ∀ j : Fin n, a j = 0 := by
    intro a ha j₀
    have hsum0 : ∑ k : Fin n, (∑ j : Fin n, a j * w j k) * w j₀ k = 0 := by simp [ha]
    simp only [Finset.sum_mul] at hsum0; rw [Finset.sum_comm] at hsum0
    rw [Finset.sum_eq_single j₀ (fun j _ hjj ↦ by
      simp only [mul_assoc, ← Finset.mul_sum]; dsimp only [w]
      rw [sine_mode_orthogonal hjj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)] at hsum0
    have hnorm_pos : 0 < ∑ k : Fin n, w j₀ k * w j₀ k := by
      refine Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (w j₀ k))
        ⟨⟨0, j₀.pos⟩, Finset.mem_univ _, mul_self_pos.mpr (ne_of_gt ?_)⟩
      dsimp [w]; norm_num; refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      have hjlt : (j₀.1 + 1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_lt_succ j₀.isLt
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc Real.pi * (j₀.1 + 1 : ℝ) / (n + 1 : ℝ)
        _ < Real.pi * (n + 1 : ℝ) / (n + 1 : ℝ) :=
            div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hjlt Real.pi_pos) hn1
        _ = Real.pi := mul_div_cancel_right₀ Real.pi hn1.ne'
    have hfactor : a j₀ * ∑ k : Fin n, w j₀ k * w j₀ k = 0 := by
      rw [Finset.mul_sum]
      exact Eq.trans (Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm) hsum0
    exact (mul_eq_zero.mp hfactor).resolve_right hnorm_pos.ne'
  intro j; apply Complex.ext
  · exact hw_real (fun i ↦ (c i).re)
      (fun k ↦ by simpa [Complex.mul_re] using congr_arg Complex.re (hw_complex k)) j
  · exact hw_real (fun i ↦ (c i).im)
      (fun k ↦ by simpa [Complex.mul_im] using congr_arg Complex.im (hw_complex k)) j

/-- Exact factorization of the characteristic polynomial of `tridiagToeplitz n δ τ σ`. -/
theorem charpoly_tridiagToeplitz (n : ℕ) (δ τ σ : ℂ) :
    (tridiagToeplitz n δ τ σ).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (tridiagEigenvalue n δ τ σ j)) := by
  by_cases hτσ : τ = 0 ∨ σ = 0
  · have hprod0 : τ * σ = 0 := by rcases hτσ with rfl | rfl <;> simp
    simp_rw [show ∀ j : Fin n, tridiagEigenvalue n δ τ σ j = δ from
      fun j ↦ by simp [tridiagEigenvalue, hprod0]]
    rcases hτσ with rfl | rfl
    · have hlow : Matrix.IsUpperTriangular (tridiagToeplitz n δ 0 σ).transpose := by
        intro i j hij; have hi : (i.1 : ℤ) < n := Nat.cast_lt.mpr i.isLt
        have hj : (j.1 : ℤ) < n := Nat.cast_lt.mpr j.isLt; have hlt : j.1 < i.1 := hij
        simp only [Matrix.transpose_apply, tridiagToeplitz_apply]; split_ifs <;> first | rfl | omega
      rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ hlow]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [Matrix.transpose_apply, tridiagToeplitz_apply, sub_self, ↓reduceIte]
    · have hup : Matrix.IsUpperTriangular (tridiagToeplitz n δ τ 0) := by
        intro i j hij; have hi : (i.1 : ℤ) < n := Nat.cast_lt.mpr i.isLt
        have hj : (j.1 : ℤ) < n := Nat.cast_lt.mpr j.isLt; have hlt : j.1 < i.1 := hij
        simp only [tridiagToeplitz_apply]; split_ifs <;> first | rfl | omega
      rw [Matrix.charpoly_of_isUpperTriangular _ hup]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp only [tridiagToeplitz_apply, sub_self, ↓reduceIte]
  · push Not at hτσ; obtain ⟨hτ, hσ⟩ := hτσ
    cases n with
    | zero => simp
    | succ m =>
      let n' := m + 1; let s := Complex.sqrt (τ * σ); let r := s / τ
      have hs_ne : s ≠ 0 := fun hs0 ↦ by
        have h0 : τ * σ = 0 := by
          have hsq := Complex.sq_sqrt (τ * σ)
          rw [show Complex.sqrt (τ * σ) = s from rfl, hs0] at hsq; simpa using hsq.symm
        rcases mul_eq_zero.mp h0 with h | h <;> contradiction
      have hr_ne : r ≠ 0 := div_ne_zero hs_ne hτ
      set v : Fin n' → (Fin n' → ℂ) := fun j k ↦
        r ^ k.1 * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * (Real.pi * (j.1 + 1 : ℝ) / (n' + 1 : ℝ))) : ℂ)
      have hv_ind : LinearIndependent ℂ v := tridiag_eigenvectors_linearIndependent r hr_ne
      have hcard : Fintype.card (Fin n') = Module.finrank ℂ (Fin n' → ℂ) := by simp
      let b : Module.Basis (Fin n') ℂ (Fin n' → ℂ) :=
        basisOfLinearIndependentOfCardEqFinrank hv_ind hcard
      have hb_apply : ∀ j : Fin n', b j = v j := fun j ↦
        congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank hv_ind hcard) j
      have hmat : LinearMap.toMatrix b b (Matrix.mulVecLin (tridiagToeplitz n' δ τ σ)) =
          Matrix.diagonal (tridiagEigenvalue n' δ τ σ) := by
        ext i j
        rw [LinearMap.toMatrix_apply, hb_apply, Matrix.mulVecLin_apply,
          tridiag_eigenvector_mulVec δ τ σ hτ j, map_smul, Finsupp.smul_apply,
          show (fun k : Fin n' ↦ ((τ * σ).sqrt / τ) ^ k.1 *
            (Real.sin (((k.1 + 1 : ℕ) : ℝ) *
              (Real.pi * (j.1 + 1 : ℝ) / (n' + 1 : ℝ))) : ℂ)) = v j from rfl,
          ← hb_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul,
          Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [← Matrix.charpoly_mulVecLin,
        ← LinearMap.charpoly_toMatrix (f := Matrix.mulVecLin (tridiagToeplitz n' δ τ σ)) b,
        hmat, Matrix.charpoly_diagonal]

/-- When `0 < n`, the multiset of eigenvalue moduli of `A` is nonempty. -/
theorem charpoly_roots_norm_nonempty {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.charpoly.roots.map norm).toFinset.Nonempty := by
  have hcard : A.charpoly.roots.card = n := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly),
      Matrix.charpoly_natDegree_eq_dim A, Fintype.card_fin]
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < A.charpoly.roots.card)
  exact ⟨‖μ‖, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem norm hμ)⟩

/-- Minimum eigenvalue modulus `|λ|_min(A)` for `0 < n`. -/
@[expose] def minAbsEigenvalue {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (A.charpoly.roots.map norm).toFinset.min' (charpoly_roots_norm_nonempty hn A)

/-- Definitional expansion of `minAbsEigenvalue`. -/
theorem minAbsEigenvalue_def {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    minAbsEigenvalue hn A =
      (A.charpoly.roots.map norm).toFinset.min' (charpoly_roots_norm_nonempty hn A) := rfl

/-- Maximum eigenvalue modulus `|λ|_max(A)` for `0 < n`. -/
@[expose] def maxAbsEigenvalue {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (A.charpoly.roots.map norm).toFinset.max' (charpoly_roots_norm_nonempty hn A)

/-- Definitional expansion of `maxAbsEigenvalue`. -/
theorem maxAbsEigenvalue_def {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maxAbsEigenvalue hn A =
      (A.charpoly.roots.map norm).toFinset.max' (charpoly_roots_norm_nonempty hn A) := rfl

/-- `minAbsEigenvalue` is nonnegative. -/
theorem minAbsEigenvalue_nonneg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ minAbsEigenvalue hn A := by
  rw [minAbsEigenvalue_def]
  have hmem :=
    Finset.min'_mem (A.charpoly.roots.map norm).toFinset (charpoly_roots_norm_nonempty hn A)
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨μ, _, hμ⟩ := hmem; rw [← hμ]; exact norm_nonneg μ

/-- `minAbsEigenvalue hn A ≤ maxAbsEigenvalue hn A`. -/
theorem minAbsEigenvalue_le_maxAbsEigenvalue {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    minAbsEigenvalue hn A ≤ maxAbsEigenvalue hn A :=
  Finset.min'_le_max' _ _

/-- Every eigenvalue `μ` satisfies `minAbsEigenvalue hn A ≤ ‖μ‖`. -/
theorem minAbsEigenvalue_le_norm_of_isRoot {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    {μ : ℂ} (hμ : A.charpoly.IsRoot μ) : minAbsEigenvalue hn A ≤ ‖μ‖ := by
  refine Finset.min'_le _ _ ?_; rw [Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨μ, (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hμ, rfl⟩

/-- Every eigenvalue `μ` satisfies `‖μ‖ ≤ maxAbsEigenvalue hn A`. -/
theorem norm_le_maxAbsEigenvalue_of_isRoot {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    {μ : ℂ} (hμ : A.charpoly.IsRoot μ) : ‖μ‖ ≤ maxAbsEigenvalue hn A := by
  refine Finset.le_max' _ _ ?_; rw [Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨μ, (Polynomial.mem_roots A.charpoly_monic.ne_zero).mpr hμ, rfl⟩

/-- For `0 < n`, `maxAbsEigenvalue hn A` coincides with canonical `Matrix.spectralRadius A`. -/
theorem maxAbsEigenvalue_eq_spectralRadius {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maxAbsEigenvalue hn A = A.spectralRadius := by
  have hmem :=
    Finset.max'_mem (A.charpoly.roots.map norm).toFinset (charpoly_roots_norm_nonempty hn A)
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := hmem
  have hμ_eig : A.IsEigenvalue μ :=
    Matrix.isEigenvalue_iff_isRoot_charpoly.mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ_mem)
  have hne : A.eigenSpectrum.Nonempty := ⟨μ, (Matrix.mem_eigenSpectrum_iff A μ).mpr hμ_eig⟩
  obtain ⟨ν, hν_eig, hν_norm⟩ := Matrix.exists_isEigenvalue_norm_eq_spectralRadius hne
  refine le_antisymm ?_ ?_
  · rw [maxAbsEigenvalue_def, ← hμ_norm]
    exact Matrix.norm_le_spectralRadius hμ_eig
  · rw [← hν_norm]
    exact norm_le_maxAbsEigenvalue_of_isRoot hn A
      (Matrix.isEigenvalue_iff_isRoot_charpoly.mp hν_eig)

private lemma charpoly_roots_norm_toFinset_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hcp : A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j))) :
    (A.charpoly.roots.map norm).toFinset = Finset.univ.image (fun j : Fin n ↦ ‖d j‖) := by
  ext r; rw [hcp, Polynomial.roots_prod_X_sub_C_map]; simp [eq_comm]

private lemma minAbsEigenvalue_of_charpoly_eq_prod {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hcp : A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j))) :
    minAbsEigenvalue hn A =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ ‖d j‖) := by
  rw [minAbsEigenvalue_def]; simp only [charpoly_roots_norm_toFinset_eq A d hcp]
  refine le_antisymm
    (Finset.le_inf' _ _ fun j _ ↦ Finset.min'_le (Finset.univ.image (fun j : Fin n ↦ ‖d j‖)) ‖d j‖
      (Finset.mem_image_of_mem (fun j : Fin n ↦ ‖d j‖) (Finset.mem_univ j))) ?_
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (fun j : Fin n ↦ ‖d j‖)) _)
  rw [← hj]; exact Finset.inf'_le _ (Finset.mem_univ j)

private lemma maxAbsEigenvalue_of_charpoly_eq_prod {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hcp : A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j))) :
    maxAbsEigenvalue hn A =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n ↦ ‖d j‖) := by
  rw [maxAbsEigenvalue_def]; simp only [charpoly_roots_norm_toFinset_eq A d hcp]
  refine le_antisymm ?_
    (Finset.sup'_le _ _ fun j _ ↦ Finset.le_max' (Finset.univ.image (fun j : Fin n ↦ ‖d j‖)) ‖d j‖
      (Finset.mem_image_of_mem (fun j : Fin n ↦ ‖d j‖) (Finset.mem_univ j)))
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
    (Finset.max'_mem (Finset.univ.image (fun j : Fin n ↦ ‖d j‖)) _)
  rw [← hj]; exact Finset.le_sup' (fun j : Fin n ↦ ‖d j‖) (Finset.mem_univ j)

/-- Minimum eigenvalue modulus of `tridiagToeplitz n δ τ σ`. -/
theorem minAbsEigenvalue_tridiagToeplitz {n : ℕ} (hn : 0 < n) (δ τ σ : ℂ) :
    minAbsEigenvalue hn (tridiagToeplitz n δ τ σ) =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ ‖tridiagEigenvalue n δ τ σ j‖) :=
  minAbsEigenvalue_of_charpoly_eq_prod hn _ _ (charpoly_tridiagToeplitz n δ τ σ)

/-- Maximum eigenvalue modulus of `tridiagToeplitz n δ τ σ`. -/
theorem maxAbsEigenvalue_tridiagToeplitz {n : ℕ} (hn : 0 < n) (δ τ σ : ℂ) :
    maxAbsEigenvalue hn (tridiagToeplitz n δ τ σ) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ ‖tridiagEigenvalue n δ τ σ j‖) :=
  maxAbsEigenvalue_of_charpoly_eq_prod hn _ _ (charpoly_tridiagToeplitz n δ τ σ)

/-! ### 4. Singular Values of Real Symmetric Tridiagonal Toeplitz Matrices -/

/-- The `j`-th singular value `|x + 2 |y| cos(π (j + 1) / (n + 1))|` of
`symmTridiagToeplitz n x y`. -/
@[expose] def symmTridiagSingularValue (n : ℕ) (x y : ℝ) (j : Fin n) : ℝ :=
  abs (x + 2 * abs y * Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)))

/-- Definitional expansion of `symmTridiagSingularValue`. -/
theorem symmTridiagSingularValue_def (n : ℕ) (x y : ℝ) (j : Fin n) :
    symmTridiagSingularValue n x y j =
      |x + 2 * |y| * Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ))| := rfl

/-- For real `x, y`, `‖tridiagEigenvalue n (x : ℂ) (y : ℂ) (y : ℂ) j‖` equals
`symmTridiagSingularValue n x y j`. -/
theorem norm_tridiagEigenvalue_ofReal (n : ℕ) (x y : ℝ) (j : Fin n) :
    ‖tridiagEigenvalue n (x : ℂ) (y : ℂ) (y : ℂ) j‖ = symmTridiagSingularValue n x y j := by
  have hsqrt : Complex.sqrt ((y : ℂ) * (y : ℂ)) = ((abs y : ℝ) : ℂ) := by
    have hsq : ((y : ℂ) * (y : ℂ)) = ((abs y : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_mul, ← sq y, ← Complex.ofReal_pow, sq_abs]
    rw [hsq]
    have hprod : (Complex.sqrt (((abs y : ℝ) : ℂ) ^ 2) - ((abs y : ℝ) : ℂ)) *
        (Complex.sqrt (((abs y : ℝ) : ℂ) ^ 2) + ((abs y : ℝ) : ℂ)) = 0 := by
      linear_combination Complex.sq_sqrt (((abs y : ℝ) : ℂ) ^ 2)
    rcases mul_eq_zero.mp hprod with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · by_cases hy0 : y = 0
      · simp [hy0]
      · exfalso; have hneg := eq_neg_of_add_eq_zero_left hadd
        have hre := Complex.sqrt_re_nonneg (((abs y : ℝ) : ℂ) ^ 2)
        rw [hneg] at hre; simp only [Complex.neg_re, Complex.ofReal_re] at hre
        linarith [abs_pos.mpr hy0]
  rw [tridiagEigenvalue_def, hsqrt, symmTridiagSingularValue_def]
  have hreal : (x : ℂ) + 2 * ((abs y : ℝ) : ℂ) *
      (Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) : ℂ) =
      ((x + 2 * abs y * Real.cos (Real.pi * (j.val + 1 : ℝ) / (n + 1 : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-! ### 5. Normality Criterion and Weyl Condition-Number Bounds -/

private lemma tridiag_mul_apply {n : ℕ} (δ₁ τ₁ σ₁ : ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (tridiagToeplitz n δ₁ τ₁ σ₁ * B) i j =
      δ₁ * B i j + (if h : i.1 + 1 < n then τ₁ * B ⟨i.1 + 1, h⟩ j else 0) +
      (if h : 0 < i.1 then σ₁ * B ⟨i.1 - 1, by omega⟩ j else 0) := by
  simp only [Matrix.mul_apply]; exact tridiag_row_sum δ₁ τ₁ σ₁ (fun l ↦ B l j) i

private lemma tridiag_apply_of_vals {n : ℕ} (δ τ σ : ℂ) {i j : Fin n} :
    tridiagToeplitz n δ τ σ i j =
      if i.1 = j.1 then δ else if j.1 = i.1 + 1 then τ
      else if i.1 = j.1 + 1 then σ else 0 := by
  simp only [tridiagToeplitz_apply]; split_ifs <;> first | rfl | omega

/-- For `2 ≤ n`, `tridiagToeplitz n δ τ σ` is normal if and only if `‖τ‖ = ‖σ‖`. -/
theorem isStarNormal_tridiagToeplitz_iff {n : ℕ} (hn : 2 ≤ n) (δ τ σ : ℂ) :
    IsStarNormal (tridiagToeplitz n δ τ σ) ↔ ‖τ‖ = ‖σ‖ := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose, tridiagToeplitz_conjTranspose]
  refine ⟨fun hcomm ↦ ?_, fun hnorm ↦ ?_⟩
  · let z : Fin n := ⟨0, by omega⟩
    have h00 := congr_fun (congr_fun hcomm z) z
    rw [tridiag_mul_apply, tridiag_mul_apply] at h00
    norm_num [tridiag_apply_of_vals, z, show (0 : ℕ) + 1 < n by omega] at h00
    rw [mul_comm (starRingEnd ℂ δ), mul_comm (starRingEnd ℂ σ), Complex.mul_conj,
      Complex.mul_conj, Complex.mul_conj] at h00
    have hnormSq : Complex.normSq τ = Complex.normSq σ :=
      Complex.ofReal_injective (add_left_cancel h00.symm)
    have hsq : ‖τ‖ ^ 2 = ‖σ‖ ^ 2 := by simpa [Complex.normSq_eq_norm_sq] using hnormSq
    nlinarith [norm_nonneg τ, norm_nonneg σ]
  · have hconj : star σ * σ = star τ * τ := by
      have hsq : Complex.normSq σ = Complex.normSq τ := by
        simp only [Complex.normSq_eq_norm_sq, hnorm]
      simpa [mul_comm, Complex.mul_conj] using congrArg (fun x : ℝ ↦ (x : ℂ)) hsq
    ext i j; have := i.isLt; have := j.isLt
    rw [tridiag_mul_apply, tridiag_mul_apply]; simp only [tridiag_apply_of_vals]
    split_ifs <;> try omega
    all_goals
      try simp only [mul_zero, zero_add, add_zero]
      try rw [mul_comm σ (star σ)]
      try rw [hconj]
      first | done | ring

/-- For `n ≤ 1`, `tridiagToeplitz n δ τ σ` is unconditionally normal, showing why `2 ≤ n` in
`isStarNormal_tridiagToeplitz_iff` is sharp. -/
theorem isStarNormal_tridiagToeplitz_of_le_one {n : ℕ} (hn : n ≤ 1) (δ τ σ : ℂ) :
    IsStarNormal (tridiagToeplitz n δ τ σ) := by
  rw [isStarNormal_iff, commute_iff_eq, Matrix.star_eq_conjTranspose, tridiagToeplitz_conjTranspose]
  ext i j
  have hi : i.1 = 0 := by omega
  have hj : j.1 = 0 := by omega
  simp only [Matrix.mul_apply, tridiagToeplitz_apply]
  have hsum : ∀ f : Fin n → ℂ, ∑ k : Fin n, f k = f ⟨0, by omega⟩ := fun f ↦
    Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk ↦ absurd (Fin.ext (by omega)) hk)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum, hsum]
  simp only [hi, hj, sub_self, ↓reduceIte]
  exact mul_comm (star δ) δ

/-- Every eigenvalue `μ` of `A` satisfies `minSingularValue A ≤ ‖μ‖ ≤ maxSingularValue A`. -/
theorem minSingularValue_le_norm_and_norm_le_maxSingularValue {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ} (hμ : A.charpoly.IsRoot μ) :
    minSingularValue A ≤ ‖μ‖ ∧ ‖μ‖ ≤ maxSingularValue A := by
  have heig : Module.End.HasEigenvalue A.mulVecLin μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly A.mulVecLin μ).mpr
      (by rwa [Matrix.charpoly_mulVecLin])
  obtain ⟨v, hv_mem, hv_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector heig
  have hv_eq : Matrix.mulVec A v = μ • v := by
    simpa [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp hv_mem
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun hx0 ↦ hv_ne (congr_arg WithLp.ofLp hx0)
  have hAx : A.toEuclideanLin x = μ • x := by apply WithLp.ofLp_injective 2; simpa [x] using hv_eq
  have hnorm_eq : ‖A.toEuclideanLin x‖ = ‖μ‖ * ‖x‖ := by rw [hAx, norm_smul]
  refine ⟨?_, ?_⟩
  · have hlo := Matrix.minSingularValue_mul_norm_le A x; rw [minSingularValue_def]; nlinarith
  · have hhi : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := Matrix.l2_opNorm_mulVec A x
    rw [maxSingularValue_def, ← Matrix.l2_opNorm_eq_singularValues_zero]; nlinarith

/-- `minSingularValue A ≤ minAbsEigenvalue hn A` for `0 < n`. -/
theorem minSingularValue_le_minAbsEigenvalue {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    minSingularValue A ≤ minAbsEigenvalue hn A := by
  have hmem :=
    Finset.min'_mem (A.charpoly.roots.map norm).toFinset (charpoly_roots_norm_nonempty hn A)
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := hmem; rw [minAbsEigenvalue_def, ← hμ_norm]
  exact (minSingularValue_le_norm_and_norm_le_maxSingularValue A
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ_mem)).1

/-- `maxAbsEigenvalue hn A ≤ maxSingularValue A` for `0 < n`. -/
theorem maxAbsEigenvalue_le_maxSingularValue {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    maxAbsEigenvalue hn A ≤ maxSingularValue A := by
  have hmem :=
    Finset.max'_mem (A.charpoly.roots.map norm).toFinset (charpoly_roots_norm_nonempty hn A)
  rw [Multiset.mem_toFinset, Multiset.mem_map] at hmem
  obtain ⟨μ, hμ_mem, hμ_norm⟩ := hmem; rw [maxAbsEigenvalue_def, ← hμ_norm]
  exact (minSingularValue_le_norm_and_norm_le_maxSingularValue A
    ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hμ_mem)).2

/-- `minSingularValue A = 0` if and only if `minAbsEigenvalue hn A = 0`. -/
theorem minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    minSingularValue A = 0 ↔ minAbsEigenvalue hn A = 0 := by
  refine ⟨fun hσ0 ↦ by
    have hnot_inj : ¬ Function.Injective A.toEuclideanLin := by
      rw [injective_toEuclideanLin_iff_isUnit, ← minSingularValue_pos_iff_isUnit hn A, hσ0]
      exact lt_irrefl 0
    have hker : LinearMap.ker A.toEuclideanLin ≠ ⊥ := by
      rw [ne_eq, LinearMap.ker_eq_bot]; exact hnot_inj
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv_ne : x.ofLp ≠ 0 := fun hv0 ↦ hx_ne (WithLp.ofLp_injective 2 hv0)
    have hv_ker : x.ofLp ∈ LinearMap.ker A.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      exact congr_arg (WithLp.ofLp (p := 2)) (LinearMap.mem_ker.mp hx_mem)
    have heig0 : Module.End.HasEigenvalue A.mulVecLin 0 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using LinearMap.mem_ker.mp hv_ker), hv_ne⟩
    have hroot0 : A.charpoly.IsRoot 0 := by
      rw [← Matrix.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      exact heig0
    have hle := minAbsEigenvalue_le_norm_of_isRoot hn A hroot0
    simp only [norm_zero] at hle; exact le_antisymm hle (minAbsEigenvalue_nonneg hn A),
    fun hl0 ↦ by
      have hle := minSingularValue_le_minAbsEigenvalue hn A; rw [hl0] at hle
      exact le_antisymm hle (minSingularValue_nonneg A)⟩

/-- If all eigenvalues of `A` are nonzero (`0 < minAbsEigenvalue hn A`), then `A` is invertible. -/
theorem isUnit_of_minAbsEigenvalue_pos {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hmin : 0 < minAbsEigenvalue hn A) : IsUnit A := by
  rw [← minSingularValue_pos_iff_isUnit hn A]
  refine lt_of_le_of_ne (minSingularValue_nonneg A) (fun h0 ↦ ?_)
  have h0' : minSingularValue A = 0 := h0.symm
  rw [minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn A] at h0'
  linarith

/-- Condition-number lower bound `|λ|_max(A) / |λ|_min(A) ≤ κ(A)` when `0 < |λ|_min(A)`. -/
theorem condNumber_ge_eigenRatio_of_pos {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hmin : 0 < minAbsEigenvalue hn A) :
    maxAbsEigenvalue hn A / minAbsEigenvalue hn A ≤ condNumber A := by
  have hσ_le := minSingularValue_le_minAbsEigenvalue hn A
  have hσ_pos : 0 < minSingularValue A := by
    by_contra hle
    have h0 : minSingularValue A = 0 := le_antisymm (not_lt.mp hle) (minSingularValue_nonneg A)
    rw [minSingularValue_eq_zero_iff_minAbsEigenvalue_eq_zero hn A] at h0; linarith
  calc maxAbsEigenvalue hn A / minAbsEigenvalue hn A
      ≤ maxSingularValue A / minAbsEigenvalue hn A :=
        div_le_div_of_nonneg_right (maxAbsEigenvalue_le_maxSingularValue hn A) hmin.le
    _ ≤ maxSingularValue A / minSingularValue A :=
        div_le_div_of_nonneg_left (maxSingularValue_nonneg A) hσ_pos hσ_le
    _ = condNumber A := (condNumber_def A).symm

private lemma singularValues_of_isStarNormal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    [IsStarNormal A] :
    ∃ d : Fin n → ℂ,
      A.charpoly = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j)) ∧
      ∀ k : Fin n,
        A.toEuclideanLin.singularValues k = ‖d ((Tuple.sortDesc (fun j ↦ ‖d j‖)) k)‖ := by
  obtain ⟨U, hU, d, rfl⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp ‹_›
  let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨U, hU⟩
  have hstar_coe :
      star U = ((star u : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := rfl
  refine ⟨d, ?_, ?_⟩
  · calc (U * Matrix.diagonal d * star U).charpoly
        = (star U * (U * Matrix.diagonal d)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((star U * U) * Matrix.diagonal d).charpoly := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal d).charpoly := by
          rw [Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
      _ = ∏ j : Fin n, (Polynomial.X - Polynomial.C (d j)) := Matrix.charpoly_diagonal d
  · intro k
    have hsing : (U * Matrix.diagonal d * star U).toEuclideanLin.singularValues =
        (Matrix.diagonal d).toEuclideanLin.singularValues := by
      rw [hstar_coe, Matrix.singularValues_toEuclideanLin_mul_unitary,
        Matrix.singularValues_toEuclideanLin_unitary_mul (U := u)]
    rw [hsing]
    let e := EuclideanSpace.basisFun (Fin n) ℂ
    have hlin : (Matrix.diagonal d).toEuclideanLin =
        Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d) := by
      rw [EuclideanSpace.basisFun_toBasis]; rfl
    rw [hlin]
    exact Matrix.singularValues_toLin_diagonal e d (Tuple.sortDesc (fun j ↦ ‖d j‖))
      (Tuple.antitone_sortDesc (fun j ↦ ‖d j‖)) k

/-- For a normal matrix `A`, `minSingularValue A = minAbsEigenvalue hn A`. -/
theorem minSingularValue_eq_minAbsEigenvalue_of_isStarNormal {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A] :
    minSingularValue A = minAbsEigenvalue hn A := by
  obtain ⟨d, hcp, hsing⟩ := singularValues_of_isStarNormal A
  set π := Tuple.sortDesc (fun j : Fin n ↦ ‖d j‖)
  have hanti : Antitone (fun k : Fin n ↦ ‖d (π k)‖) :=
    fun a b hab ↦ Tuple.antitone_sortDesc (fun j : Fin n ↦ ‖d j‖) hab
  let k_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  rw [minSingularValue_def, Matrix.minSingularValue_def, Fintype.card_fin]
  change A.toEuclideanLin.singularValues k_last.1 = minAbsEigenvalue hn A
  rw [hsing k_last, minAbsEigenvalue_of_charpoly_eq_prod hn A d hcp]
  refine le_antisymm ?_ (Finset.inf'_le (fun j : Fin n ↦ ‖d j‖) (Finset.mem_univ (π k_last)))
  exact Finset.le_inf' _ _ fun j _ ↦ by
    have hle : π.symm j ≤ k_last := by
      rw [Fin.le_iff_val_le_val]; exact Nat.le_sub_one_of_lt (π.symm j).isLt
    simpa [π] using hanti hle

/-- For a normal matrix `A`, `maxSingularValue A = maxAbsEigenvalue hn A`. -/
theorem maxSingularValue_eq_maxAbsEigenvalue_of_isStarNormal {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A] :
    maxSingularValue A = maxAbsEigenvalue hn A := by
  obtain ⟨d, hcp, hsing⟩ := singularValues_of_isStarNormal A
  set π := Tuple.sortDesc (fun j : Fin n ↦ ‖d j‖)
  have hanti : Antitone (fun k : Fin n ↦ ‖d (π k)‖) :=
    fun a b hab ↦ Tuple.antitone_sortDesc (fun j : Fin n ↦ ‖d j‖) hab
  let k_zero : Fin n := ⟨0, hn⟩
  rw [maxSingularValue_def]
  change A.toEuclideanLin.singularValues k_zero.1 = maxAbsEigenvalue hn A
  rw [hsing k_zero, maxAbsEigenvalue_of_charpoly_eq_prod hn A d hcp]
  refine le_antisymm (Finset.le_sup' (fun j : Fin n ↦ ‖d j‖) (Finset.mem_univ (π k_zero))) ?_
  exact Finset.sup'_le _ _ fun j _ ↦ by
    have hle : k_zero ≤ π.symm j := by rw [Fin.le_iff_val_le_val]; exact Nat.zero_le _
    simpa [π] using hanti hle

/-- For a normal matrix `A`, `condNumber A = maxAbsEigenvalue hn A / minAbsEigenvalue hn A`. -/
theorem condNumber_eq_eigenRatio_of_isStarNormal {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal A] :
    condNumber A = maxAbsEigenvalue hn A / minAbsEigenvalue hn A := by
  rw [condNumber_def, maxSingularValue_eq_maxAbsEigenvalue_of_isStarNormal hn A,
    minSingularValue_eq_minAbsEigenvalue_of_isStarNormal hn A]

private lemma isStarNormal_symmTridiagToeplitz_ofReal (n : ℕ) (x y : ℝ) :
    IsStarNormal (symmTridiagToeplitz n (x : ℂ) (y : ℂ)) :=
  ⟨by rw [Matrix.star_eq_conjTranspose, isHermitian_symmTridiagToeplitz_ofReal n x y]⟩

/-- Smallest singular value of real symmetric `symmTridiagToeplitz n x y`. -/
theorem minSingularValue_symmTridiagToeplitz {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    minSingularValue (symmTridiagToeplitz n (x : ℂ) (y : ℂ)) =
      Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ symmTridiagSingularValue n x y j) := by
  have hnorm := isStarNormal_symmTridiagToeplitz_ofReal n x y
  rw [minSingularValue_eq_minAbsEigenvalue_of_isStarNormal hn, symmTridiagToeplitz_def,
    minAbsEigenvalue_tridiagToeplitz hn]
  simp_rw [norm_tridiagEigenvalue_ofReal]

/-- Largest singular value of real symmetric `symmTridiagToeplitz n x y`. -/
theorem maxSingularValue_symmTridiagToeplitz {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    maxSingularValue (symmTridiagToeplitz n (x : ℂ) (y : ℂ)) =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ symmTridiagSingularValue n x y j) := by
  have hnorm := isStarNormal_symmTridiagToeplitz_ofReal n x y
  rw [maxSingularValue_eq_maxAbsEigenvalue_of_isStarNormal hn, symmTridiagToeplitz_def,
    maxAbsEigenvalue_tridiagToeplitz hn]
  simp_rw [norm_tridiagEigenvalue_ofReal]

/-- When `2 ≤ n` and `‖τ‖ = ‖σ‖`, `minSingularValue (tridiagToeplitz n δ τ σ)` equals
`minAbsEigenvalue`. -/
theorem minSingularValue_tridiagToeplitz_of_norm_eq {n : ℕ} (hn : 2 ≤ n) {δ τ σ : ℂ}
    (hnorm : ‖τ‖ = ‖σ‖) :
    minSingularValue (tridiagToeplitz n δ τ σ) =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ ‖tridiagEigenvalue n δ τ σ j‖) := by
  have hstar := (isStarNormal_tridiagToeplitz_iff hn δ τ σ).mpr hnorm
  rw [minSingularValue_eq_minAbsEigenvalue_of_isStarNormal (by omega),
    minAbsEigenvalue_tridiagToeplitz (by omega)]

/-- When `2 ≤ n` and `‖τ‖ = ‖σ‖`, `maxSingularValue (tridiagToeplitz n δ τ σ)` equals
`maxAbsEigenvalue`. -/
theorem maxSingularValue_tridiagToeplitz_of_norm_eq {n : ℕ} (hn : 2 ≤ n) {δ τ σ : ℂ}
    (hnorm : ‖τ‖ = ‖σ‖) :
    maxSingularValue (tridiagToeplitz n δ τ σ) =
      Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun j : Fin n ↦ ‖tridiagEigenvalue n δ τ σ j‖) := by
  have hstar := (isStarNormal_tridiagToeplitz_iff hn δ τ σ).mpr hnorm
  rw [maxSingularValue_eq_maxAbsEigenvalue_of_isStarNormal (by omega),
    maxAbsEigenvalue_tridiagToeplitz (by omega)]

/-- When `2 ≤ n` and `‖τ‖ = ‖σ‖`, `condNumber (tridiagToeplitz n δ τ σ)` equals
`|λ|_max / |λ|_min` (equality in eq. `eq:Jue04May1539`). -/
theorem condNumber_tridiagToeplitz_of_norm_eq {n : ℕ} (hn : 2 ≤ n) {δ τ σ : ℂ}
    (hnorm : ‖τ‖ = ‖σ‖) :
    condNumber (tridiagToeplitz n δ τ σ) =
      maxAbsEigenvalue (by omega) (tridiagToeplitz n δ τ σ) /
        minAbsEigenvalue (by omega) (tridiagToeplitz n δ τ σ) := by
  have hstar := (isStarNormal_tridiagToeplitz_iff hn δ τ σ).mpr hnorm
  exact @condNumber_eq_eigenRatio_of_isStarNormal _ (by omega) _ hstar

/-- Non-vacuity witness: concrete `2 × 2` symmetric (`symmTridiagToeplitz 2 3 1`) and
non-symmetric (`tridiagToeplitz 2 3 1 (-1)`) normal matrices with `0 < minAbsEigenvalue`,
invertibility, and `condNumber = maxAbsEigenvalue / minAbsEigenvalue`. -/
theorem nonvacuity_tridiagToeplitz_condNumber :
    let S : Matrix (Fin 2) (Fin 2) ℂ := symmTridiagToeplitz 2 (3 : ℂ) (1 : ℂ)
    let T : Matrix (Fin 2) (Fin 2) ℂ := tridiagToeplitz 2 (3 : ℂ) (1 : ℂ) (-1 : ℂ)
    IsStarNormal S ∧ 0 < minAbsEigenvalue (by decide : 0 < 2) S ∧ IsUnit S ∧
      condNumber S =
        maxAbsEigenvalue (by decide : 0 < 2) S / minAbsEigenvalue (by decide : 0 < 2) S ∧
      condNumber S = 2 ∧
    ¬ T.IsSymm ∧ IsStarNormal T ∧ 0 < minAbsEigenvalue (by decide : 0 < 2) T ∧ IsUnit T ∧
      condNumber T =
        maxAbsEigenvalue (by decide : 0 < 2) T / minAbsEigenvalue (by decide : 0 < 2) T ∧
      condNumber T = 1 := by
  dsimp only
  set S : Matrix (Fin 2) (Fin 2) ℂ := symmTridiagToeplitz 2 (3 : ℂ) (1 : ℂ)
  set T : Matrix (Fin 2) (Fin 2) ℂ := tridiagToeplitz 2 (3 : ℂ) (1 : ℂ) (-1 : ℂ)
  have hcos : ∀ j : Fin 2,
      Real.cos (Real.pi * (j.val + 1 : ℝ) / ((2 : ℕ) + 1 : ℝ)) =
        if j = 0 then 1 / 2 else -1 / 2 := fun j ↦ by
    fin_cases j <;> dsimp only
    · have ha : Real.pi * (((⟨0, by decide⟩ : Fin 2).val + 1 : ℝ)) / ((2 : ℕ) + 1 : ℝ) =
          Real.pi / 3 := by norm_num
      rw [ha, Real.cos_pi_div_three]; simp
    · have ha : Real.pi * (((⟨1, by decide⟩ : Fin 2).val + 1 : ℝ)) / ((2 : ℕ) + 1 : ℝ) =
          Real.pi - Real.pi / 3 := by norm_num; ring
      rw [ha, Real.cos_pi_sub, Real.cos_pi_div_three]; simp; norm_num
  have hS_norm : IsStarNormal S := by simpa [S] using isStarNormal_symmTridiagToeplitz_ofReal 2 3 1
  have hSeig0 : ‖tridiagEigenvalue 2 (3 : ℂ) 1 1 0‖ = 4 := by
    rw [tridiagEigenvalue_def, mul_one, Complex.sqrt_one, hcos 0]; norm_num
  have hSeig1 : ‖tridiagEigenvalue 2 (3 : ℂ) 1 1 1‖ = 2 := by
    rw [tridiagEigenvalue_def, mul_one, Complex.sqrt_one, hcos 1]; norm_num
  have hS_min : minAbsEigenvalue (by decide : 0 < 2) S = 2 := by
    rw [show S = tridiagToeplitz 2 3 1 1 from rfl,
      minAbsEigenvalue_tridiagToeplitz (by decide : 0 < 2)]
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq hSeig1)
      (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> norm_num [hSeig0, hSeig1])
  have hS_max : maxAbsEigenvalue (by decide : 0 < 2) S = 4 := by
    rw [show S = tridiagToeplitz 2 3 1 1 from rfl,
      maxAbsEigenvalue_tridiagToeplitz (by decide : 0 < 2)]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> norm_num [hSeig0,
      hSeig1]) ?_
    exact hSeig0.symm.le.trans
      (Finset.le_sup' (fun j : Fin 2 ↦ ‖tridiagEigenvalue 2 (3 : ℂ) 1 1 j‖) (Finset.mem_univ 0))
  have hS_pos : 0 < minAbsEigenvalue (by decide : 0 < 2) S := by linarith
  have hS_unit : IsUnit S := isUnit_of_minAbsEigenvalue_pos (by decide : 0 < 2) S hS_pos
  have hS_cond : condNumber S =
      maxAbsEigenvalue (by decide : 0 < 2) S / minAbsEigenvalue (by decide : 0 < 2) S :=
    @condNumber_eq_eigenRatio_of_isStarNormal 2 (by decide : 0 < 2) S hS_norm
  have hS_val : condNumber S = 2 := by rw [hS_cond, hS_max, hS_min]; norm_num
  have hT_not_symm : ¬ T.IsSymm := fun hsymm ↦ by
    have h01 := congr_fun (congr_fun hsymm 0) 1
    simp [T, Matrix.transpose_apply, tridiagToeplitz_apply] at h01; norm_num at h01
  have hT_norm : IsStarNormal T :=
    (isStarNormal_tridiagToeplitz_iff (by decide : 2 ≤ 2) 3 1 (-1)).mpr (by norm_num)
  have hsqrt_neg1 : Complex.sqrt (-1 : ℂ) = Complex.I := by
    have hprod :
        (Complex.sqrt (-1 : ℂ) - Complex.I) * (Complex.sqrt (-1 : ℂ) + Complex.I) = 0 := by
      linear_combination Complex.sq_sqrt (-1 : ℂ) - Complex.I_sq
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · have him := Complex.sqrt_im_nonneg (by simp : (0 : ℝ) ≤ (-1 : ℂ).im)
      have h0 : (Complex.sqrt (-1 : ℂ) + Complex.I).im = 0 := by rw [h]; simp
      simp only [Complex.add_im, Complex.I_im] at h0; linarith
  have hTeig : ∀ j : Fin 2, ‖tridiagEigenvalue 2 (3 : ℂ) 1 (-1) j‖ = Real.sqrt 10 := fun j ↦ by
    rw [tridiagEigenvalue_def, one_mul, hsqrt_neg1, hcos j]
    split_ifs
    · rw [show (3 : ℂ) + 2 * Complex.I * ((1 / 2 : ℝ) : ℂ) = 3 + Complex.I by push_cast; ring,
        ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
    · rw [show (3 : ℂ) + 2 * Complex.I * ((-1 / 2 : ℝ) : ℂ) = 3 - Complex.I by push_cast; ring,
        ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num
  have hT_min : minAbsEigenvalue (by decide : 0 < 2) T = Real.sqrt 10 := by
    rw [minAbsEigenvalue_tridiagToeplitz (by decide : 0 < 2)]
    simp_rw [hTeig]; exact Finset.inf'_const _ _
  have hT_max : maxAbsEigenvalue (by decide : 0 < 2) T = Real.sqrt 10 := by
    rw [maxAbsEigenvalue_tridiagToeplitz (by decide : 0 < 2)]
    simp_rw [hTeig]; exact Finset.sup'_const _ _
  have hT_pos : 0 < minAbsEigenvalue (by decide : 0 < 2) T := by rw [hT_min]; positivity
  have hT_unit : IsUnit T := isUnit_of_minAbsEigenvalue_pos (by decide : 0 < 2) T hT_pos
  have hT_cond : condNumber T =
      maxAbsEigenvalue (by decide : 0 < 2) T / minAbsEigenvalue (by decide : 0 < 2) T :=
    @condNumber_eq_eigenRatio_of_isStarNormal 2 (by decide : 0 < 2) T hT_norm
  have hT_val : condNumber T = 1 := by rw [hT_cond, hT_max, hT_min, div_self (by positivity)]
  exact ⟨hS_norm, hS_pos, hS_unit, hS_cond, hS_val, hT_not_symm, hT_norm, hT_pos, hT_unit,
    hT_cond, hT_val⟩

end Papers.arxiv_2305_11971
