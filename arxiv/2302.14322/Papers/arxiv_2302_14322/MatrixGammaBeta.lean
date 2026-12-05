module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.SpectralBounds

import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Matrix Gamma, Beta, and Pochhammer Multiplication Identities

This module develops the functional-calculus identities, integral representations, and joint
spectral block bounds for the Gamma, Beta, and Pochhammer matrix functions in `arXiv:2302.14322`:

* Analytic identities for `matrixRecipGamma` and `matrixGamma` (`matrixRecipGamma_smul_one`,
  `matrixRecipGamma_one`, `matrixGamma_smul_one`, `matrixGamma_one`,
  `matrixGamma_mul_matrixRecipGamma`, `isUnit_matrixGamma`, `matrixRecipGamma_add_one`,
  `matrixGamma_add_one`, `matrixRecipGamma_eq_matrixPochhammer_mul`,
  `matrixPochhammer_eq_matrixRecipGamma_mul_matrixGamma`).
* Pochhammer multiplication formula `matrixPochhammer_mul_eq` matching `(P)_{qm} = q^{qm} ∏ ...`
  and Pochhammer inverse cancellation (`matrixPochhammer_mul_inv_add_one_eq`).
* Euler Gamma and Beta integral identities (`matrixGamma_eq_integral`, `matrixBeta_eq_gamma`,
  `matrixBeta_one_right`, `integral_matrixPow_Ioo_one`, `matrixPochhammer_div_eq_beta`).
* Single-eigenvalue block bounds on `(0, 1)` and along `[0, ∞)` (`norm_matrixPow_Ioo_le`,
  `norm_add_ofReal_smul_one_inv_le_of_spectrum_singleton`, `beta_shift_le`).

## Main declarations

* `matrixGamma_mul_matrixRecipGamma`, `isUnit_matrixGamma`, `matrixGamma_one`,
  `matrixRecipGamma_one`, `matrixRecipGamma_add_one`, `matrixGamma_add_one`.
* `matrixRecipGamma_eq_matrixPochhammer_mul`,
  `matrixPochhammer_eq_matrixRecipGamma_mul_matrixGamma`,
  `matrixPochhammer_mul_eq`, `matrixPochhammer_mul_inv_add_one_eq`.
* `matrixGamma_eq_integral`, `matrixBeta_eq_gamma`, `matrixBeta_one_right`,
  `integral_matrixPow_Ioo_one`, `matrixPochhammer_div_eq_beta`.
* `norm_matrixPow_Ioo_le`, `norm_add_ofReal_smul_one_inv_le_of_spectrum_singleton`, `beta_shift_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.14322`), Section 1
equations (104)–(134) and the Pochhammer multiplication identities in Theorems 1, 4, and 7.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Interval Matrix.Norms.L2Operator TauCeti.Contour

namespace Papers.arxiv_2302_14322

section GammaAndPochhammerIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `matrixRecipGamma` at `c • 1` is `(Complex.Gamma c)⁻¹ • 1`. -/
theorem matrixRecipGamma_smul_one (c : ℂ) :
    matrixRecipGamma (c • (1 : Matrix n n ℂ)) = (Complex.Gamma c)⁻¹ • (1 : Matrix n n ℂ) := by
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [matrixRecipGamma_def, hdiag,
    Matrix.analyticCalc_diagonal (fun _ ↦ Complex.differentiable_one_div_Gamma.analyticAt c)]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- `matrixRecipGamma 1 = 1`. -/
@[simp]
theorem matrixRecipGamma_one : matrixRecipGamma (1 : Matrix n n ℂ) = 1 := by
  simpa using matrixRecipGamma_smul_one (n := n) 1

/-- `matrixGamma` at `c • 1` when `∀ m : ℕ, c ≠ -m` is `Complex.Gamma c • 1`. -/
theorem matrixGamma_smul_one {c : ℂ} (hc : ∀ m : ℕ, c ≠ -(m : ℂ)) :
    matrixGamma (c • (1 : Matrix n n ℂ)) = Complex.Gamma c • (1 : Matrix n n ℂ) := by
  have hdiag : c • (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [matrixGamma_def, hdiag,
    Matrix.analyticCalc_diagonal (fun _ ↦ analyticAt_complexGamma_of_ne_neg_nat hc)]
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- `matrixGamma 1 = 1`. -/
@[simp]
theorem matrixGamma_one : matrixGamma (1 : Matrix n n ℂ) = 1 := by
  have hc : ∀ m : ℕ, (1 : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  simpa using matrixGamma_smul_one (n := n) hc

private lemma open_avoiding_neg_nat_of_matrix (P : Matrix n n ℂ)
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    ∃ U : Set ℂ, IsOpen U ∧ spectrum ℂ P ⊆ U ∧ ∀ z ∈ U, ∀ m : ℕ, z ≠ -(m : ℂ) := by
  let R : ℕ := Nat.ceil (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P‖ + 1)
  let U : Set ℂ := Metric.ball (0 : ℂ) R ∩ ⋂ m : Fin R, ({-((m : ℕ) : ℂ)}ᶜ : Set ℂ)
  refine ⟨U, Metric.isOpen_ball.inter
    (isOpen_iInter_of_finite fun _ ↦ isClosed_singleton.isOpen_compl), ?_, ?_⟩
  · intro z hz
    have hz_clm : z ∈ spectrum ℂ (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) P) := by
      change z ∈ spectrum ℂ ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toAlgEquiv P)
      rwa [AlgEquiv.spectrum_eq]
    have hle := (_root_.spectrum.norm_le_norm_mul_of_mem hz_clm).trans
      (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    have hR : ‖z‖ < (R : ℝ) := hle.trans_lt
      ((lt_add_one _).trans_le (Nat.le_ceil _))
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hR, Set.mem_iInter.mpr fun m heq ↦ ?_⟩
    exact (isUnit_add_smul_one_iff P (m : ℂ)).mp (hP m) (heq ▸ hz)
  · intro z hz m heq
    by_cases hm : m < R
    · exact Set.mem_iInter.mp hz.2 ⟨m, hm⟩ heq
    · have hball : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
      have hge : (R : ℝ) ≤ ‖z‖ := by
        rw [heq, norm_neg, Complex.norm_natCast]
        exact Nat.cast_le.mpr (le_of_not_gt hm)
      linarith

/-- `matrixGamma P * matrixRecipGamma P = 1` whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem matrixGamma_mul_matrixRecipGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    matrixGamma P * matrixRecipGamma P = 1 := by
  obtain ⟨U, hU, hPU, hU_ne⟩ := open_avoiding_neg_nat_of_matrix P hP
  have hG_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz ↦
    (Complex.differentiableAt_Gamma z (hU_ne z hz)).differentiableWithinAt
  have hRG_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.Gamma z)⁻¹) U :=
    fun z _ ↦ (Complex.differentiable_one_div_Gamma z).differentiableWithinAt
  have hcongr : Set.EqOn (fun z ↦ Complex.Gamma z * (Complex.Gamma z)⁻¹) (fun _ ↦ 1) U :=
    fun z hz ↦ mul_inv_cancel₀ (Complex.Gamma_ne_zero (hU_ne z hz))
  rw [matrixGamma_def, matrixRecipGamma_def,
    Matrix.analyticCalc_eq_holoCalc hU hPU hG_diff,
    Matrix.analyticCalc_eq_holoCalc hU hPU hRG_diff,
    ← Matrix.holoCalc_mul hU hPU hG_diff hRG_diff,
    Matrix.holoCalc_congr hU hPU hcongr, Matrix.holoCalc_one hU hPU]

/-- `matrixRecipGamma P * matrixGamma P = 1` whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem matrixRecipGamma_mul_matrixGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    matrixRecipGamma P * matrixGamma P = 1 := by
  have hcomm : Commute (matrixRecipGamma P) (matrixGamma P) :=
    matrixGamma_comm (matrixRecipGamma_comm (Commute.refl P)).symm hP
  rw [hcomm.eq, matrixGamma_mul_matrixRecipGamma hP]

/-- `matrixGamma P` is invertible whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem isUnit_matrixGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    IsUnit (matrixGamma P) :=
  ⟨⟨matrixGamma P, matrixRecipGamma P, matrixGamma_mul_matrixRecipGamma hP,
    matrixRecipGamma_mul_matrixGamma hP⟩, rfl⟩

/-- `matrixRecipGamma P` is invertible whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem isUnit_matrixRecipGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    IsUnit (matrixRecipGamma P) :=
  ⟨⟨matrixRecipGamma P, matrixGamma P, matrixRecipGamma_mul_matrixGamma hP,
    matrixGamma_mul_matrixRecipGamma hP⟩, rfl⟩

/-- `(matrixGamma P)⁻¹ = matrixRecipGamma P` whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem matrixGamma_inv_eq_matrixRecipGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    (matrixGamma P)⁻¹ = matrixRecipGamma P :=
  Matrix.inv_eq_right_inv (matrixGamma_mul_matrixRecipGamma hP)

/-- `(matrixRecipGamma P)⁻¹ = matrixGamma P` whenever `P + m • 1` is invertible for all `m : ℕ`. -/
theorem matrixRecipGamma_inv_eq_matrixGamma {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    (matrixRecipGamma P)⁻¹ = matrixGamma P :=
  Matrix.inv_eq_right_inv (matrixRecipGamma_mul_matrixGamma hP)

/-- Unconditional reciprocal Gamma recurrence
`matrixRecipGamma P = P * matrixRecipGamma (P + 1)`. -/
theorem matrixRecipGamma_add_one (P : Matrix n n ℂ) :
    matrixRecipGamma P = P * matrixRecipGamma (P + 1) := by
  let ψ : ℂ → ℂ := fun z ↦ z + 1
  let φ : ℂ → ℂ := fun z ↦ (Complex.Gamma z)⁻¹
  have hψ_calc : Matrix.analyticCalc ψ P = P + 1 := by
    have hpoly : ψ = fun z ↦ (Polynomial.X + 1 : ℂ[X]).eval z := by ext z; simp [ψ]
    rw [hpoly, Matrix.analyticCalc_polynomial, map_add, Polynomial.aeval_X, map_one]
  have hcomp : matrixRecipGamma (P + 1) = Matrix.analyticCalc (φ ∘ ψ) P := by
    rw [matrixRecipGamma_def, ← hψ_calc]
    refine (Matrix.analyticCalc_comp ?_ ?_).symm
    · exact fun z _ ↦ ((differentiable_id (𝕜 := ℂ)).add_const 1).analyticAt z
    · exact fun z _ ↦ Complex.differentiable_one_div_Gamma.analyticAt (ψ z)
  have hid : P = Matrix.analyticCalc id P := (Matrix.analyticCalc_id P).symm
  have hmul : P * matrixRecipGamma (P + 1) =
      Matrix.analyticCalc (fun z ↦ z * (Complex.Gamma (z + 1))⁻¹) P := by
    nth_rw 1 [hid]
    rw [hcomp]
    refine (Matrix.analyticCalc_mul (fun z _ ↦ differentiable_id.analyticAt z) fun z _ ↦ ?_).symm
    exact (Complex.differentiable_one_div_Gamma.comp
      ((differentiable_id (𝕜 := ℂ)).add_const 1)).analyticAt z
  have hfn : (fun z : ℂ ↦ z * (Complex.Gamma (z + 1))⁻¹) = φ := by
    ext z
    exact (Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z).symm
  rw [hmul, hfn, ← matrixRecipGamma_def]

private lemma isUnit_add_nat_smul_one_shift {P : Matrix n n ℂ}
    (hP : ∀ k : ℕ, IsUnit (P + (k : ℂ) • (1 : Matrix n n ℂ))) (m : ℕ) :
    ∀ k : ℕ, IsUnit ((P + (m : ℂ) • (1 : Matrix n n ℂ)) + (k : ℂ) • (1 : Matrix n n ℂ)) :=
  fun k ↦ by
    have heq : (P + (m : ℂ) • (1 : Matrix n n ℂ)) + (k : ℂ) • (1 : Matrix n n ℂ) =
        P + ((m + k : ℕ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [add_assoc, ← add_smul, Nat.cast_add]
    rw [heq]
    exact hP (m + k)

/-- Gamma recurrence `matrixGamma (P + 1) = P * matrixGamma P` when `P + m • 1` is invertible for
all `m : ℕ`. -/
theorem matrixGamma_add_one {P : Matrix n n ℂ}
    (hP : ∀ m : ℕ, IsUnit (P + (m : ℂ) • (1 : Matrix n n ℂ))) :
    matrixGamma (P + 1) = P * matrixGamma P := by
  have hP1 : ∀ m : ℕ, IsUnit ((P + 1) + (m : ℂ) • (1 : Matrix n n ℂ)) := fun m ↦ by
    simpa only [Nat.cast_one, one_smul] using isUnit_add_nat_smul_one_shift hP 1 m
  have h1 := matrixGamma_mul_matrixRecipGamma hP
  have h2 := matrixRecipGamma_mul_matrixGamma hP1
  have hrec := matrixRecipGamma_add_one P
  have hcomm_P : Commute P (matrixGamma P) := matrixGamma_comm (Commute.refl P) hP
  calc matrixGamma (P + 1)
      = 1 * matrixGamma (P + 1) := (Matrix.one_mul _).symm
    _ = (matrixGamma P * matrixRecipGamma P) * matrixGamma (P + 1) := by rw [h1]
    _ = (matrixGamma P * (P * matrixRecipGamma (P + 1))) * matrixGamma (P + 1) := by rw [hrec]
    _ = (matrixGamma P * P) * (matrixRecipGamma (P + 1) * matrixGamma (P + 1)) := by
        simp only [Matrix.mul_assoc]
    _ = P * matrixGamma P := by rw [h2, Matrix.mul_one, ← hcomm_P.eq]

/-- Unconditional Pochhammer-reciprocal-Gamma factorization (`main.tex:106`):
`matrixRecipGamma P = matrixPochhammer P m * matrixRecipGamma (P + (m : ℂ) • 1)`. -/
theorem matrixRecipGamma_eq_matrixPochhammer_mul (P : Matrix n n ℂ) (m : ℕ) :
    matrixRecipGamma P =
      matrixPochhammer P m * matrixRecipGamma (P + (m : ℂ) • (1 : Matrix n n ℂ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hshift : P + ((m + 1 : ℕ) : ℂ) • (1 : Matrix n n ℂ) =
        (P + (m : ℂ) • (1 : Matrix n n ℂ)) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_assoc]
    rw [matrixPochhammer_succ, hshift, Matrix.mul_assoc, ← matrixRecipGamma_add_one, ih]

/-- Gamma ratio formula for Pochhammer symbols (`main.tex:117`):
`matrixPochhammer P m = matrixRecipGamma P * matrixGamma (P + (m : ℂ) • 1)`. -/
theorem matrixPochhammer_eq_matrixRecipGamma_mul_matrixGamma {P : Matrix n n ℂ}
    (hP : ∀ k : ℕ, IsUnit (P + (k : ℂ) • (1 : Matrix n n ℂ))) (m : ℕ) :
    matrixPochhammer P m =
      matrixRecipGamma P * matrixGamma (P + (m : ℂ) • (1 : Matrix n n ℂ)) := by
  have hPm := isUnit_add_nat_smul_one_shift hP m
  calc matrixPochhammer P m
      = matrixPochhammer P m *
          (matrixRecipGamma (P + (m : ℂ) • 1) * matrixGamma (P + (m : ℂ) • 1)) := by
        rw [matrixRecipGamma_mul_matrixGamma hPm, Matrix.mul_one]
    _ = (matrixPochhammer P m * matrixRecipGamma (P + (m : ℂ) • 1)) *
          matrixGamma (P + (m : ℂ) • 1) := by rw [Matrix.mul_assoc]
    _ = matrixRecipGamma P * matrixGamma (P + (m : ℂ) • 1) := by
        rw [← matrixRecipGamma_eq_matrixPochhammer_mul]

/-- Inv-Gamma ratio form for Pochhammer symbols when `P + k • 1` is invertible for all `k`. -/
theorem matrixPochhammer_eq_inv_matrixGamma_mul {P : Matrix n n ℂ}
    (hP : ∀ k : ℕ, IsUnit (P + (k : ℂ) • (1 : Matrix n n ℂ))) (m : ℕ) :
    matrixPochhammer P m =
      (matrixGamma P)⁻¹ * matrixGamma (P + (m : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [matrixGamma_inv_eq_matrixRecipGamma hP,
    matrixPochhammer_eq_matrixRecipGamma_mul_matrixGamma hP m]

/-- `matrixGamma P` and `matrixGamma Q` commute whenever `Commute P Q` and both avoid non-positive
integer eigenvalues. -/
theorem matrixGamma_comm_matrixGamma {P Q : Matrix n n ℂ} (hPQ : Commute P Q)
    (hP : ∀ k : ℕ, IsUnit (P + (k : ℂ) • (1 : Matrix n n ℂ)))
    (hQ : ∀ k : ℕ, IsUnit (Q + (k : ℂ) • (1 : Matrix n n ℂ))) :
    Commute (matrixGamma P) (matrixGamma Q) :=
  matrixGamma_comm (matrixGamma_comm hPQ.symm hP).symm hQ

/-- Any matrix commuting with `P` commutes with `(matrixGamma P)⁻¹`. -/
theorem inv_matrixGamma_comm {A P : Matrix n n ℂ} (hAP : Commute A P)
    (hP : ∀ k : ℕ, IsUnit (P + (k : ℂ) • (1 : Matrix n n ℂ))) :
    Commute A (matrixGamma P)⁻¹ := by
  rw [matrixGamma_inv_eq_matrixRecipGamma hP]
  exact matrixRecipGamma_comm hAP

/-- Any matrix commuting with `P` commutes with `(matrixPochhammer P m)⁻¹`. -/
theorem inv_matrixPochhammer_comm {A P : Matrix n n ℂ} (hAP : Commute A P) (m : ℕ)
    (hPm : IsUnit (matrixPochhammer P m)) : Commute A (matrixPochhammer P m)⁻¹ := by
  have hdet : IsUnit (matrixPochhammer P m).det := (Matrix.isUnit_iff_isUnit_det _).mp hPm
  have hL : (matrixPochhammer P m)⁻¹ * matrixPochhammer P m = 1 := Matrix.nonsing_inv_mul _ hdet
  have hR : matrixPochhammer P m * (matrixPochhammer P m)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hcomm : Commute A (matrixPochhammer P m) := matrixPochhammer_comm hAP m
  rw [commute_iff_eq]
  calc A * (matrixPochhammer P m)⁻¹
      = ((matrixPochhammer P m)⁻¹ * matrixPochhammer P m) * (A * (matrixPochhammer P m)⁻¹) := by
        rw [hL, Matrix.one_mul]
    _ = (matrixPochhammer P m)⁻¹ * (matrixPochhammer P m * A) * (matrixPochhammer P m)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (matrixPochhammer P m)⁻¹ * (A * matrixPochhammer P m) * (matrixPochhammer P m)⁻¹ := by
        rw [hcomm.eq]
    _ = (matrixPochhammer P m)⁻¹ * A * (matrixPochhammer P m * (matrixPochhammer P m)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (matrixPochhammer P m)⁻¹ * A := by rw [hR, Matrix.mul_one]

/-- Telescoping cancellation `(A)_k * ((A + 1)_k)⁻¹ = A * (A + k • 1)⁻¹` when `A + m • 1` is
invertible for all `m : ℕ`. -/
theorem matrixPochhammer_mul_inv_add_one_eq {A : Matrix n n ℂ}
    (hA : ∀ m : ℕ, IsUnit (A + (m : ℂ) • (1 : Matrix n n ℂ))) (k : ℕ) :
    matrixPochhammer A k * (matrixPochhammer (A + 1) k)⁻¹ =
      A * (A + (k : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
  have hA1 : ∀ m : ℕ, IsUnit ((A + 1) + (m : ℂ) • (1 : Matrix n n ℂ)) := fun m ↦ by
    simpa only [Nat.cast_one, one_smul] using isUnit_add_nat_smul_one_shift hA 1 m
  have hunit1 : IsUnit (matrixPochhammer (A + 1) k) := isUnit_matrixPochhammer hA1 k
  have hdet1 : IsUnit (matrixPochhammer (A + 1) k).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit1
  have hunitk : IsUnit (A + (k : ℂ) • (1 : Matrix n n ℂ)) := hA k
  have hdetk : IsUnit (A + (k : ℂ) • (1 : Matrix n n ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunitk
  have hcomm : Commute (A + (k : ℂ) • (1 : Matrix n n ℂ)) (matrixPochhammer (A + 1) k) := by
    have h1 : Commute A (A + 1) := (Commute.refl A).add_right (Commute.one_right A)
    have h2 : Commute ((k : ℂ) • (1 : Matrix n n ℂ)) (A + 1) :=
      (Commute.one_left (A + 1)).smul_left (k : ℂ)
    exact matrixPochhammer_comm (h1.add_left h2) k
  have hkey : matrixPochhammer A k * (A + (k : ℂ) • (1 : Matrix n n ℂ)) =
      A * matrixPochhammer (A + 1) k := by
    rw [← matrixPochhammer_succ]
    have heq : matrixPochhammer A (k + 1) = matrixPochhammer A (1 + k) := by rw [add_comm]
    rw [heq, matrixPochhammer_add A 1 k, matrixPochhammer_one]
    simp
  have hcinv : Commute (A + (k : ℂ) • (1 : Matrix n n ℂ))⁻¹ (matrixPochhammer (A + 1) k)⁻¹ := by
    have h1 : Commute (A + (k : ℂ) • 1) (matrixPochhammer (A + 1) k)⁻¹ :=
      inv_matrixPochhammer_comm
        (((Commute.refl A).add_right (Commute.one_right A)).add_left
          ((Commute.one_left _).smul_left (k : ℂ))) k hunit1
    have hd := Matrix.nonsing_inv_mul _ hdetk
    have hr := Matrix.mul_nonsing_inv _ hdetk
    rw [commute_iff_eq]
    calc (A + (k : ℂ) • 1)⁻¹ * (matrixPochhammer (A + 1) k)⁻¹
        = (A + (k : ℂ) • 1)⁻¹ * ((matrixPochhammer (A + 1) k)⁻¹ *
            ((A + (k : ℂ) • 1) * (A + (k : ℂ) • 1)⁻¹)) := by rw [hr, Matrix.mul_one]
      _ = (A + (k : ℂ) • 1)⁻¹ * (((matrixPochhammer (A + 1) k)⁻¹ *
            (A + (k : ℂ) • 1)) * (A + (k : ℂ) • 1)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (A + (k : ℂ) • 1)⁻¹ * (((A + (k : ℂ) • 1) *
            (matrixPochhammer (A + 1) k)⁻¹) * (A + (k : ℂ) • 1)⁻¹) := by rw [h1.symm.eq]
      _ = ((A + (k : ℂ) • 1)⁻¹ * (A + (k : ℂ) • 1)) *
            ((matrixPochhammer (A + 1) k)⁻¹ * (A + (k : ℂ) • 1)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (matrixPochhammer (A + 1) k)⁻¹ * (A + (k : ℂ) • 1)⁻¹ := by
          rw [hd, Matrix.one_mul]
  calc matrixPochhammer A k * (matrixPochhammer (A + 1) k)⁻¹
      = (matrixPochhammer A k * ((A + (k : ℂ) • 1) * (A + (k : ℂ) • 1)⁻¹)) *
          (matrixPochhammer (A + 1) k)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hdetk, Matrix.mul_one]
    _ = (matrixPochhammer A k * (A + (k : ℂ) • 1)) *
          ((A + (k : ℂ) • 1)⁻¹ * (matrixPochhammer (A + 1) k)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (matrixPochhammer A k * (A + (k : ℂ) • 1)) *
          ((matrixPochhammer (A + 1) k)⁻¹ * (A + (k : ℂ) • 1)⁻¹) := by rw [hcinv.eq]
    _ = ((matrixPochhammer A k * (A + (k : ℂ) • 1)) *
          (matrixPochhammer (A + 1) k)⁻¹) * (A + (k : ℂ) • 1)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (A * matrixPochhammer (A + 1) k) * (matrixPochhammer (A + 1) k)⁻¹ *
          (A + (k : ℂ) • 1)⁻¹ := by rw [hkey]
    _ = A * (matrixPochhammer (A + 1) k * (matrixPochhammer (A + 1) k)⁻¹) *
          (A + (k : ℂ) • 1)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * (A + (k : ℂ) • 1)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hdet1, Matrix.mul_one]

end GammaAndPochhammerIdentities

section PochhammerMultiplication

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma paramDivList_eq_map (A : Matrix n n ℂ) (q : ℕ) :
    paramDivList A q = (List.range q).map fun j : ℕ ↦
      ((q : ℂ)⁻¹) • (A + (j : ℂ) • (1 : Matrix n n ℂ)) := by
  rw [paramDivList_def]
  have hcast : ∀ l : List ℕ, (do let a ← l; pure (a : ℂ)) = l.map (Nat.cast : ℕ → ℂ) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg ((a : ℂ) :: ·) ih
  rw [hcast, List.map_map]
  rfl

private lemma ascPochhammer_eval_eq_prod (z : ℂ) (k : ℕ) :
    (ascPochhammer ℂ k).eval z = ∏ j ∈ Finset.range k, (z + (j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private lemma ascPochhammer_eval_add (z : ℂ) (a b : ℕ) :
    (ascPochhammer ℂ (a + b)).eval z =
      (ascPochhammer ℂ a).eval z * (ascPochhammer ℂ b).eval (z + (a : ℂ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, ascPochhammer_succ_eval, ih, ascPochhammer_succ_eval, Nat.cast_add]
    ring

private lemma ascPochhammer_eval_mul (s : ℂ) {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (ascPochhammer ℂ (q * m)).eval s =
      (q : ℂ) ^ (q * m) * ∏ j ∈ Finset.range q, (ascPochhammer ℂ m).eval ((s + (j : ℂ)) / q) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : q * (m + 1) = q * m + q := Nat.mul_succ q m
    rw [hstep, ascPochhammer_eval_add, ih, ascPochhammer_eval_eq_prod]
    have hprod_step : ∏ j ∈ Finset.range q, (s + ((q * m : ℕ) : ℂ) + (j : ℂ)) =
        (q : ℂ) ^ q * ∏ j ∈ Finset.range q, ((s + (j : ℂ)) / q + (m : ℂ)) := by
      have hterm : ∀ j ∈ Finset.range q,
          s + ((q * m : ℕ) : ℂ) + (j : ℂ) = (q : ℂ) * ((s + (j : ℂ)) / q + (m : ℂ)) := by
        intro j _
        push_cast
        field_simp [hq_ne]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range]
    rw [hprod_step]
    calc ((q : ℂ) ^ (q * m) *
          ∏ j ∈ Finset.range q, (ascPochhammer ℂ m).eval ((s + (j : ℂ)) / q)) *
          ((q : ℂ) ^ q * ∏ j ∈ Finset.range q, ((s + (j : ℂ)) / q + (m : ℂ)))
        = ((q : ℂ) ^ (q * m) * (q : ℂ) ^ q) *
            ((∏ j ∈ Finset.range q, (ascPochhammer ℂ m).eval ((s + (j : ℂ)) / q)) *
              ∏ j ∈ Finset.range q, ((s + (j : ℂ)) / q + (m : ℂ))) := by ring
      _ = (q : ℂ) ^ (q * m + q) *
            ∏ j ∈ Finset.range q,
              ((ascPochhammer ℂ m).eval ((s + (j : ℂ)) / q) * ((s + (j : ℂ)) / q + (m : ℂ))) := by
          rw [pow_add, ← Finset.prod_mul_distrib]
      _ = (q : ℂ) ^ (q * m + q) *
            ∏ j ∈ Finset.range q, (ascPochhammer ℂ (m + 1)).eval ((s + (j : ℂ)) / q) := by
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [ascPochhammer_succ_eval]

private lemma list_prod_map_range_eq_finset_prod {R : Type*} [CommMonoid R] (q : ℕ) (f : ℕ → R) :
    ((List.range q).map f).prod = ∏ j ∈ Finset.range q, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, Finset.prod_range_succ]

/-- Pochhammer multiplication identity (`main.tex:160, 279`):
for `q ≥ 1`, `(P)_{qm} = q^{qm} • ∏_{j=0}^{q-1} ((P + j I)/q)_m`. -/
theorem matrixPochhammer_mul_eq (P : Matrix n n ℂ) {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    matrixPochhammer P (q * m) =
      ((q : ℂ) ^ (q * m)) • ((paramDivList P q).map (matrixPochhammer · m)).prod := by
  let lin : ℕ → ℂ[X] := fun j ↦ Polynomial.C ((q : ℂ)⁻¹) * (Polynomial.X + Polynomial.C (j : ℂ))
  let rhsPoly : ℂ[X] :=
    Polynomial.C ((q : ℂ) ^ (q * m)) *
      ((List.range q).map fun j ↦ (ascPochhammer ℂ m).comp (lin j)).prod
  have hpoly : ascPochhammer ℂ (q * m) = rhsPoly := by
    apply Polynomial.funext
    intro s
    rw [ascPochhammer_eval_mul s (by omega) m]
    dsimp only [rhsPoly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_list_prod, List.map_map]
    congr 1
    rw [list_prod_map_range_eq_finset_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [Function.comp_def, lin]
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, inv_mul_eq_div]
  have haeval : Polynomial.aeval P (ascPochhammer ℂ (q * m)) = Polynomial.aeval P rhsPoly :=
    congrArg (Polynomial.aeval P) hpoly
  rw [matrixPochhammer_def, haeval, paramDivList_eq_map, List.map_map]
  dsimp only [rhsPoly]
  rw [map_mul, Polynomial.aeval_C, Algebra.smul_def, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  dsimp only [Function.comp_def, lin]
  rw [Polynomial.aeval_comp, ← matrixPochhammer_def, map_mul, map_add, Polynomial.aeval_C,
    Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Specialization of `matrixPochhammer_mul_eq` to `q = 2` (`main.tex:160`). -/
theorem matrixPochhammer_two_mul (P : Matrix n n ℂ) (m : ℕ) :
    matrixPochhammer P (2 * m) =
      ((2 : ℂ) ^ (2 * m)) •
        (matrixPochhammer ((2⁻¹ : ℂ) • P) m * matrixPochhammer ((2⁻¹ : ℂ) • (P + 1)) m) := by
  have h := matrixPochhammer_mul_eq P (by omega : 1 ≤ 2) m
  rw [paramDivList_two] at h
  simpa using h

/-- Positive stability of every factor `(R + j • 1) / q` in `paramDivList R q`. -/
theorem isPositiveStable_paramDivList_mem {R : Matrix n n ℂ} (hR : IsPositiveStable R)
    {q : ℕ} (hq : 1 ≤ q) (j : ℕ) :
    IsPositiveStable (((q : ℂ)⁻¹) • (R + (j : ℂ) • (1 : Matrix n n ℂ))) := by
  have hqpos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast hq)
  have hR1 : IsPositiveStable (R + (j : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hR (by simp)
  simpa using isPositiveStable_smul_ofReal hR1 hqpos

private lemma commute_list_prod_left {M : Type*} [Monoid M] {l : List M} {y : M}
    (h : ∀ x ∈ l, Commute x y) : Commute l.prod y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_left (ih fun x hx ↦ h x (by simp [hx]))

private lemma list_range_map_prod_mul_eq_one {M : Type*} [Monoid M]
    (N : ℕ) (f g : ℕ → M) (hfg : ∀ j : ℕ, f j * g j = 1)
    (hcomm : ∀ j k : ℕ, Commute (g j) (f k)) :
    ((List.range N).map f).prod * ((List.range N).map g).prod = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    have hc : Commute (((List.range N).map g).prod) (f N) :=
      commute_list_prod_left fun x hx ↦ by
        rw [List.mem_map] at hx
        obtain ⟨j, _, rfl⟩ := hx
        exact hcomm j N
    calc (((List.range N).map f).prod * f N) * (((List.range N).map g).prod * g N)
        = ((List.range N).map f).prod * ((f N * ((List.range N).map g).prod) * g N) := by
          simp only [mul_assoc]
      _ = ((List.range N).map f).prod * ((((List.range N).map g).prod * f N) * g N) := by
          rw [hc.symm.eq]
      _ = (((List.range N).map f).prod * ((List.range N).map g).prod) * (f N * g N) := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih, hfg N, mul_one]

/-- Inverse Pochhammer multiplication identity for positive stable `R` and `1 ≤ q`. -/
theorem inv_paramDivList_prod_eq {R : Matrix n n ℂ} (hR : IsPositiveStable R) {q : ℕ}
    (hq : 1 ≤ q) (m : ℕ) :
    ((paramDivList R q).map (fun Q ↦ (matrixPochhammer Q m)⁻¹)).prod =
      ((q : ℂ) ^ (q * m)) • (matrixPochhammer R (q * m))⁻¹ := by
  let f : ℕ → Matrix n n ℂ := fun j ↦
    matrixPochhammer (((q : ℂ)⁻¹) • (R + (j : ℂ) • (1 : Matrix n n ℂ))) m
  let g : ℕ → Matrix n n ℂ := fun j ↦ (f j)⁻¹
  have hunit_each : ∀ j : ℕ, IsUnit (f j) := fun j ↦
    isUnit_matrixPochhammer_of_isPositiveStable (isPositiveStable_paramDivList_mem hR hq j) m
  have hfg : ∀ j : ℕ, f j * g j = 1 := fun j ↦
    Matrix.mul_nonsing_inv (f j) ((Matrix.isUnit_iff_isUnit_det _).mp (hunit_each j))
  have hcomm_gf : ∀ j k : ℕ, Commute (g j) (f k) := fun j k ↦ by
    have h1 : Commute (((q : ℂ)⁻¹) • (R + (k : ℂ) • (1 : Matrix n n ℂ)))
        (((q : ℂ)⁻¹) • (R + (j : ℂ) • (1 : Matrix n n ℂ))) := by
      refine Commute.smul_left (Commute.smul_right ?_ _) _
      exact ((Commute.refl R).add_right ((Commute.one_right R).smul_right _)).add_left
        ((Commute.one_left _).smul_left _)
    exact (inv_matrixPochhammer_comm
      (matrixPochhammer_comm h1.symm m).symm m (hunit_each j)).symm
  have hmul : ((paramDivList R q).map (matrixPochhammer · m)).prod *
      ((paramDivList R q).map (fun Q ↦ (matrixPochhammer Q m)⁻¹)).prod = 1 := by
    rw [paramDivList_eq_map, List.map_map, List.map_map]
    exact list_range_map_prod_mul_eq_one q f g hfg hcomm_gf
  have hq_ne : ((q : ℂ) ^ (q * m)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hprod_eq : matrixPochhammer R (q * m) *
      ((((q : ℂ) ^ (q * m))⁻¹) •
        ((paramDivList R q).map (fun Q ↦ (matrixPochhammer Q m)⁻¹)).prod) = 1 := by
    rw [matrixPochhammer_mul_eq R hq m, smul_mul_smul_comm, mul_inv_cancel₀ hq_ne, one_smul, hmul]
  have hinv := (Matrix.inv_eq_right_inv hprod_eq).symm
  rw [← hinv, smul_smul, mul_inv_cancel₀ hq_ne, one_smul]

end PochhammerMultiplication

section IntegralRepresentations

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma integrable_finset_sum_aux {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_restrict {ι α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, (∑ i ∈ s, f i a) ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have h1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have h2 : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ :=
      integrable_finset_sum_aux s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add h1 h2, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma matrixPow_eq_holoCalc_rightHalf {P : Matrix n n ℂ} (hP : IsPositiveStable P)
    {x : ℝ} (hx : 0 < x) :
    matrixPow (x : ℂ) (P - 1) =
      Matrix.holoCalc {z : ℂ | 0 < z.re} (fun s ↦ (x : ℂ) ^ (s - 1)) P := by
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hPU : spectrum ℂ P ⊆ {z : ℂ | 0 < z.re} := (isPositiveStable_def P).mp hP
  have hsub_calc : Matrix.analyticCalc (fun s ↦ s - 1) P = P - 1 := by
    have hp : (fun s : ℂ ↦ s - 1) = fun s ↦ (Polynomial.X - 1 : ℂ[X]).eval s := by ext s; simp
    rw [hp, Matrix.analyticCalc_polynomial, map_sub, Polynomial.aeval_X, map_one]
  have hcomp : Matrix.analyticCalc (fun w : ℂ ↦ (x : ℂ) ^ w) (P - 1) =
      Matrix.analyticCalc (fun s : ℂ ↦ (x : ℂ) ^ (s - 1)) P := by
    rw [← hsub_calc]
    refine (Matrix.analyticCalc_comp ?_ ?_).symm
    · exact fun s _ ↦ ((differentiable_id (𝕜 := ℂ)).sub_const 1).analyticAt s
    · exact fun s _ ↦ (Differentiable.const_cpow differentiable_id (Or.inl hx_ne)).analyticAt
        (s - 1)
  have hdiff : DifferentiableOn ℂ (fun s : ℂ ↦ (x : ℂ) ^ (s - 1)) {z : ℂ | 0 < z.re} :=
    (Differentiable.const_cpow ((differentiable_id (𝕜 := ℂ)).sub_const 1)
      (Or.inl hx_ne)).differentiableOn
  rw [matrixPow_eq_analyticCalc hx_ne (P - 1), hcomp, Matrix.analyticCalc_eq_holoCalc hU hPU hdiff]

private lemma integral_Ioi_cycle_integral_gamma {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (C : TauCeti.Contour.Cycle)
    (hCU : C.IsIn {z : ℂ | 0 < z.re}) (R : ℂ → F) (hR_cont : ContinuousOn R C.trace) :
    (∫ t in Set.Ioi (0 : ℝ), TauCeti.Contour.Cycle.integral
        (fun s ↦ (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) • R s) C) =
      TauCeti.Contour.Cycle.integral (fun s ↦ Complex.Gamma s • R s) C := by
  by_cases hC_empty : (FreeAbelianGroup.support C) = ∅
  · have hC0 : C = 0 := FreeAbelianGroup.support_eq_empty.mp hC_empty
    simp [hC0]
  have hsupp_ne : (FreeAbelianGroup.support C).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hC_empty
  have htrace_ne : C.trace.Nonempty := by
    obtain ⟨γ, hγ⟩ := hsupp_ne
    exact ⟨γ γ.a, TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, γ.a, left_mem_uIcc, rfl⟩⟩
  have htrace_comp : IsCompact C.trace := TauCeti.Contour.Cycle.isCompact_trace C
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    htrace_comp.exists_isMinOn htrace_ne Complex.continuous_re.continuousOn
  obtain ⟨s_max, _, hs_max⟩ :=
    htrace_comp.exists_isMaxOn htrace_ne Complex.continuous_re.continuousOn
  obtain ⟨MR₀, hMR₀⟩ := htrace_comp.exists_bound_of_continuousOn hR_cont
  let a : ℝ := s_min.re
  let b : ℝ := s_max.re
  let MR : ℝ := max MR₀ 0
  have ha_pos : 0 < a := TauCeti.Contour.Cycle.isIn_iff.mp hCU hs_min_mem
  have ha_le_b : a ≤ b := hs_max hs_min_mem
  have hb_pos : 0 < b := ha_pos.trans_le ha_le_b
  have hint_prod : ∀ γ ∈ FreeAbelianGroup.support C,
      Integrable (Function.uncurry fun u t : ℝ ↦
        (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u))
        ((volume.restrict (Set.uIoc γ.a γ.b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    intro γ hγ
    let f1 : ℝ → ℝ := fun u ↦ MR * ‖deriv γ u‖
    let f2 : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ (a - 1) + Real.exp (-t) * t ^ (b - 1)
    have hf1_int : Integrable f1 (volume.restrict (Set.uIoc γ.a γ.b)) :=
      (γ.intervalIntegrable_deriv.norm.def').const_mul MR
    have hf2_int : Integrable f2 (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (Real.GammaIntegral_convergent ha_pos).add (Real.GammaIntegral_convergent hb_pos)
    have hdom : Integrable (fun p : ℝ × ℝ ↦ f1 p.1 * f2 p.2)
        ((volume.restrict (Set.uIoc γ.a γ.b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hf1_int.mul_prod hf2_int
    refine hdom.mono' ?_ ?_
    · have hm_deriv : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv γ p.1)
          ((volume.restrict (Set.uIoc γ.a γ.b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        γ.intervalIntegrable_deriv.def'.aestronglyMeasurable.comp_fst
      have hcont_R : ContinuousOn (fun u : ℝ ↦ R (γ u)) (Set.uIoc γ.a γ.b) := by
        refine hR_cont.comp (γ.continuousOn.mono Set.uIoc_subset_uIcc) fun u hu ↦ ?_
        exact TauCeti.Contour.Cycle.mem_trace_iff.mpr
          ⟨γ, hγ, u, Set.uIoc_subset_uIcc hu, rfl⟩
      have hm_R : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ R (γ p.1))
          ((volume.restrict (Set.uIoc γ.a γ.b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        (hcont_R.aestronglyMeasurable measurableSet_uIoc).comp_fst
      have hcont_pow : ContinuousOn
          (fun p : ℝ × ℝ ↦ (((Real.exp (-p.2) : ℝ) : ℂ) * (p.2 : ℂ) ^ (γ p.1 - 1)))
          (Set.uIoc γ.a γ.b ×ˢ Set.Ioi (0 : ℝ)) := by
        have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((Real.exp (-p.2) : ℝ) : ℂ))
            (Set.uIoc γ.a γ.b ×ˢ Set.Ioi (0 : ℝ)) :=
          ((Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).comp continuous_snd).continuousOn
        have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (γ p.1 - 1))
            (Set.uIoc γ.a γ.b ×ˢ Set.Ioi (0 : ℝ)) := by
          refine ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_snd).continuousOn
            ?_ fun p hp ↦ Complex.ofReal_mem_slitPlane.mpr hp.2
          exact ((γ.continuousOn.mono Set.uIoc_subset_uIcc).comp continuousOn_fst
            Set.mapsTo_fst_prod).sub continuousOn_const
        exact h1.mul h2
      have hm_pow : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (((Real.exp (-p.2) : ℝ) : ℂ) * (p.2 : ℂ) ^ (γ p.1 - 1)))
          ((volume.restrict (Set.uIoc γ.a γ.b)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        exact hcont_pow.aestronglyMeasurable (measurableSet_uIoc.prod measurableSet_Ioi)
      exact (hm_deriv.mul hm_pow).smul hm_R
    · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_uIoc.prod measurableSet_Ioi)]
      filter_upwards with p hp
      have hp1 : p.1 ∈ Set.uIcc γ.a γ.b := Set.uIoc_subset_uIcc hp.1
      have hp_trace : γ p.1 ∈ C.trace :=
        TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, p.1, hp1, rfl⟩
      have ha_le : a ≤ (γ p.1).re := hs_min hp_trace
      have hb_le : (γ p.1).re ≤ b := hs_max hp_trace
      have hMR_le : ‖R (γ p.1)‖ ≤ MR := (hMR₀ (γ p.1) hp_trace).trans (le_max_left _ _)
      have ht_pos : 0 < p.2 := hp.2
      have hpow_le : (p.2 : ℝ) ^ ((γ p.1).re - 1) ≤ (p.2 : ℝ) ^ (a - 1) + (p.2 : ℝ) ^ (b - 1) := by
        rcases le_or_gt p.2 1 with ht1 | ht1
        · have h1 :=
            Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 (by linarith : a - 1 ≤ (γ p.1).re - 1)
          exact h1.trans (le_add_of_nonneg_right (Real.rpow_nonneg ht_pos.le _))
        · have h1 := Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith : (γ p.1).re - 1 ≤ b - 1)
          exact h1.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht_pos.le _))
      dsimp only [Function.uncurry, f1, f2]
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos,
        Complex.sub_re, Complex.one_re]
      calc (‖deriv γ p.1‖ * (Real.exp (-p.2) * (p.2 : ℝ) ^ ((γ p.1).re - 1))) * ‖R (γ p.1)‖
          ≤ (‖deriv γ p.1‖ * (Real.exp (-p.2) * ((p.2 : ℝ) ^ (a - 1) + (p.2 : ℝ) ^ (b - 1)))) *
              MR := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le
              (Real.exp_pos _).le) (norm_nonneg _)) hMR_le (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le
                (add_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg ht_pos.le _))))
        _ = (MR * ‖deriv γ p.1‖) *
              (Real.exp (-p.2) * p.2 ^ (a - 1) + Real.exp (-p.2) * p.2 ^ (b - 1)) := by ring
  have hLHS_sum :
      TauCeti.Contour.Cycle.integral (fun s ↦ Complex.Gamma s • R s) C =
        ∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℂ) •
          ∫ u in γ.a..γ.b, ∫ t in Set.Ioi (0 : ℝ),
            (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u) := by
    rw [TauCeti.Contour.Cycle.integral_eq_sum_support]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℂ]
    congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have hu_trace : γ u ∈ C.trace := TauCeti.Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, u, hu, rfl⟩
    have hu_pos : 0 < (γ u).re := TauCeti.Contour.Cycle.isIn_iff.mp hCU hu_trace
    rw [Complex.Gamma_eq_integral hu_pos, Complex.GammaIntegral]
    let L_u : ℂ →L[ℂ] F :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight (deriv γ u • R (γ u))
    have hL_comm := L_u.integral_comp_comm (Complex.GammaIntegral_convergent hu_pos)
    have hcongr_u :
        (fun t : ℝ ↦ L_u (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) =
        fun t : ℝ ↦ (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) •
          R (γ u) := by
      ext t
      dsimp only [L_u, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
      rw [smul_smul, mul_comm (deriv γ u)]
    rw [← hcongr_u, hL_comm]
    dsimp only [L_u, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [smul_comm (deriv γ u), smul_smul]
  have hRHS_sum :
      (∫ t in Set.Ioi (0 : ℝ),
        TauCeti.Contour.Cycle.integral
          (fun s ↦ (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) • R s) C) =
      ∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℂ) •
        ∫ t in Set.Ioi (0 : ℝ), ∫ u in γ.a..γ.b,
          (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u) := by
    have hcongr_cycle : ∀ t : ℝ,
        TauCeti.Contour.Cycle.integral
          (fun s ↦ (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) • R s) C =
        ∑ γ ∈ FreeAbelianGroup.support C, (FreeAbelianGroup.coeff γ C : ℂ) •
          ∫ u in γ.a..γ.b,
            (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u) := by
      intro t
      rw [TauCeti.Contour.Cycle.integral_eq_sum_support]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [← Int.cast_smul_eq_zsmul ℂ]
      congr 1
      exact intervalIntegral.integral_congr fun u _ ↦ smul_smul _ _ _
    simp_rw [hcongr_cycle]
    have hint_each : ∀ γ ∈ FreeAbelianGroup.support C,
        Integrable (fun t : ℝ ↦ (FreeAbelianGroup.coeff γ C : ℂ) • ∫ u in γ.a..γ.b,
          (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
      intro γ hγ
      have hprod := (hint_prod γ hγ).integral_prod_right
      have hint_int : Integrable (fun t : ℝ ↦ ∫ u in γ.a..γ.b,
            (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        rcases le_total γ.a γ.b with hab | hab
        · simpa only [Function.uncurry_apply_pair, intervalIntegral.integral_of_le hab, hab,
            Set.uIoc_of_le] using hprod
        · have hprod_ge : Integrable (fun t : ℝ ↦ ∫ u in Set.Ioc γ.b γ.a,
                (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u))
              (volume.restrict (Set.Ioi (0 : ℝ))) := by
            simpa only [Function.uncurry_apply_pair, Set.uIoc_of_ge hab] using hprod
          have hneg : Integrable (fun t : ℝ ↦ -∫ u in Set.Ioc γ.b γ.a,
                (deriv γ u * (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (γ u - 1))) • R (γ u))
              (volume.restrict (Set.Ioi (0 : ℝ))) := hprod_ge.neg
          simpa only [intervalIntegral.integral_of_ge hab] using hneg
      exact Integrable.smul (FreeAbelianGroup.coeff γ C : ℂ) hint_int
    rw [integral_finset_sum_restrict _ hint_each]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact MeasureTheory.integral_smul _ _
  rw [hLHS_sum, hRHS_sum]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  congr 1
  exact (MeasureTheory.intervalIntegral_integral_swap (hint_prod γ hγ)).symm

/-- Euler integral representation for `matrixGamma P` when `P` is positive stable
(`main.tex:125`). -/
theorem matrixGamma_eq_integral {P : Matrix n n ℂ} (hP : IsPositiveStable P) :
    matrixGamma P =
      ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ) := by
  rcases isEmpty_or_nonempty n with _ | _
  · exact Subsingleton.elim _ _
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hPU : spectrum ℂ P ⊆ U := (isPositiveStable_def P).mp hP
  have hG_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz ↦ by
    refine (Complex.differentiableAt_Gamma z fun m heq ↦ ?_).differentiableWithinAt
    have hre : 0 < z.re := hz
    rw [heq, Complex.neg_re, Complex.natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  let E := EuclideanSpace ℂ n
  let Φ := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  let T : E →L[ℂ] E := Φ P
  have hTU : spectrum ℂ T ⊆ U := by
    change spectrum ℂ (Φ.toAlgEquiv P) ⊆ U
    rwa [AlgEquiv.spectrum_eq Φ.toAlgEquiv P]
  obtain ⟨C, hC, hnull, hw⟩ :=
    (spectrum.isCompact T).exists_cycle_windingNumber_eq_one hU hTU
  have hCU : C.IsIn U :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦ (TauCeti.Contour.Cycle.isIn_iff.mp hC hz).1
  have hC_res : C.IsIn (resolventSet ℂ T) :=
    TauCeti.Contour.Cycle.isIn_iff.mpr fun _ hz ↦
      spectrum.notMem_iff.mp (TauCeti.Contour.Cycle.isIn_iff.mp hC hz).2
  let R : ℂ → (E →L[ℂ] E) := _root_.resolvent T
  have hR_cont : ContinuousOn R C.trace := TauCeti.Contour.Cycle.continuousOn_resolvent hC_res
  apply EquivLike.injective Φ
  let Φ_R : Matrix n n ℂ →L[ℝ] (E →L[ℂ] E) :=
    { toLinearMap := Φ.toAlgEquiv.toLinearMap.restrictScalars ℝ
      cont := LinearMap.continuous_of_finiteDimensional _ }
  have hRHS_clm : Φ (∫ t in Set.Ioi (0 : ℝ),
        (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Φ (matrixPow (t : ℂ) (P - 1)) := by
    have h := Φ_R.integral_comp_comm (integrableOn_matrixGamma hP)
    simpa [Φ_R] using h.symm
  let U' : TopologicalSpace.Opens ℂ := ⟨U, hU⟩
  have hRHS_cycle :
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) • Φ (matrixPow (t : ℂ) (P - 1))) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∫ t in Set.Ioi (0 : ℝ),
          TauCeti.Contour.Cycle.integral
            (fun s ↦ (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) • R s) C := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ Real.exp (-t) • Φ (matrixPow (t : ℂ) (P - 1)))
        (fun t : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral
            (fun s ↦ (((Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) • R s) C)
        (Set.Ioi (0 : ℝ)) := by
      intro t ht
      dsimp only
      have ht_pos : 0 < t := ht
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      have hdiff_t : DifferentiableOn ℂ (fun s : ℂ ↦ (t : ℂ) ^ (s - 1)) U :=
        (Differentiable.const_cpow ((differentiable_id (𝕜 := ℂ)).sub_const 1)
          (Or.inl ht_ne)).differentiableOn
      have hpow_cyc : Φ (matrixPow (t : ℂ) (P - 1)) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          TauCeti.Contour.Cycle.integral (fun s ↦ (t : ℂ) ^ (s - 1) • R s) C := by
        rw [matrixPow_eq_holoCalc_rightHalf hP ht_pos,
          Matrix.toEuclideanCLM_holoCalc_eq hU hPU hdiff_t,
          TauCeti.holomorphicCalculusOn_eq_integral T U' hTU _ C hC hnull hw]
        congr 1
        refine TauCeti.Contour.Cycle.integral_congr fun s hs ↦ ?_
        have hsU : s ∈ U := TauCeti.Contour.Cycle.isIn_iff.mp hCU hs
        rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨s, hsU⟩,
          TauCeti.HolomorphicFunctions.of_apply]
      rw [hpow_cyc]
      have hsmul_c : Real.exp (-t) • ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            TauCeti.Contour.Cycle.integral (fun s ↦ (t : ℂ) ^ (s - 1) • R s) C) =
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
            (((Real.exp (-t) : ℝ) : ℂ) •
              TauCeti.Contour.Cycle.integral (fun s ↦ (t : ℂ) ^ (s - 1) • R s) C) := by
        have hcoe : Real.exp (-t) •
              TauCeti.Contour.Cycle.integral (fun s ↦ (t : ℂ) ^ (s - 1) • R s) C =
            ((Real.exp (-t) : ℝ) : ℂ) •
              TauCeti.Contour.Cycle.integral (fun s ↦ (t : ℂ) ^ (s - 1) • R s) C := by
          rw [← smul_one_smul ℂ (Real.exp (-t)) _]
          congr 1
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [smul_comm, hcoe]
      rw [hsmul_c]
      congr 1
      rw [← TauCeti.Contour.Cycle.integral_smul]
      refine TauCeti.Contour.Cycle.integral_congr fun s _ ↦ ?_
      rw [smul_smul]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_smul]
  have hLHS_cycle : Φ (matrixGamma P) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      TauCeti.Contour.Cycle.integral (fun s ↦ Complex.Gamma s • R s) C := by
    rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc hU hPU hG_diff,
      Matrix.toEuclideanCLM_holoCalc_eq hU hPU hG_diff,
      TauCeti.holomorphicCalculusOn_eq_integral T U' hTU _ C hC hnull hw]
    congr 1
    refine TauCeti.Contour.Cycle.integral_congr fun s hs ↦ ?_
    have hsU : s ∈ U := TauCeti.Contour.Cycle.isIn_iff.mp hCU hs
    rw [TauCeti.HolomorphicFunctions.extend_apply _ ⟨s, hsU⟩,
      TauCeti.HolomorphicFunctions.of_apply]
  rw [hRHS_clm, hRHS_cycle, hLHS_cycle]
  congr 1
  exact (integral_Ioi_cycle_integral_gamma C hCU R hR_cont).symm

/-- Matrix Beta–Gamma relation (`main.tex:133`):
for commuting positive stable `P, Q`,
`matrixBeta P Q = matrixGamma P * matrixGamma Q * (matrixGamma (P + Q))⁻¹`. -/
theorem matrixBeta_eq_gamma {P Q : Matrix n n ℂ} (hPQ : Commute P Q)
    (hP : IsPositiveStable P) (hQ : IsPositiveStable Q) :
    matrixBeta P Q = matrixGamma P * matrixGamma Q * (matrixGamma (P + Q))⁻¹ := by
  have hPQ_pos : IsPositiveStable (P + Q) := isPositiveStable_add_of_commute hPQ hP hQ
  have hconv := MeasureTheory.integral_posConvolution (integrableOn_matrixGamma hP)
    (integrableOn_matrixGamma hQ) (ContinuousLinearMap.mul ℝ (Matrix n n ℂ))
  simp only [ContinuousLinearMap.mul_apply'] at hconv
  rw [← matrixGamma_eq_integral hP, ← matrixGamma_eq_integral hQ] at hconv
  have hLHS :
      (∫ x in Set.Ioi (0 : ℝ), ∫ t in (0 : ℝ)..x,
        (Real.exp (-t) • matrixPow (t : ℂ) (P - 1)) *
          (Real.exp (-(x - t)) • matrixPow ((x - t : ℝ) : ℂ) (Q - 1))) =
      matrixGamma (P + Q) * matrixBeta P Q := by
    have hcongr_x : Set.EqOn
        (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x,
          (Real.exp (-t) • matrixPow (t : ℂ) (P - 1)) *
            (Real.exp (-(x - t)) • matrixPow ((x - t : ℝ) : ℂ) (Q - 1)))
        (fun x : ℝ ↦
          (Real.exp (-x) • matrixPow (x : ℂ) (P + Q - 1)) * matrixBeta P Q)
        (Set.Ioi (0 : ℝ)) := by
      intro x hx
      dsimp only
      have hx_pos : 0 < x := hx
      have hfactor : ∀ t : ℝ,
          (Real.exp (-t) • matrixPow (t : ℂ) (P - 1)) *
            (Real.exp (-(x - t)) • matrixPow ((x - t : ℝ) : ℂ) (Q - 1)) =
          Real.exp (-x) •
            (matrixPow (t : ℂ) (P - 1) * matrixPow ((x - t : ℝ) : ℂ) (Q - 1)) := fun t ↦ by
        rw [smul_mul_smul_comm, ← Real.exp_add]
        congr 2
        ring
      simp_rw [hfactor, intervalIntegral.integral_smul]
      let g : ℝ → Matrix n n ℂ := fun u ↦
        matrixPow ((x * u : ℝ) : ℂ) (P - 1) * matrixPow ((x * (1 - u) : ℝ) : ℂ) (Q - 1)
      have hcomp := intervalIntegral.integral_comp_div (a := 0) (b := x) g hx_pos.ne'
      rw [zero_div, div_self hx_pos.ne'] at hcomp
      have hcomp' : (∫ t in (0 : ℝ)..x, g (t / x)) = x • ∫ u in (0 : ℝ)..1, g u := hcomp
      have hg_eq : ∀ t : ℝ, g (t / x) =
          matrixPow (t : ℂ) (P - 1) * matrixPow ((x - t : ℝ) : ℂ) (Q - 1) := fun t ↦ by
        dsimp only [g]
        rw [mul_div_cancel₀ _ hx_pos.ne', mul_sub, mul_one, mul_div_cancel₀ _ hx_pos.ne']
      simp_rw [← hg_eq]
      rw [hcomp']
      have hsmul_comm : Real.exp (-x) • (x • ∫ u in (0 : ℝ)..1, g u) =
          Real.exp (-x) • (∫ u in Set.Ioo (0 : ℝ) 1, (x : ℂ) • g u) := by
        congr 1
        rw [← Complex.coe_smul, ← intervalIntegral.integral_smul,
          intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      rw [hsmul_comm]
      have hIoo_congr : Set.EqOn (fun u : ℝ ↦ (x : ℂ) • g u)
          (fun u : ℝ ↦ matrixPow (x : ℂ) (P + Q - 1) *
            (matrixPow (u : ℂ) (P - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)))
          (Set.Ioo (0 : ℝ) 1) := by
        intro u hu
        have hu0 : 0 < u := hu.1
        have h1u : 0 < 1 - u := sub_pos.mpr hu.2
        have hP_mul : matrixPow ((x * u : ℝ) : ℂ) (P - 1) =
            matrixPow (x : ℂ) (P - 1) * matrixPow (u : ℂ) (P - 1) :=
          matrixPow_ofReal_mul hx_pos hu0 (P - 1)
        have hQ_mul : matrixPow ((x * (1 - u) : ℝ) : ℂ) (Q - 1) =
            matrixPow (x : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1) :=
          matrixPow_ofReal_mul hx_pos h1u (Q - 1)
        have hcomm_uQ : Commute (matrixPow (u : ℂ) (P - 1)) (matrixPow (x : ℂ) (Q - 1)) :=
          matrixPow_comm_matrixPow ((hPQ.sub_left (Commute.one_left Q)).sub_right
            (Commute.one_right (P - 1)))
        have hx_smul : (x : ℂ) • (1 : Matrix n n ℂ) = matrixPow (x : ℂ) 1 := by
          have h1 := matrixPow_smul_one (n := n) (Complex.ofReal_ne_zero.mpr hx_pos.ne') 1
          simpa using h1.symm
        have hpow_add : matrixPow (x : ℂ) 1 *
            (matrixPow (x : ℂ) (P - 1) * matrixPow (x : ℂ) (Q - 1)) =
            matrixPow (x : ℂ) (P + Q - 1) := by
          have hcomm1 : Commute (P - 1) (Q - 1) :=
            (hPQ.sub_left (Commute.one_left Q)).sub_right (Commute.one_right _)
          have hcomm2 : Commute (1 : Matrix n n ℂ) (P - 1 + (Q - 1)) := Commute.one_left _
          rw [← matrixPow_add_of_commute (x : ℂ) hcomm1,
            ← matrixPow_add_of_commute (x : ℂ) hcomm2]
          congr 1; abel
        dsimp only [g]
        rw [hP_mul, hQ_mul]
        calc (x : ℂ) • ((matrixPow (x : ℂ) (P - 1) * matrixPow (u : ℂ) (P - 1)) *
              (matrixPow (x : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)))
            = ((x : ℂ) • (1 : Matrix n n ℂ)) *
                ((matrixPow (x : ℂ) (P - 1) * matrixPow (u : ℂ) (P - 1)) *
                  (matrixPow (x : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1))) := by
              rw [smul_mul_assoc, Matrix.one_mul]
          _ = matrixPow (x : ℂ) 1 *
                (matrixPow (x : ℂ) (P - 1) * matrixPow (x : ℂ) (Q - 1)) *
                (matrixPow (u : ℂ) (P - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)) := by
              rw [hx_smul]
              calc matrixPow (x : ℂ) 1 *
                    ((matrixPow (x : ℂ) (P - 1) * matrixPow (u : ℂ) (P - 1)) *
                      (matrixPow (x : ℂ) (Q - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)))
                  = matrixPow (x : ℂ) 1 *
                      (matrixPow (x : ℂ) (P - 1) *
                        ((matrixPow (u : ℂ) (P - 1) * matrixPow (x : ℂ) (Q - 1)) *
                          matrixPow ((1 - u : ℝ) : ℂ) (Q - 1))) := by
                    simp only [Matrix.mul_assoc]
                _ = matrixPow (x : ℂ) 1 *
                      (matrixPow (x : ℂ) (P - 1) *
                        ((matrixPow (x : ℂ) (Q - 1) * matrixPow (u : ℂ) (P - 1)) *
                          matrixPow ((1 - u : ℝ) : ℂ) (Q - 1))) := by
                    rw [hcomm_uQ.eq]
                _ = matrixPow (x : ℂ) 1 *
                      (matrixPow (x : ℂ) (P - 1) * matrixPow (x : ℂ) (Q - 1)) *
                      (matrixPow (u : ℂ) (P - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)) := by
                    simp only [Matrix.mul_assoc]
          _ = matrixPow (x : ℂ) (P + Q - 1) *
                (matrixPow (u : ℂ) (P - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1)) := by
              rw [hpow_add]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hIoo_congr]
      let L_left : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
        ContinuousLinearMap.mul ℝ (Matrix n n ℂ) (matrixPow (x : ℂ) (P + Q - 1))
      have hcomm_L := (L_left.integral_comp_comm (integrableOn_matrixBeta hP hQ)).symm
      change Real.exp (-x) • (∫ u in Set.Ioo (0 : ℝ) 1,
          L_left (matrixPow (u : ℂ) (P - 1) * matrixPow ((1 - u : ℝ) : ℂ) (Q - 1))) =
        (Real.exp (-x) • matrixPow (x : ℂ) (P + Q - 1)) * matrixBeta P Q
      rw [← hcomm_L]
      dsimp only [L_left, ContinuousLinearMap.mul_apply']
      rw [← matrixBeta_def, smul_mul_assoc]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr_x]
    let L_right : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
      (ContinuousLinearMap.mul ℝ (Matrix n n ℂ)).flip (matrixBeta P Q)
    have hcomm_R := (L_right.integral_comp_comm (integrableOn_matrixGamma hPQ_pos)).symm
    change (∫ x in Set.Ioi (0 : ℝ), L_right (Real.exp (-x) • matrixPow (x : ℂ) (P + Q - 1))) =
      matrixGamma (P + Q) * matrixBeta P Q
    rw [← hcomm_R]
    dsimp only [L_right, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    rw [← matrixGamma_eq_integral hPQ_pos]
  have heq : matrixGamma (P + Q) * matrixBeta P Q = matrixGamma P * matrixGamma Q :=
    hLHS.symm.trans hconv
  have hunit : IsUnit (matrixGamma (P + Q)) :=
    isUnit_matrixGamma (isUnit_add_nat_smul_one_of_isPositiveStable hPQ_pos)
  have hdet : IsUnit (matrixGamma (P + Q)).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hcomm_inv : Commute (matrixGamma (P + Q))⁻¹ (matrixGamma P * matrixGamma Q) := by
    rw [matrixGamma_inv_eq_matrixRecipGamma (isUnit_add_nat_smul_one_of_isPositiveStable hPQ_pos)]
    have hc1 : Commute (matrixRecipGamma (P + Q)) P :=
      (matrixRecipGamma_comm ((Commute.refl P).add_right hPQ)).symm
    have hc2 : Commute (matrixRecipGamma (P + Q)) Q :=
      (matrixRecipGamma_comm (hPQ.symm.add_right (Commute.refl Q))).symm
    exact (matrixGamma_comm hc1 (isUnit_add_nat_smul_one_of_isPositiveStable hP)).mul_right
      (matrixGamma_comm hc2 (isUnit_add_nat_smul_one_of_isPositiveStable hQ))
  calc matrixBeta P Q
      = ((matrixGamma (P + Q))⁻¹ * matrixGamma (P + Q)) * matrixBeta P Q := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (matrixGamma (P + Q))⁻¹ * (matrixGamma (P + Q) * matrixBeta P Q) := Matrix.mul_assoc _ _ _
    _ = (matrixGamma (P + Q))⁻¹ * (matrixGamma P * matrixGamma Q) := by rw [heq]
    _ = matrixGamma P * matrixGamma Q * (matrixGamma (P + Q))⁻¹ := hcomm_inv.eq

/-- `matrixBeta P 1 = P⁻¹` for positive stable `P`. -/
theorem matrixBeta_one_right {P : Matrix n n ℂ} (hP : IsPositiveStable P) :
    matrixBeta P 1 = P⁻¹ := by
  have hP_u := isUnit_add_nat_smul_one_of_isPositiveStable hP
  have hG_u := isUnit_matrixGamma hP_u
  have hG_det : IsUnit (matrixGamma P).det := (Matrix.isUnit_iff_isUnit_det _).mp hG_u
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_isPositiveStable hP)
  rw [matrixBeta_eq_gamma (Commute.one_right P) hP isPositiveStable_one, matrixGamma_one,
    Matrix.mul_one, matrixGamma_add_one hP_u]
  have hinv : (P * matrixGamma P)⁻¹ = (matrixGamma P)⁻¹ * P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc (P * matrixGamma P) * ((matrixGamma P)⁻¹ * P⁻¹)
        = P * ((matrixGamma P * (matrixGamma P)⁻¹) * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = P * P⁻¹ := by rw [Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mul]
      _ = 1 := Matrix.mul_nonsing_inv _ hP_det
  rw [hinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mul]

/-- Explicit power integral `\int_0^1 u^{P - I} du = P⁻¹` for positive stable `P`. -/
theorem integral_matrixPow_Ioo_one {P : Matrix n n ℂ} (hP : IsPositiveStable P) :
    ∫ u in Set.Ioo (0 : ℝ) 1, matrixPow (u : ℂ) (P - 1) = P⁻¹ := by
  have heq : matrixBeta P 1 = ∫ u in Set.Ioo (0 : ℝ) 1, matrixPow (u : ℂ) (P - 1) := by
    rw [matrixBeta_def, sub_self]
    simp only [matrixPow_zero_exp, Matrix.mul_one]
  exact heq.symm.trans (matrixBeta_one_right hP)

/-- Beta ratio identity for shifted Pochhammer factors (`main.tex:165, 190`). -/
theorem matrixPochhammer_div_eq_beta {Q R : Matrix n n ℂ} (hQR : Commute Q R)
    (hQ : IsPositiveStable Q) (hRQ : IsPositiveStable (R - Q)) (m : ℕ) :
    matrixPochhammer Q m * (matrixPochhammer R m)⁻¹ =
      matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
        matrixBeta (Q + (m : ℂ) • (1 : Matrix n n ℂ)) (R - Q) := by
  have hR : IsPositiveStable R := by
    have hsum : R = Q + (R - Q) := by abel
    rw [hsum]
    exact isPositiveStable_add_of_commute (hQR.sub_right (Commute.refl Q)) hQ hRQ
  have hQu := isUnit_add_nat_smul_one_of_isPositiveStable hQ
  have hRu := isUnit_add_nat_smul_one_of_isPositiveStable hR
  have hRQu := isUnit_add_nat_smul_one_of_isPositiveStable hRQ
  have hQm : IsPositiveStable (Q + (m : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hQ (by simp)
  have hRm : IsPositiveStable (R + (m : ℂ) • (1 : Matrix n n ℂ)) :=
    isPositiveStable_add_smul_one hR (by simp)
  have hQmu := isUnit_add_nat_smul_one_of_isPositiveStable hQm
  have hRmu := isUnit_add_nat_smul_one_of_isPositiveStable hRm
  have hQ_RQ : Commute (Q + (m : ℂ) • (1 : Matrix n n ℂ)) (R - Q) :=
    (hQR.sub_right (Commute.refl Q)).add_left ((Commute.one_left _).smul_left _)
  have hsum_QR : (Q + (m : ℂ) • (1 : Matrix n n ℂ)) + (R - Q) =
      R + (m : ℂ) • (1 : Matrix n n ℂ) := by abel
  have hbeta := matrixBeta_eq_gamma hQ_RQ hQm hRQ
  rw [hsum_QR] at hbeta
  rw [matrixPochhammer_eq_inv_matrixGamma_mul hQu m,
    matrixPochhammer_eq_inv_matrixGamma_mul hRu m, hbeta]
  have hGRm_det : IsUnit (matrixGamma (R + (m : ℂ) • 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixGamma hRmu)
  have hGRQ_det : IsUnit (matrixGamma (R - Q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixGamma hRQu)
  have hGR_det : IsUnit (matrixGamma R).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixGamma hRu)
  have hinv_Rm : ((matrixGamma R)⁻¹ * matrixGamma (R + (m : ℂ) • 1))⁻¹ =
      (matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma R := by
    refine Matrix.inv_eq_right_inv ?_
    calc ((matrixGamma R)⁻¹ * matrixGamma (R + (m : ℂ) • 1)) *
          ((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma R)
        = (matrixGamma R)⁻¹ *
            ((matrixGamma (R + (m : ℂ) • 1) * (matrixGamma (R + (m : ℂ) • 1))⁻¹) *
              matrixGamma R) := by simp only [Matrix.mul_assoc]
      _ = (matrixGamma R)⁻¹ * matrixGamma R := by
          rw [Matrix.mul_nonsing_inv _ hGRm_det, Matrix.one_mul]
      _ = 1 := Matrix.nonsing_inv_mul _ hGR_det
  rw [hinv_Rm]
  have hc_R_Q : Commute (matrixGamma R) (matrixGamma Q)⁻¹ :=
    inv_matrixGamma_comm (matrixGamma_comm hQR hRu).symm hQu
  have hc_Rm_R : Commute (matrixGamma (R + (m : ℂ) • 1))⁻¹ (matrixGamma R) := by
    have h1 : Commute R (R + (m : ℂ) • 1) :=
      (Commute.refl R).add_right ((Commute.one_right R).smul_right _)
    exact matrixGamma_comm (inv_matrixGamma_comm h1 hRmu).symm hRu
  have hc_GRm_GQm : Commute (matrixGamma (R + (m : ℂ) • 1))⁻¹ (matrixGamma (Q + (m : ℂ) • 1)) := by
    have h1 : Commute (Q + (m : ℂ) • 1) (R + (m : ℂ) • 1) :=
      (hQR.add_right ((Commute.one_right Q).smul_right _)).add_left
        ((Commute.one_left _).smul_left _)
    exact matrixGamma_comm (inv_matrixGamma_comm h1 hRmu).symm hQmu
  have hc_GR_GQm : Commute (matrixGamma R) (matrixGamma (Q + (m : ℂ) • 1)) := by
    have h1 : Commute (Q + (m : ℂ) • 1) R :=
      hQR.add_left ((Commute.one_left R).smul_left _)
    exact matrixGamma_comm (matrixGamma_comm h1 hRu).symm hQmu
  have hc_GRQ_GRQ : (matrixGamma (R - Q))⁻¹ * matrixGamma (R - Q) = 1 :=
    Matrix.nonsing_inv_mul _ hGRQ_det
  have hc_GRQ_Rm : Commute (matrixGamma (R - Q)) (matrixGamma (R + (m : ℂ) • 1))⁻¹ := by
    have h1 : Commute (R + (m : ℂ) • 1) (R - Q) :=
      ((Commute.refl R).sub_right hQR.symm).add_left ((Commute.one_left _).smul_left _)
    exact inv_matrixGamma_comm (matrixGamma_comm h1 hRQu).symm hRmu
  have hc_GRQ_Qm : Commute (matrixGamma (R - Q)) (matrixGamma (Q + (m : ℂ) • 1)) :=
    matrixGamma_comm (matrixGamma_comm hQ_RQ hRQu).symm hQmu
  calc ((matrixGamma Q)⁻¹ * matrixGamma (Q + (m : ℂ) • 1)) *
        ((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma R)
      = (matrixGamma Q)⁻¹ * ((matrixGamma (Q + (m : ℂ) • 1) *
          (matrixGamma (R + (m : ℂ) • 1))⁻¹) * matrixGamma R) := by
          simp only [Matrix.mul_assoc]
    _ = (matrixGamma Q)⁻¹ * (((matrixGamma (R + (m : ℂ) • 1))⁻¹ *
          matrixGamma (Q + (m : ℂ) • 1)) * matrixGamma R) := by
          rw [hc_GRm_GQm.symm.eq]
    _ = (matrixGamma Q)⁻¹ * ((matrixGamma (R + (m : ℂ) • 1))⁻¹ *
          (matrixGamma (Q + (m : ℂ) • 1) * matrixGamma R)) := by
          simp only [Matrix.mul_assoc]
    _ = (matrixGamma Q)⁻¹ * ((matrixGamma (R + (m : ℂ) • 1))⁻¹ *
          (matrixGamma R * matrixGamma (Q + (m : ℂ) • 1))) := by
          rw [hc_GR_GQm.symm.eq]
    _ = ((matrixGamma Q)⁻¹ * ((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma R)) *
          matrixGamma (Q + (m : ℂ) • 1) := by
          simp only [Matrix.mul_assoc]
    _ = ((matrixGamma Q)⁻¹ * (matrixGamma R * (matrixGamma (R + (m : ℂ) • 1))⁻¹)) *
          matrixGamma (Q + (m : ℂ) • 1) := by
          rw [hc_Rm_R.eq]
    _ = (((matrixGamma Q)⁻¹ * matrixGamma R) * (matrixGamma (R + (m : ℂ) • 1))⁻¹) *
          matrixGamma (Q + (m : ℂ) • 1) := by
          simp only [Matrix.mul_assoc]
    _ = ((matrixGamma R * (matrixGamma Q)⁻¹) * (matrixGamma (R + (m : ℂ) • 1))⁻¹) *
          matrixGamma (Q + (m : ℂ) • 1) := by
          rw [hc_R_Q.symm.eq]
    _ = (matrixGamma R * (matrixGamma Q)⁻¹ *
          ((matrixGamma (R - Q))⁻¹ * matrixGamma (R - Q))) *
          ((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma (Q + (m : ℂ) • 1)) := by
          rw [hc_GRQ_GRQ, Matrix.mul_one, Matrix.mul_assoc]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          (((matrixGamma (R - Q) * (matrixGamma (R + (m : ℂ) • 1))⁻¹) *
            matrixGamma (Q + (m : ℂ) • 1))) := by simp only [Matrix.mul_assoc]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          (((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma (R - Q)) *
            matrixGamma (Q + (m : ℂ) • 1)) := by rw [hc_GRQ_Rm.eq]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          ((matrixGamma (R + (m : ℂ) • 1))⁻¹ *
            (matrixGamma (R - Q) * matrixGamma (Q + (m : ℂ) • 1))) := by
          simp only [Matrix.mul_assoc]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          (((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma (Q + (m : ℂ) • 1)) *
            matrixGamma (R - Q)) := by
          simp only [hc_GRQ_Qm.eq, Matrix.mul_assoc]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          ((matrixGamma (Q + (m : ℂ) • 1) * (matrixGamma (R + (m : ℂ) • 1))⁻¹) *
            matrixGamma (R - Q)) := by
          rw [hc_GRm_GQm.eq]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          (matrixGamma (Q + (m : ℂ) • 1) *
            ((matrixGamma (R + (m : ℂ) • 1))⁻¹ * matrixGamma (R - Q))) := by
          simp only [Matrix.mul_assoc]
    _ = matrixGamma R * (matrixGamma Q)⁻¹ * (matrixGamma (R - Q))⁻¹ *
          (matrixGamma (Q + (m : ℂ) • 1) * matrixGamma (R - Q) *
            (matrixGamma (R + (m : ℂ) • 1))⁻¹) := by
          rw [hc_GRQ_Rm.symm.eq]
          simp only [Matrix.mul_assoc]

end IntegralRepresentations

section BlockSpectralBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On `(0, 1)`, `‖matrixPow (u : ℂ) A'‖ ≤ C * u ^ (w.re - ε)` whenever `spectrum ℂ A' ⊆ {w}`
and `0 < ε`. -/
theorem norm_matrixPow_Ioo_le {A' : Matrix n n ℂ} {w : ℂ} (hspec : spectrum ℂ A' ⊆ {w})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      ‖matrixPow (u : ℂ) A'‖ ≤ C * u ^ (w.re - ε) := by
  rcases isEmpty_or_nonempty n with _ | _
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    rw [Subsingleton.elim (matrixPow (u : ℂ) A') 0, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hu.1.le _)
  have hlt : w.re - ε < spectralMinRe A' := by
    rw [spectralMinRe_def]
    obtain ⟨z, hz, hz_eq⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa (-A')
    rw [Matrix.toComplex_complex] at hz
    have hzA : -z ∈ spectrum ℂ A' := (neg_mem_spectrum_neg_iff A' (-z)).mp (by simpa using hz)
    have hzw := Set.mem_singleton_iff.mp (hspec hzA)
    have hneg : Matrix.spectralAbscissa (-A') = -w.re := by
      rw [← hz_eq, ← neg_neg z.re, ← Complex.neg_re z, hzw]
    linarith
  obtain ⟨C, hCpos, hB⟩ := norm_matrixPow_le_Ioc A' hlt
  exact ⟨C, hCpos, fun u hu ↦ hB u ⟨hu.1, hu.2.le⟩⟩

/-- Uniform inverse shift bound `‖(A' + (r : ℂ) • 1)⁻¹‖ ≤ C / (r + 1)` for `r ≥ 0` whenever
`spectrum ℂ A' ⊆ {w}` and `0 < w.re`. -/
theorem norm_add_ofReal_smul_one_inv_le_of_spectrum_singleton {A' : Matrix n n ℂ} {w : ℂ}
    (hspec : spectrum ℂ A' ⊆ {w}) (hw : 0 < w.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r →
      ‖(A' + (r : ℂ) • (1 : Matrix n n ℂ))⁻¹‖ ≤ C / (r + 1) := by
  let ε : ℝ := w.re / 2
  have hε : 0 < ε := half_pos hw
  have hball : spectrum ℂ A' ⊆ Metric.ball w ε :=
    hspec.trans (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hε))
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := norm_holoCalc_ball_le_of_spectrum_subset A' hball
  let c₀ : ℝ := min ε 1
  have hc₀ : 0 < c₀ := lt_min hε zero_lt_one
  refine ⟨K₀ * c₀⁻¹, mul_pos hK₀_pos (inv_pos.mpr hc₀), fun r hr ↦ ?_⟩
  let ψ : ℂ → ℂ := fun s ↦ (s + (r : ℂ))⁻¹
  have hs_re : ∀ s ∈ Metric.ball w ε, ε < s.re := fun s hs ↦ by
    have h1 : (w - s).re ≤ ‖w - s‖ := Complex.re_le_norm _
    have h2 : ‖w - s‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hs
    rw [Complex.sub_re] at h1
    dsimp only [ε] at *; linarith
  have hs_ne : ∀ s ∈ Metric.ball w ε, s + (r : ℂ) ≠ 0 := fun s hs h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [hs_re s hs]
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball w ε) :=
    (differentiableOn_id.add_const (r : ℂ)).inv hs_ne
  have hcalc : Matrix.holoCalc (Metric.ball w ε) ψ A' =
      (A' + (r : ℂ) • (1 : Matrix n n ℂ))⁻¹ := by
    have hpos : IsPositiveStable (A' + (r : ℂ) • (1 : Matrix n n ℂ)) := by
      rw [isPositiveStable_def]
      intro z hz
      have hzs : z - (r : ℂ) ∈ spectrum ℂ A' := by
        have heq : algebraMap ℂ (Matrix n n ℂ) (z - (r : ℂ)) - A' =
            algebraMap ℂ (Matrix n n ℂ) z - (A' + (r : ℂ) • 1) := by
          simp only [Algebra.algebraMap_eq_smul_one, sub_smul]; abel
        rwa [spectrum.mem_iff, heq, ← spectrum.mem_iff]
      have hzw := Set.mem_singleton_iff.mp (hspec hzs)
      have hre : z.re = w.re + r := by
        have := congrArg Complex.re hzw
        simpa [Complex.sub_re, sub_eq_iff_eq_add] using this
      linarith
    have hmul : (A' + (r : ℂ) • (1 : Matrix n n ℂ)) *
        Matrix.holoCalc (Metric.ball w ε) ψ A' = 1 := by
      let add_r : ℂ → ℂ := fun s ↦ s + (r : ℂ)
      have hadd_diff : DifferentiableOn ℂ add_r (Metric.ball w ε) :=
        (differentiable_id.add_const (r : ℂ)).differentiableOn
      have hadd_calc : A' + (r : ℂ) • (1 : Matrix n n ℂ) =
          Matrix.holoCalc (Metric.ball w ε) add_r A' := by
        have hlin : add_r = fun s : ℂ ↦ id s + (r : ℂ) := rfl
        rw [hlin, Matrix.holoCalc_add Metric.isOpen_ball hball differentiableOn_id
            (differentiableOn_const _),
          Matrix.holoCalc_id Metric.isOpen_ball hball,
          Matrix.holoCalc_const (r : ℂ) Metric.isOpen_ball hball]
      rw [hadd_calc, ← Matrix.holoCalc_mul Metric.isOpen_ball hball hadd_diff hψ_diff]
      have hcongr : Set.EqOn (fun s ↦ add_r s * ψ s) (fun _ ↦ 1) (Metric.ball w ε) :=
        fun s hs ↦ mul_inv_cancel₀ (hs_ne s hs)
      rw [Matrix.holoCalc_congr Metric.isOpen_ball hball hcongr,
        Matrix.holoCalc_one Metric.isOpen_ball hball]
    exact (Matrix.inv_eq_right_inv hmul).symm
  have hM : ∀ s ∈ Metric.ball w ε, ‖ψ s‖ ≤ c₀⁻¹ / (r + 1) := fun s hs ↦ by
    have hre_ge : c₀ * (r + 1) ≤ (s + (r : ℂ)).re := by
      rw [Complex.add_re, Complex.ofReal_re]
      have hc1 : c₀ ≤ ε := min_le_left _ _
      have hc2 : c₀ ≤ 1 := min_le_right _ _
      nlinarith [hs_re s hs, hε, hr]
    have hnorm_ge : c₀ * (r + 1) ≤ ‖s + (r : ℂ)‖ := hre_ge.trans (Complex.re_le_norm _)
    have hpos_lhs : 0 < c₀ * (r + 1) := mul_pos hc₀ (by linarith)
    dsimp only [ψ]
    rw [norm_inv]
    calc ‖s + (r : ℂ)‖⁻¹ ≤ (c₀ * (r + 1))⁻¹ := inv_anti₀ hpos_lhs hnorm_ge
      _ = c₀⁻¹ / (r + 1) := by rw [mul_inv, div_eq_mul_inv]
  have hbound :=
    hK₀ ψ hψ_diff (c₀⁻¹ / (r + 1)) (div_nonneg (inv_nonneg.mpr hc₀.le) (by linarith)) hM
  rw [hcalc] at hbound
  exact hbound.trans_eq (by ring)

/-- Beta decay rate `B(a + q m, b) ≤ C * (m + 1) ^ (-b)` for `a > 0, b > 0, q ≥ 1`. -/
theorem beta_shift_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a + (q * m : ℕ) - 1) * (1 - u) ^ (b - 1)) ≤
        C * (m + 1 : ℝ) ^ (-b) := by
  have h_eq : ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) 1, u ^ (a + (q * m : ℕ) - 1) * (1 - u) ^ (b - 1)) =
        Real.Gamma b * (Real.Gamma (a + (q * m : ℕ)) / Real.Gamma (a + b + (q * m : ℕ))) := by
    intro m
    have ham : 0 < a + (q * m : ℕ) := by positivity
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    rw [TauCeti.integral_rpow_mul_one_sub_rpow ham hb, ProbabilityTheory.beta]
    rw [show a + ↑(q * m) + b = a + b + ↑(q * m) by ring]
    ring
  have hc_ratio : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ m : ℕ,
      Real.Gamma (a + (q * m : ℕ)) / Real.Gamma (a + b + (q * m : ℕ)) ≤
        C₁ * ((q * m : ℕ) + 1 : ℝ) ^ (-b) := by
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := norm_ascPochhammer_div_ascPochhammer_uniform
      (isCompact_singleton (x := (0 : ℂ))) (a : ℂ) ((a + b : ℝ) : ℂ) fun s hs k h0 ↦ by
        rw [Set.mem_singleton_iff.mp hs, add_zero] at h0
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    let K : ℝ := (Real.Gamma a / Real.Gamma (a + b)) * C₁
    refine ⟨max K 1, by positivity, fun m ↦ ?_⟩
    have hpoch_id : ∀ r : ℝ, 0 < r → ∀ N : ℕ,
        (ascPochhammer ℝ N).eval r = Real.Gamma (r + N) / Real.Gamma r := fun r hr N ↦ by
      induction N with
      | zero => simp [(Real.Gamma_pos_of_pos hr).ne']
      | succ N ih =>
        rw [ascPochhammer_succ_eval, ih]
        have hrN : r + N ≠ 0 := by positivity
        have hrec := Real.Gamma_add_one hrN
        rw [show r + ((N + 1 : ℕ) : ℝ) = (r + N) + 1 by push_cast; ring, hrec]
        ring
    have h_ratio_eq : Real.Gamma (a + (q * m : ℕ)) / Real.Gamma (a + b + (q * m : ℕ)) =
        (Real.Gamma a / Real.Gamma (a + b)) *
          ((ascPochhammer ℝ (q * m)).eval a / (ascPochhammer ℝ (q * m)).eval (a + b)) := by
      rw [hpoch_id a ha (q * m), hpoch_id (a + b) (by linarith) (q * m)]
      have hg1 : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      have hg2 : Real.Gamma (a + b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      field_simp [hg1, hg2]
    have hcast : ∀ r : ℝ, ((ascPochhammer ℂ (q * m)).eval (r : ℂ)) =
        (((ascPochhammer ℝ (q * m)).eval r : ℝ) : ℂ) := fun r ↦ by
      induction (q * m) with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; rfl
    have hnorm : ‖(ascPochhammer ℂ (q * m)).eval (a : ℂ) /
          (ascPochhammer ℂ (q * m)).eval ((a + b : ℝ) : ℂ)‖ =
        |(ascPochhammer ℝ (q * m)).eval a / (ascPochhammer ℝ (q * m)).eval (a + b)| := by
      rw [hcast a, hcast (a + b), ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    have hle := hC₁ 0 (Set.mem_singleton 0) (q * m)
    simp only [add_zero, Complex.ofReal_re] at hle
    rw [hnorm] at hle
    have hab_re : a - (a + b) = -b := by ring
    rw [hab_re] at hle
    have hnonneg :
        0 ≤ (ascPochhammer ℝ (q * m)).eval a / (ascPochhammer ℝ (q * m)).eval (a + b) := by
      rw [hpoch_id a ha, hpoch_id (a + b) (by linarith)]
      have h1 : 0 < a + (q * m : ℕ) := by positivity
      have h2 : 0 < a + b + (q * m : ℕ) := by positivity
      exact div_nonneg (div_nonneg (Real.Gamma_pos_of_pos h1).le (Real.Gamma_pos_of_pos ha).le)
        (div_nonneg (Real.Gamma_pos_of_pos h2).le (Real.Gamma_pos_of_pos (by linarith)).le)
    have h_abs : (ascPochhammer ℝ (q * m)).eval a / (ascPochhammer ℝ (q * m)).eval (a + b) ≤
        C₁ * ((q * m : ℕ) + 1 : ℝ) ^ (-b) := (le_abs_self _).trans hle
    have hg_nn : 0 ≤ Real.Gamma a / Real.Gamma (a + b) :=
      div_nonneg (Real.Gamma_pos_of_pos ha).le (Real.Gamma_pos_of_pos (by linarith)).le
    calc Real.Gamma (a + (q * m : ℕ)) / Real.Gamma (a + b + (q * m : ℕ))
        = (Real.Gamma a / Real.Gamma (a + b)) *
            ((ascPochhammer ℝ (q * m)).eval a /
              (ascPochhammer ℝ (q * m)).eval (a + b)) := h_ratio_eq
      _ ≤ (Real.Gamma a / Real.Gamma (a + b)) * (C₁ * ((q * m : ℕ) + 1 : ℝ) ^ (-b)) :=
          mul_le_mul_of_nonneg_left h_abs hg_nn
      _ = K * ((q * m : ℕ) + 1 : ℝ) ^ (-b) := by dsimp [K]; ring
      _ ≤ max K 1 * ((q * m : ℕ) + 1 : ℝ) ^ (-b) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hc_ratio
  refine ⟨Real.Gamma b * C₁, mul_pos (Real.Gamma_pos_of_pos hb) hC₁_pos, fun m ↦ ?_⟩
  rw [h_eq m]
  have hpow : ((q * m : ℕ) + 1 : ℝ) ^ (-b) ≤ (m + 1 : ℝ) ^ (-b) := by
    have h1 : (m + 1 : ℝ) ≤ (q * m : ℕ) + 1 := by
      push_cast
      have hqm : m ≤ q * m := Nat.le_mul_of_pos_left m hq
      have : (m : ℝ) ≤ (q : ℝ) * m := by exact_mod_cast hqm
      linarith
    have hneg_b : -b ≤ 0 := by linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg_b
  calc Real.Gamma b * (Real.Gamma (a + (q * m : ℕ)) / Real.Gamma (a + b + (q * m : ℕ)))
      ≤ Real.Gamma b * (C₁ * ((q * m : ℕ) + 1 : ℝ) ^ (-b)) :=
        mul_le_mul_of_nonneg_left (hC₁ m) (Real.Gamma_pos_of_pos hb).le
    _ ≤ Real.Gamma b * (C₁ * (m + 1 : ℝ) ^ (-b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)
          (Real.Gamma_pos_of_pos hb).le
    _ = (Real.Gamma b * C₁) * (m + 1 : ℝ) ^ (-b) := by ring

end BlockSpectralBounds

end Papers.arxiv_2302_14322
