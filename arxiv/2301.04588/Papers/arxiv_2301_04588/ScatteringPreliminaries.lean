module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anvar Reyimberganov, "Integration of the
   nonlinear Schrödinger equation with a self-consistent source and nonzero boundary
   conditions", arXiv:2301.04588v1, https://arxiv.org/abs/2301.04588. Original paper copyright (c)
   2023 Anvar Reyimberganov, CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04588.Defs

/-!
# Section 3: Direct and Inverse Scattering Preliminaries for the Zakharov–Shabat System

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 3
  (`main.tex`, lines 119–300).
- Eq. (10): Equivalence of the operator equation $(L(t) - \xi I)f = 0$
  with the first-order spatial ODE $\partial_x f = U(x, \xi, t) f$ and componentwise systems
  Eqs. (3)–(4).
- Eq. (12): Spatial constancy of the Jost determinant
  $\frac{d}{dx}\det f^\pm(x, \xi, t) = 0$ (`hasDerivAt_det_of_satisfiesSpectralMatAt`,
  `deriv_det_of_satisfiesSpectralMatAt`).
- Eq. (13): Explicit determinant formula
  $\det f^\pm(x, \xi, t) = \frac{2p(\xi - p)}{\rho^2}$ (`det_jostModelMatrix`,
  `det_jostSolution_of_tendsto`).
- Eq. (14): Involution invariance
  $\bar{f}^\pm(x, \xi, t) = \sigma_1 f^\pm(x, \xi, t) \sigma_1$
  (`isInvolutionInvariant_zsSpatialMatrix`, `isInvolutionInvariant_jostModelMatrix`,
  `isInvolutionInvariant_iff_col1_eq_vecInvolution`).
- Eqs. (17)–(19):
  Transition matrix structure
  $S(\xi, t) = \begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$,
  unimodularity $a \bar{a} - b \bar{b} = 1$, and Wronskian representations of $a(\xi, t)$ and
  $b(\xi, t)$ (`isInvolutionInvariant_scatteringMatrix`, `scattering_unimodular`,
  `scatteringCoeff_a_wronskian`, `scatteringCoeff_b_wronskian`).
- Eqs. (24), (25), (27): Bound-state proportionality $\varphi_n = c_n \psi_n$,
  $\bar{\varphi}_n = c_n^* \bar{\psi}_n$, derivative solution $h_n(x, t)$, and Wronskian identity
  $\det(\varphi_n, h_n) = -\frac{2p_n(\xi_n - p_n)}{\rho^2} c_n$ (`vecInvolution_propor`,
  `wronskian_deriv_solution_eq`).
- Uniformization variable $z = \xi + p$ identities (lines 250–266,
  `uniformXi_add_uniformP`, `uniformXi_sq_sub_uniformP_sq`, `uniformXi_inv_symm`,
  `uniformP_inv_symm`).

## Mathematical summary
This module proves all structural identities of the direct and inverse scattering formalism for the
self-adjoint Zakharov–Shabat operator $L(t)$ with nonzero boundary conditions in Section 3 of
`arXiv:2301.04588v1`. All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix

public section
noncomputable section

/-! ### Equivalence of $(L(t) - \xi I)f = 0$ with the first-order spatial systems -/

/-- The Zakharov–Shabat potential matrix satisfies
$i\sigma_3 U(x, \xi, t) + Q(x, t) = \xi I_2$ (Section 3, lines 122–126). -/
theorem pauli3_mul_zsSpatialMatrix_add_potential (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) :
    (I • pauli3) * zsSpatialMatrix u ξ x t + zsPotentialMatrix u x t =
      ξ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pauli3_eq_matrixTwo, zsSpatialMatrix_def, zsPotentialMatrix_def, ← matrixTwo_one,
    matrixTwo_smul, matrixTwo_mul, matrixTwo_add, matrixTwo_smul]
  rw [matrixTwo_inj]
  have hI : I * (-I * ξ) = ξ := by
    calc I * (-I * ξ) = -(I * I) * ξ := by ring
    _ = -(-1) * ξ := by rw [I_mul_I]
    _ = ξ := by ring
  refine ⟨by linear_combination hI, by ring, by ring, by linear_combination hI⟩

/-- For any $2 \times 2$ matrix function $f(x)$,
$(L(t) - \xi I)f(x) = i\sigma_3 (\partial_x f(x) - U(x, \xi, t) f(x))$
(Section 3, Eq. (10)). -/
theorem zsOperatorMat_sub_smul_eq (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    zsOperatorMat u f x t - ξ • f x =
      (I • pauli3) * (entrywiseDeriv f x - zsSpatialMatrix u ξ x t * f x) := by
  have hkey := congrArg (fun M ↦ M * f x) (pauli3_mul_zsSpatialMatrix_add_potential u ξ x t)
  simp only [add_mul, Matrix.mul_assoc, smul_mul_assoc, one_mul] at hkey
  rw [zsOperatorMat_def, Matrix.mul_sub, smul_mul_assoc, smul_mul_assoc, ← hkey]
  abel

/-- Multiplication by $i\sigma_3$ on the left is injective because
$(i\sigma_3)(-i\sigma_3) = I_2$. -/
theorem mul_pauli3_eq_zero_iff (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (I • pauli3) * M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hmul := congrArg (fun X ↦ ((-I) • pauli3) * X) h
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc, smul_mul_smul_comm, pauli3_mul_pauli3] at hmul
    have hI : (-I * I : ℂ) = 1 := by
      calc -I * I = -(I * I) := by ring
      _ = 1 := by rw [I_mul_I]; ring
    rw [hI, one_smul, one_mul] at hmul
    exact hmul
  · intro h
    rw [h, Matrix.mul_zero]

/-- A $2 \times 2$ matrix function $f$ solves $(L(t) - \xi I)f = 0$ (Eq. (10)) if and only if
it is entrywise differentiable and $\partial_x f(x) = U(x, \xi, t) f(x)$. -/
theorem satisfiesSpectralMatAt_iff_entrywiseDeriv (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    SatisfiesSpectralMatAt u ξ f x t ↔
      (∀ i j, DifferentiableAt ℝ (fun y ↦ f y i j) x) ∧
        entrywiseDeriv f x = zsSpatialMatrix u ξ x t * f x := by
  rw [satisfiesSpectralMatAt_iff, zsOperatorMat_sub_smul_eq, mul_pauli3_eq_zero_iff, sub_eq_zero]

/-- Equivalence of `SatisfiesSpectralMatAt` with `HasEntryDerivAt f (U(x, \xi, t) * f x) x`. -/
theorem satisfiesSpectralMatAt_iff_hasEntryDerivAt (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    SatisfiesSpectralMatAt u ξ f x t ↔
      HasEntryDerivAt f (zsSpatialMatrix u ξ x t * f x) x := by
  rw [satisfiesSpectralMatAt_iff_entrywiseDeriv]
  constructor
  · rintro ⟨hdiff, heq⟩
    rw [← heq]
    exact hasEntryDerivAt_entrywiseDeriv hdiff
  · intro h
    refine ⟨fun i j ↦ (h.apply i j).differentiableAt, h.entrywiseDeriv_eq⟩

/-- Vector form of $(L(t) - \xi I)f = 0$: equivalence of `SatisfiesSpectralVecAt` (Eq. (3))
with `zsOperatorVec u f x t = ξ • f x`. -/
theorem satisfiesSpectralVecAt_iff_operator (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesSpectralVecAt u ξ f x t ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        zsOperatorVec u f x t = ξ • f x := by
  rw [satisfiesSpectralVecAt_iff, zsOperatorVec_def]
  refine and_congr_right fun _ ↦ ?_
  rw [vecTwo_ext_iff, vecTwo_zero, vecTwo_one, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · linear_combination I * h0 - (ξ * f x 0) * I_mul_I
    · linear_combination -I * h1 - (ξ * f x 1) * I_mul_I
  · rintro ⟨h0, h1⟩
    constructor
    · linear_combination -I * h0 + (deriv (fun y ↦ f y 0) x - star (u x t) * f x 1) * I_mul_I
    · linear_combination I * h1 - (u x t * f x 0 - deriv (fun y ↦ f y 1) x) * I_mul_I

/-- Componentwise derivative form of `SatisfiesSpectralVecAt` (Eq. (3)):
$\partial_x f_1 = -i\xi f_1 + u^* f_2$ and $\partial_x f_2 = u f_1 + i\xi f_2$. -/
theorem satisfiesSpectralVecAt_iff_deriv_eq (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesSpectralVecAt u ξ f x t ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ f y i) x) ∧
        deriv (fun y ↦ f y 0) x = -I * ξ * f x 0 + star (u x t) * f x 1 ∧
        deriv (fun y ↦ f y 1) x = u x t * f x 0 + I * ξ * f x 1 := by
  rw [satisfiesSpectralVecAt_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- Componentwise derivative form of `SatisfiesAdjointSpectralVecAt` (Eq. (4)):
$\partial_x g_1 = i\xi g_1 + u g_2$ and $\partial_x g_2 = u^* g_1 - i\xi g_2$. -/
theorem satisfiesAdjointSpectralVecAt_iff_deriv_eq (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (g : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt u ξ g x t ↔
      (∀ i, DifferentiableAt ℝ (fun y ↦ g y i) x) ∧
        deriv (fun y ↦ g y 0) x = I * ξ * g x 0 + u x t * g x 1 ∧
        deriv (fun y ↦ g y 1) x = star (u x t) * g x 0 - I * ξ * g x 1 := by
  rw [satisfiesAdjointSpectralVecAt_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linear_combination h0, by linear_combination h1⟩

/-- A vector $G$ solves the adjoint spectral system Eq. (4) if and only if $\sigma_1 G$ solves
the primary spectral system Eq. (3) (used in Eq. (35), $G_n = \beta_n \sigma_1 \varphi_n$). -/
theorem satisfiesAdjointSpectralVecAt_pauli1_iff (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (φ : ℝ → Fin 2 → ℂ) (x t : ℝ) :
    SatisfiesAdjointSpectralVecAt u ξ (fun y ↦ pauli1 *ᵥ φ y) x t ↔
      SatisfiesSpectralVecAt u ξ φ x t := by
  have h0 : (fun y ↦ (pauli1 *ᵥ φ y) 0) = fun y ↦ φ y 1 := by
    funext y
    conv_lhs => rw [← eta_vecTwo (φ y), pauli1_mulVec_vecTwo, vecTwo_zero]
  have h1 : (fun y ↦ (pauli1 *ᵥ φ y) 1) = fun y ↦ φ y 0 := by
    funext y
    conv_lhs => rw [← eta_vecTwo (φ y), pauli1_mulVec_vecTwo, vecTwo_one]
  rw [satisfiesAdjointSpectralVecAt_iff, satisfiesSpectralVecAt_iff, h0, h1]
  have hx0 : (pauli1 *ᵥ φ x) 0 = φ x 1 := congrFun h0 x
  have hx1 : (pauli1 *ᵥ φ x) 1 = φ x 0 := congrFun h1 x
  rw [hx0, hx1]
  constructor
  · rintro ⟨hdiff, heq1, heq0⟩
    refine ⟨fun i ↦ ?_, by linear_combination heq0, by linear_combination heq1⟩
    fin_cases i
    · simpa [h1] using hdiff 1
    · simpa [h0] using hdiff 0
  · rintro ⟨hdiff, heq0, heq1⟩
    refine ⟨fun i ↦ ?_, by linear_combination heq1, by linear_combination heq0⟩
    fin_cases i
    · simpa [h0] using hdiff 1
    · simpa [h1] using hdiff 0

/-- A $2 \times 2$ matrix function $f$ solves Eq. (10) if and only if
both of its columns solve Eq. (3). -/
theorem satisfiesSpectralMatAt_iff_cols (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ) :
    SatisfiesSpectralMatAt u ξ f x t ↔
      SatisfiesSpectralVecAt u ξ (fun y ↦ col0 (f y)) x t ∧
        SatisfiesSpectralVecAt u ξ (fun y ↦ col1 (f y)) x t := by
  rw [satisfiesSpectralMatAt_iff_entrywiseDeriv, satisfiesSpectralVecAt_iff_deriv_eq,
    satisfiesSpectralVecAt_iff_deriv_eq]
  rw [← eta_matrixTwo (entrywiseDeriv f x), ← eta_matrixTwo (f x), zsSpatialMatrix_def,
    matrixTwo_mul, matrixTwo_inj]
  simp only [entrywiseDeriv_apply, col0_zero, col0_one, col1_zero, col1_one,
    matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one]
  constructor
  · rintro ⟨hdiff, h00, h01, h10, h11⟩
    refine ⟨⟨fun i ↦ ?_, h00, h10⟩, ⟨fun i ↦ ?_, h01, h11⟩⟩
    · fin_cases i
      · simpa only [Fin.zero_eta, col0_zero] using hdiff 0 0
      · simpa only [Fin.mk_one, col0_one] using hdiff 1 0
    · fin_cases i
      · simpa only [Fin.zero_eta, col1_zero] using hdiff 0 1
      · simpa only [Fin.mk_one, col1_one] using hdiff 1 1
  · rintro ⟨⟨hd0, h00, h10⟩, ⟨hd1, h01, h11⟩⟩
    refine ⟨fun i j ↦ ?_, h00, h01, h10, h11⟩
    fin_cases i <;> fin_cases j
    · simpa only [Fin.zero_eta, col0_zero] using hd0 0
    · simpa only [Fin.zero_eta, Fin.mk_one, col1_zero] using hd1 0
    · simpa only [Fin.zero_eta, Fin.mk_one, col0_one] using hd0 1
    · simpa only [Fin.mk_one, col1_one] using hd1 1

/-! ### Equations (12) and (13): Constancy and value of the Jost determinant -/

/-- The spatial ODE matrix $U(x, \xi, t)$ is trace-free: $\mathrm{tr}\, U(x, \xi, t) = 0$. -/
@[simp]
theorem trace_zsSpatialMatrix (u : ℝ → ℝ → ℂ) (ξ : ℂ) (x t : ℝ) :
    (zsSpatialMatrix u ξ x t).trace = 0 := by
  rw [zsSpatialMatrix_def, trace_matrixTwo]
  ring

/-- Liouville–Wronskian formula for $2 \times 2$ matrices: if $\partial_x f(x) = U f(x)$, then
$\frac{d}{dx}\det f(x) = (\mathrm{tr}\, U)\det f(x)$. -/
theorem hasDerivAt_det_of_hasEntryDerivAt_mul (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ)
    (hf : HasEntryDerivAt f (U * f x) x) :
    HasDerivAt (fun y ↦ (f y).det) (U.trace * (f x).det) x := by
  have hdet : (fun y ↦ (f y).det) = fun y ↦ f y 0 0 * f y 1 1 - f y 0 1 * f y 1 0 := by
    funext y
    conv_lhs => rw [← eta_matrixTwo (f y), det_matrixTwo]
  rw [hdet]
  have h00 := hf.apply 0 0
  have h01 := hf.apply 0 1
  have h10 := hf.apply 1 0
  have h11 := hf.apply 1 1
  have hmul : U * f x =
      matrixTwo (U 0 0 * f x 0 0 + U 0 1 * f x 1 0) (U 0 0 * f x 0 1 + U 0 1 * f x 1 1)
        (U 1 0 * f x 0 0 + U 1 1 * f x 1 0) (U 1 0 * f x 0 1 + U 1 1 * f x 1 1) := by
    conv_lhs => rw [← eta_matrixTwo U, ← eta_matrixTwo (f x), matrixTwo_mul]
  rw [hmul, matrixTwo_zero_zero] at h00
  rw [hmul, matrixTwo_zero_one] at h01
  rw [hmul, matrixTwo_one_zero] at h10
  rw [hmul, matrixTwo_one_one] at h11
  have hcomb := (h00.mul h11).sub (h01.mul h10)
  convert hcomb using 1
  rw [← eta_matrixTwo U, ← eta_matrixTwo (f x), trace_matrixTwo, det_matrixTwo]
  simp only [matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one]
  ring

/-- **Equation (12)** (`\label{ZEqnNum112754}`, Section 3, line 144):
For any $2 \times 2$ matrix solution $f^\pm(x, \xi, t)$ of the Zakharov–Shabat equation (10),
$\frac{d}{dx} \det f^\pm(x, \xi, t) = 0$. -/
theorem hasDerivAt_det_of_satisfiesSpectralMatAt (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ)
    (hf : SatisfiesSpectralMatAt u ξ f x t) :
    HasDerivAt (fun y ↦ (f y).det) 0 x := by
  rw [satisfiesSpectralMatAt_iff_hasEntryDerivAt] at hf
  have h := hasDerivAt_det_of_hasEntryDerivAt_mul (zsSpatialMatrix u ξ x t) f x hf
  simpa [trace_zsSpatialMatrix] using h

/-- Derivative form of **Equation (12)**:
$\frac{d}{dx} \det f^\pm(x, \xi, t) = 0$. -/
theorem deriv_det_of_satisfiesSpectralMatAt (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ)
    (hf : SatisfiesSpectralMatAt u ξ f x t) :
    deriv (fun y ↦ (f y).det) x = 0 :=
  (hasDerivAt_det_of_satisfiesSpectralMatAt u ξ f x t hf).deriv

/-- Spatial constancy of the determinant of any global matrix solution of Eq. (10). -/
theorem det_eq_of_satisfiesSpectralMatAt (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (hf : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ f x t) (x₁ x₂ : ℝ) :
    (f x₁).det = (f x₂).det := by
  apply is_const_of_deriv_eq_zero (f := fun y ↦ (f y).det)
  · intro y
    exact (hasDerivAt_det_of_satisfiesSpectralMatAt u ξ f y t (hf y)).differentiableAt
  · intro y
    exact deriv_det_of_satisfiesSpectralMatAt u ξ f y t (hf y)

/-- **Equation (13)** for the asymptotic model Jost matrix (`\label{ZEqnNum736324}`, Section 3,
line 148): when $\rho \ne 0$ and $p^2 = \xi^2 - \rho^2$,
$\det E^\pm(x, \xi, t) = \frac{2p(\xi - p)}{\rho^2}$. -/
theorem det_jostModelMatrix {ρ α : ℝ} {ξ p : ℂ} (hρ : ρ ≠ 0)
    (hp : p ^ 2 = ξ ^ 2 - (ρ : ℂ) ^ 2) (x t : ℝ) :
    (jostModelMatrix ρ α ξ p x t).det = 2 * p * (ξ - p) / (ρ : ℂ) ^ 2 := by
  rw [jostModelMatrix_def, det_mul, det_matrixTwo, det_matrixTwo]
  have hexp1 :
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) +
          (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hexp2 :
      Complex.exp (-I * p * (x : ℂ)) * Complex.exp (I * p * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -I * p * (x : ℂ) + I * p * (x : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have h1 :
      1 * 1 -
        (-I * (ξ - p) / (ρ : ℂ) * Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) *
          (I * (ξ - p) / (ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
        1 + I * I * (ξ - p) ^ 2 / (ρ : ℂ) ^ 2 *
          (Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
            Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) := by
    ring
  rw [h1, hexp1, I_mul_I, hexp2]
  field_simp [hρC]
  linear_combination hp

/-- **Equation (13)** (`\label{ZEqnNum736324}`, Section 3, line 148):
If $f^\pm(x, \xi, t)$ is a solution of Eq. (10) whose determinant approaches that of
$E^\pm(x, \xi, t)$ along a non-trivial filter $l$ (e.g. $x \to \pm\infty$), then
$\det f^\pm(x, \xi, t) = \frac{2p(\xi - p)}{\rho^2}$ for all $x \in \mathbb{R}$. -/
theorem det_jostSolution_of_tendsto {ρ α : ℝ} {ξ p : ℂ} (u : ℝ → ℝ → ℂ)
    (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (l : Filter ℝ) [l.NeBot]
    (hρ : ρ ≠ 0) (hp : p ^ 2 = ξ ^ 2 - (ρ : ℂ) ^ 2)
    (hf : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ f x t)
    (hlim : Filter.Tendsto (fun y ↦ (f y).det - (jostModelMatrix ρ α ξ p y t).det) l (nhds 0)) :
    ∀ x : ℝ, (f x).det = 2 * p * (ξ - p) / (ρ : ℂ) ^ 2 := by
  intro x
  have hconst : (fun y ↦ (f y).det - (jostModelMatrix ρ α ξ p y t).det) =
      fun _ ↦ (f x).det - 2 * p * (ξ - p) / (ρ : ℂ) ^ 2 := by
    funext y
    rw [det_eq_of_satisfiesSpectralMatAt u ξ f t hf y x, det_jostModelMatrix hρ hp y t]
  rw [hconst] at hlim
  have heq := tendsto_nhds_unique hlim tendsto_const_nhds
  exact sub_eq_zero.mp heq.symm

/-! ### Equation (14): Involution symmetry and Jost columns -/

/-- For a real spectral parameter $\xi \in \mathbb{R}$, the spatial ODE matrix satisfies the
involution symmetry $\bar{U}(x, \xi, t) = \sigma_1 U(x, \xi, t) \sigma_1$. -/
theorem isInvolutionInvariant_zsSpatialMatrix (u : ℝ → ℝ → ℂ) (ξ : ℝ) (x t : ℝ) :
    IsInvolutionInvariant (zsSpatialMatrix u (ξ : ℂ) x t) := by
  rw [isInvolutionInvariant_iff, zsSpatialMatrix_def]
  have hmap :
      (matrixTwo (-I * (ξ : ℂ)) (star (u x t)) (u x t) (I * (ξ : ℂ))).map star =
        matrixTwo (I * (ξ : ℂ)) (u x t) (star (u x t)) (-I * (ξ : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hmap, pauli1_eq_matrixTwo, matrixTwo_mul, matrixTwo_mul]
  ring_nf

/-- **Equation (14)** (`\label{ZEqnNum603247}`, Section 3, lines 150–153):
A $2 \times 2$ matrix $M$ satisfies $\bar{M} = \sigma_1 M \sigma_1$ if and only if its columns
have the conjugate-pair form $M = (v \;\; \bar{v})$ where $\bar{v} = \sigma_1 v^*$. -/
theorem isInvolutionInvariant_iff_col1_eq_vecInvolution (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInvolutionInvariant M ↔ col1 M = vecInvolution (col0 M) := by
  rw [isInvolutionInvariant_iff]
  conv_lhs => rw [← eta_matrixTwo M]
  have hmap : (matrixTwo (M 0 0) (M 0 1) (M 1 0) (M 1 1)).map star =
      matrixTwo (star (M 0 0)) (star (M 0 1)) (star (M 1 0)) (star (M 1 1)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hmap, pauli1_eq_matrixTwo, matrixTwo_mul, matrixTwo_mul]
  simp only [zero_mul, one_mul, zero_add, add_zero, mul_zero, mul_one, matrixTwo_inj,
    col1_def, col0_def, vecInvolution_vecTwo, vecTwo_inj]
  constructor
  · rintro ⟨h00, _, h10, _⟩
    exact ⟨h10.symm, h00.symm⟩
  · rintro ⟨h01, h11⟩
    refine ⟨h11.symm, ?_, h01.symm, ?_⟩
    · rw [h01, star_star]
    · rw [h11, star_star]

/-- Dual column form of **Equation (14)**:
$M$ satisfies $\bar{M} = \sigma_1 M \sigma_1$ if and only if
$\mathrm{col}_0(M) = \sigma_1 \mathrm{col}_1(M)^*$, matching
$f^+(x, \xi, t) = (\bar{\psi}(x, \xi, t) \;\; \psi(x, \xi, t))$ (line 156). -/
theorem isInvolutionInvariant_iff_col0_eq_vecInvolution (M : Matrix (Fin 2) (Fin 2) ℂ) :
    IsInvolutionInvariant M ↔ col0 M = vecInvolution (col1 M) := by
  rw [isInvolutionInvariant_iff_col1_eq_vecInvolution]
  constructor
  · intro h
    rw [h, vecInvolution_vecInvolution]
  · intro h
    rw [h, vecInvolution_vecInvolution]

/-- For real $\xi, p \in \mathbb{R}$, the asymptotic Jost model matrix $E^\pm(x, \xi, t)$
satisfies the involution symmetry $\bar{E}^\pm = \sigma_1 E^\pm \sigma_1$
(Section 3, Eq. (14)). -/
theorem isInvolutionInvariant_jostModelMatrix (ρ α ξ p x t : ℝ) :
    IsInvolutionInvariant (jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x t) := by
  rw [isInvolutionInvariant_iff_col1_eq_vecInvolution, jostModelMatrix_def, matrixTwo_mul]
  simp only [col1_matrixTwo, col0_matrixTwo, vecInvolution_vecTwo, vecTwo_inj, mul_zero, add_zero,
    zero_add, one_mul]
  have h1 :
      star (Complex.exp (-I * (p : ℂ) * (x : ℂ))) = Complex.exp (I * (p : ℂ) * (x : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp
  have hphase :
      star (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
        Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]
    ring
  have h2 :
      star (I * ((ξ : ℂ) - (p : ℂ)) / (ρ : ℂ) *
        Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.exp (-I * (p : ℂ) * (x : ℂ))) =
      -I * ((ξ : ℂ) - (p : ℂ)) / (ρ : ℂ) *
        Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
        Complex.exp (I * (p : ℂ) * (x : ℂ)) := by
    rw [star_mul, star_mul, hphase, h1, star_div₀]
    simp only [star_mul, star_sub, Complex.star_def, conj_I, conj_ofReal]
    ring
  exact ⟨h2.symm, h1.symm⟩

/-! ### Equations (17)–(19): Scattering matrix $S(\xi, t)$ and Wronskian representations -/

/-- The transition matrix $S(\xi, t) = \begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$
satisfies the involution $\bar{S} = \sigma_1 S \sigma_1$ (Section 3, lines 181–185, Eq. (18)). -/
theorem isInvolutionInvariant_scatteringMatrix (a b : ℂ) :
    IsInvolutionInvariant (scatteringMatrix a b) := by
  rw [isInvolutionInvariant_iff_col1_eq_vecInvolution, scatteringMatrix_def]
  simp

/-- Conversely, any $2 \times 2$ matrix $S$ satisfying $\bar{S} = \sigma_1 S \sigma_1$ has the
scattering matrix form $\begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$ with
$a = S_{11}$ and $b = S_{21}$ (Section 3, Eq. (18)). -/
theorem eq_scatteringMatrix_of_isInvolutionInvariant {S : Matrix (Fin 2) (Fin 2) ℂ}
    (hS : IsInvolutionInvariant S) :
    S = scatteringMatrix (S 0 0) (S 1 0) := by
  rw [isInvolutionInvariant_iff_col1_eq_vecInvolution] at hS
  have h01 : S 0 1 = star (S 1 0) := by
    have := congrFun hS 0
    simpa only [col1_zero, vecInvolution_zero, col0_one] using this
  have h11 : S 1 1 = star (S 0 0) := by
    have := congrFun hS 1
    simpa only [col1_one, vecInvolution_one, col0_zero] using this
  conv_lhs => rw [← eta_matrixTwo S, h01, h11]
  rw [scatteringMatrix_def]

/-- Determinant of the scattering matrix
$S = \begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$:
$\det S = a \bar{a} - b \bar{b}$ (Section 3, line 188). -/
@[simp]
theorem det_scatteringMatrix (a b : ℂ) :
    (scatteringMatrix a b).det = a * star a - b * star b := by
  rw [scatteringMatrix_def, det_matrixTwo]
  ring

/-- Unimodularity relation $a(\xi, t)\bar{a}(\xi, t) - b(\xi, t)\bar{b}(\xi, t) = 1$ derived from
$f^- = f^+ S$ and $\det f^- = \det f^+ \ne 0$ (Section 3, line 188). -/
theorem scattering_unimodular {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b)
    (hdet_eq : fMinus.det = fPlus.det) (hdet_ne : fPlus.det ≠ 0) :
    a * star a - b * star b = 1 := by
  have hmul : fPlus.det * (scatteringMatrix a b).det = fPlus.det * 1 := by
    rw [← det_mul, ← hrel, hdet_eq, mul_one]
  have hS := mul_left_cancel₀ hdet_ne hmul
  rwa [det_scatteringMatrix] at hS

/-- Column decomposition of $f^- = f^+ S$ (Section 3, Eq. (17)):
if $f^+ = (\bar{\psi} \;\; \psi)$ and $f^- = (\varphi \;\; \bar{\varphi})$, then
$\varphi = a \bar{\psi} + b \psi$. -/
theorem col0_fMinus_eq_of_scattering {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b) :
    col0 fMinus = a • col0 fPlus + b • col1 fPlus := by
  rw [hrel]
  conv_lhs => rw [← eta_matrixTwo fPlus, scatteringMatrix_def, matrixTwo_mul]
  ext i
  fin_cases i <;> simp <;> ring

/-- Wronskian identity $\det(\varphi, \psi) = a \det(\bar{\psi}, \psi) = a \det f^+$
(Section 3, Eq. (19)). -/
theorem wronskian_col0_col1_eq_mul_det {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b) :
    wronskian (col0 fMinus) (col1 fPlus) = a * fPlus.det := by
  rw [col0_fMinus_eq_of_scattering hrel, wronskian_apply]
  conv_rhs => rw [← eta_matrixTwo fPlus, det_matrixTwo]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col0_zero, col0_one, col1_zero, col1_one]
  ring

/-- Wronskian identity $\det(\bar{\psi}, \varphi) = b \det(\bar{\psi}, \psi) = b \det f^+$
(Section 3, line 195). -/
theorem wronskian_col0_col0_eq_mul_det {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b) :
    wronskian (col0 fPlus) (col0 fMinus) = b * fPlus.det := by
  rw [col0_fMinus_eq_of_scattering hrel, wronskian_apply]
  conv_rhs => rw [← eta_matrixTwo fPlus, det_matrixTwo]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, col0_zero, col0_one, col1_zero, col1_one]
  ring

/-- **Equation (19)** (`\label{ZEqnNum762563}`, Section 3, line 192):
Representation of the scattering coefficient $a(\xi, t)$ via the Wronskian of the Jost solutions
$\varphi = \mathrm{col}_0(f^-)$ and $\psi = \mathrm{col}_1(f^+)$:
$a(\xi, t) = \frac{\rho^2}{2p(\xi - p)} \det(\varphi(x, \xi, t), \psi(x, \xi, t))$. -/
theorem scatteringCoeff_a_wronskian {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b ρ ξ p : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b)
    (hdet : fPlus.det = 2 * p * (ξ - p) / ρ ^ 2)
    (hρ : ρ ≠ 0) (hp : 2 * p * (ξ - p) ≠ 0) :
    a = ρ ^ 2 / (2 * p * (ξ - p)) * wronskian (col0 fMinus) (col1 fPlus) := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [wronskian_col0_col1_eq_mul_det hrel, hdet]
  calc a = a * ((ρ ^ 2 / (2 * p * (ξ - p))) * (2 * p * (ξ - p) / ρ ^ 2)) := by
        rw [div_mul_div_cancel₀ hp, div_self hρ2, mul_one]
    _ = ρ ^ 2 / (2 * p * (ξ - p)) * (a * (2 * p * (ξ - p) / ρ ^ 2)) := by ring

/-- Second Wronskian formula (Section 3, line 195):
$b(\xi, t) = \frac{\rho^2}{2p(\xi - p)} \det(\bar{\psi}(x, \xi, t), \varphi(x, \xi, t))$. -/
theorem scatteringCoeff_b_wronskian {fMinus fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b ρ ξ p : ℂ}
    (hrel : fMinus = fPlus * scatteringMatrix a b)
    (hdet : fPlus.det = 2 * p * (ξ - p) / ρ ^ 2)
    (hρ : ρ ≠ 0) (hp : 2 * p * (ξ - p) ≠ 0) :
    b = ρ ^ 2 / (2 * p * (ξ - p)) * wronskian (col0 fPlus) (col0 fMinus) := by
  have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ
  rw [wronskian_col0_col0_eq_mul_det hrel, hdet]
  calc b = b * ((ρ ^ 2 / (2 * p * (ξ - p))) * (2 * p * (ξ - p) / ρ ^ 2)) := by
        rw [div_mul_div_cancel₀ hp, div_self hρ2, mul_one]
    _ = ρ ^ 2 / (2 * p * (ξ - p)) * (b * (2 * p * (ξ - p) / ρ ^ 2)) := by ring

/-! ### Equations (24), (25), (27): Discrete eigenvalues, proportionality, and Wronskian of $h_n$ -/

/-- **Equation (24)** (`\label{ZEqnNum197225}`, Section 3, line 223):
If $\varphi_n = c_n \psi_n$, then $\bar{\varphi}_n = c_n^* \bar{\psi}_n$. -/
theorem vecInvolution_propor {φn ψn : Fin 2 → ℂ} {cn : ℂ} (h : φn = cn • ψn) :
    vecInvolution φn = star cn • vecInvolution ψn := by
  rw [h]
  ext i
  fin_cases i <;> simp

/-- **Equation (27)** (`\label{ZEqnNum819680}`, Section 3, line 243):
For a simple zero $\xi_n$ of $a(\xi, t)$ where $\varphi(x, \xi_n, t) = c_n \psi(x, \xi_n, t)$ and
$h_n(x, t) = (\dot{a}(\xi_n, t))^{-1}
  \left.\frac{\partial}{\partial\xi}(\varphi - c_n \psi)\right|_{\xi=\xi_n}$
(Eq. (25)), differentiating the Wronskian relation
$\det(\varphi(x, \xi, t), \psi(x, \xi, t)) = w(\xi) a(\xi, t)$ with respect to $\xi$ at
$\xi = \xi_n$ yields
$\det(\varphi_n, h_n) = -w(\xi_n) c_n = -\frac{2p_n(\xi_n - p_n)}{\rho^2} c_n$. -/
theorem wronskian_deriv_solution_eq {φ ψ : ℂ → Fin 2 → ℂ} {w a : ℂ → ℂ} {ξn cn adot : ℂ}
    {φ' ψ' : Fin 2 → ℂ} {w' : ℂ}
    (hφ : ∀ i, HasDerivAt (fun ξ ↦ φ ξ i) (φ' i) ξn)
    (hψ : ∀ i, HasDerivAt (fun ξ ↦ ψ ξ i) (ψ' i) ξn)
    (hw : HasDerivAt w w' ξn)
    (ha : HasDerivAt a adot ξn)
    (ha0 : a ξn = 0)
    (hadot : adot ≠ 0)
    (hprop : φ ξn = cn • ψ ξn)
    (hwronsk : ∀ ξ, wronskian (φ ξ) (ψ ξ) = w ξ * a ξ) :
    wronskian (φ ξn) (adot⁻¹ • (φ' - cn • ψ')) = -w ξn * cn := by
  have hdiff :
      (fun ξ ↦ wronskian (φ ξ) (φ ξ - cn • ψ ξ)) =
        fun ξ ↦ -cn * (w ξ * a ξ) := by
    funext ξ
    have hwξ := hwronsk ξ
    simp only [wronskian_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hwξ ⊢
    linear_combination -cn * hwξ
  have hL :
      HasDerivAt (fun ξ ↦ wronskian (φ ξ) (φ ξ - cn • ψ ξ))
        (φ' 0 * (φ ξn 1 - cn * ψ ξn 1) + φ ξn 0 * (φ' 1 - cn * ψ' 1) -
          (φ' 1 * (φ ξn 0 - cn * ψ ξn 0) + φ ξn 1 * (φ' 0 - cn * ψ' 0))) ξn := by
    simp only [wronskian_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hφ 0).mul ((hφ 1).sub ((hψ 1).const_mul cn))).sub
      ((hφ 1).mul ((hφ 0).sub ((hψ 0).const_mul cn)))
  have hR :
      HasDerivAt (fun ξ ↦ -cn * (w ξ * a ξ)) (-cn * (w' * a ξn + w ξn * adot)) ξn :=
    (hw.mul ha).const_mul (-cn)
  rw [hdiff] at hL
  have heq := hL.unique hR
  have hprop0 : φ ξn 0 - cn * ψ ξn 0 = 0 := by
    have := congrFun hprop 0
    simpa [sub_eq_zero] using this
  have hprop1 : φ ξn 1 - cn * ψ ξn 1 = 0 := by
    have := congrFun hprop 1
    simpa [sub_eq_zero] using this
  rw [hprop0, hprop1, ha0] at heq
  simp only [wronskian_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  calc φ ξn 0 * (adot⁻¹ * (φ' 1 - cn * ψ' 1)) - φ ξn 1 * (adot⁻¹ * (φ' 0 - cn * ψ' 0))
      = adot⁻¹ * (φ' 0 * 0 + φ ξn 0 * (φ' 1 - cn * ψ' 1) -
          (φ' 1 * 0 + φ ξn 1 * (φ' 0 - cn * ψ' 0))) := by ring
    _ = adot⁻¹ * (-cn * (w' * 0 + w ξn * adot)) := by rw [heq]
    _ = -w ξn * cn := by
        field_simp [hadot]
        ring

/-! ### Uniformization variable $z = \xi + p$ identities (lines 250–266) -/

/-- The Zhukovsky uniformization components satisfy $\xi(z) + p(z) = z$
(Section 3, line 251). -/
@[simp]
theorem uniformXi_add_uniformP (ρ : ℝ) (z : ℂ) :
    uniformXi ρ z + uniformP ρ z = z := by
  rw [uniformXi_def, uniformP_def]
  ring

/-- The Zhukovsky uniformization components satisfy $\xi(z) - p(z) = \rho^2 / z$
(Section 3, line 251). -/
@[simp]
theorem uniformXi_sub_uniformP (ρ : ℝ) (z : ℂ) :
    uniformXi ρ z - uniformP ρ z = (ρ : ℂ) ^ 2 / z := by
  rw [uniformXi_def, uniformP_def]
  ring

/-- On the uniformization plane ($z \ne 0$), $\xi(z)^2 - p(z)^2 = \rho^2$
(Section 3, lines 130, 251). -/
theorem uniformXi_sq_sub_uniformP_sq (ρ : ℝ) {z : ℂ} (hz : z ≠ 0) :
    uniformXi ρ z ^ 2 - uniformP ρ z ^ 2 = (ρ : ℂ) ^ 2 := by
  calc uniformXi ρ z ^ 2 - uniformP ρ z ^ 2
      = (uniformXi ρ z + uniformP ρ z) * (uniformXi ρ z - uniformP ρ z) := by ring
    _ = z * ((ρ : ℂ) ^ 2 / z) := by rw [uniformXi_add_uniformP, uniformXi_sub_uniformP]
    _ = (ρ : ℂ) ^ 2 := mul_div_cancel₀ _ hz

/-- Sheet-involution symmetry $z \mapsto \rho^2 / z$ preserves $\xi(z)$
(Section 3, line 259, Eq. (29)). -/
theorem uniformXi_inv_symm {ρ : ℝ} {z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ 0) :
    uniformXi ρ ((ρ : ℂ) ^ 2 / z) = uniformXi ρ z := by
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [uniformXi_def, uniformXi_def]
  field_simp [hρC, hz]
  ring

/-- Sheet-involution symmetry $z \mapsto \rho^2 / z$ negates $p(z)$
(Section 3, lines 251, 259). -/
theorem uniformP_inv_symm {ρ : ℝ} {z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ 0) :
    uniformP ρ ((ρ : ℂ) ^ 2 / z) = -uniformP ρ z := by
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [uniformP_def, uniformP_def]
  field_simp [hρC, hz]
  ring

end
end

end Papers.arxiv_2301_04588
