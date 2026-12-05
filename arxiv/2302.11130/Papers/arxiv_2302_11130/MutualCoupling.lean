module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Faouzi Bellili, Amine
   Mezghani, Josef A. Nossek, "Physically Consistent Models for Intelligent Reflective
   Surface-assisted Communications under Mutual Coupling and Element Size Constraint",
   arXiv:2302.11130 (v1), https://arxiv.org/abs/2302.11130v1. Copyright (c) 2023 Mohamed Akrout,
   Faouzi Bellili, Amine Mezghani, Josef A. Nossek; notice: "This work was supported by the
   Discovery Grants Program of the Natural Sciences and Engineering Research Council of Canada
   (NSERC) and Futurewei Technologies." Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Chu's CMS Antenna Model, Mutual Coupling, and Multi-Path Transimpedance Matrices

This module formalizes the physical and electromagnetic models from Sections I, II, and III-A of
Mohamed Akrout, Faouzi Bellili, Amine Mezghani, and Josef A. Nossek, *"Physically Consistent Models
for Intelligent Reflective Surface-assisted Communications under Mutual Coupling and Element Size
Constraint"* (arXiv:2302.11130v1):

1. **Matrix and Electromagnetic Notations (Section I)**:
   - `Papers.arxiv_2302_11130.diagMatrix`: sets off-diagonal entries of a square matrix to zero
     ($\mathrm{diag}(\bm{A})$).
   - `Papers.arxiv_2302_11130.conjMatrix`: entrywise complex conjugate of a complex matrix
     ($\bm{A}^*$).
   - `Papers.arxiv_2302_11130.freeSpaceWavenumber` and
     `Papers.arxiv_2302_11130.wavenumberOfWavelength`: free-space wavenumber
     $k_0 = \omega\sqrt{\epsilon\mu} = \frac{2\pi}{\lambda}$ and their equivalence
     `Papers.arxiv_2302_11130.freeSpaceWavenumber_eq_wavenumberOfWavelength`.

2. **Chu's Canonical Minimum Scattering (CMS) Antenna Model with Size Constraint (Section II-A)**:
   - Equivalent $\mathrm{TM}_1$ ladder circuit parameters `Papers.arxiv_2302_11130.chuCapacitance`
     ($C = \frac{a}{cR}$) and `Papers.arxiv_2302_11130.chuInductance` ($L = \frac{aR}{c}$).
   - Branch impedances `Papers.arxiv_2302_11130.chuCapImpedance` ($Z_C(f)$),
     `Papers.arxiv_2302_11130.chuIndImpedance` ($Z_L(f)$), and
     `Papers.arxiv_2302_11130.chuParallelRLImpedance` ($Z_L(f) \parallel Z_R(f)$).
   - Total self/input impedance `Papers.arxiv_2302_11130.chuImpedance` ($Z_{\mathrm{Chu}}(f)$)
     and closed-form expression `Papers.arxiv_2302_11130.chuImpedanceClosedForm`, with algebraic
     equivalence `Papers.arxiv_2302_11130.chuImpedance_eq_closedForm` and real/imaginary part
     formulas `Papers.arxiv_2302_11130.re_chuImpedance` and
     `Papers.arxiv_2302_11130.im_chuImpedance`.

3. **Mutual Coupling Between Two Chu's CMS Antennas and IRS Mutual Impedance Matrix
   (Section II-B)**:
   - Transverse and radial near/far-field coupling factors
     `Papers.arxiv_2302_11130.dipoleTransverseFactor` and
     `Papers.arxiv_2302_11130.dipoleRadialFactor`.
   - Pairwise mutual coupling impedance `Papers.arxiv_2302_11130.chuMutualCoupling`
     ($\mathcal{MC}(d, \beta, \gamma)$) and reciprocity theorem
     `Papers.arxiv_2302_11130.chuMutualCoupling_reciprocity`
     ($Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$).
   - IRS mutual impedance matrix `Papers.arxiv_2302_11130.irsImpedanceMatrix`
     ($\bm{Z}_{\mathrm{S}}$), its symmetry `Papers.arxiv_2302_11130.isSymm_irsImpedanceMatrix`,
     and its decoupled diagonal reduction `Papers.arxiv_2302_11130.diagMatrix_irsImpedanceMatrix`.

4. **Multi-Path Transimpedance Matrices (Section III-A)**:
   - Chu size phase shift `Papers.arxiv_2302_11130.multipathPhase` ($\phi$), uniform linear array
     steering vector `Papers.arxiv_2302_11130.steeringVector` ($\bm{a}_{\mathrm{X}}(\theta)$),
     diagonal real-part square-root factor `Papers.arxiv_2302_11130.realDiagSqrt`
     ($\mathrm{diag}(\Re\{\bm{Z}(f)\})^{1/2}$), and multi-path transimpedance matrix
     `Papers.arxiv_2302_11130.multipathTransimpedance` ($\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f)$).

## Main declarations

- `Papers.arxiv_2302_11130.diagMatrix`
- `Papers.arxiv_2302_11130.conjMatrix`
- `Papers.arxiv_2302_11130.freeSpaceWavenumber`
- `Papers.arxiv_2302_11130.wavenumberOfWavelength`
- `Papers.arxiv_2302_11130.freeSpaceWavenumber_eq_wavenumberOfWavelength`
- `Papers.arxiv_2302_11130.chuCapacitance`
- `Papers.arxiv_2302_11130.chuInductance`
- `Papers.arxiv_2302_11130.chuCapImpedance`
- `Papers.arxiv_2302_11130.chuIndImpedance`
- `Papers.arxiv_2302_11130.chuParallelRLImpedance`
- `Papers.arxiv_2302_11130.chuImpedance`
- `Papers.arxiv_2302_11130.chuImpedance_ohmLaw`
- `Papers.arxiv_2302_11130.chuImpedance_eq_div`
- `Papers.arxiv_2302_11130.chuImpedanceClosedForm`
- `Papers.arxiv_2302_11130.chuImpedance_eq_closedForm`
- `Papers.arxiv_2302_11130.re_chuImpedance`
- `Papers.arxiv_2302_11130.re_chuImpedance_pos`
- `Papers.arxiv_2302_11130.re_chuImpedance_lt`
- `Papers.arxiv_2302_11130.im_chuImpedance`
- `Papers.arxiv_2302_11130.im_chuImpedance_neg`
- `Papers.arxiv_2302_11130.chuImpedance_ne_star`
- `Papers.arxiv_2302_11130.dipoleTransverseFactor`
- `Papers.arxiv_2302_11130.dipoleRadialFactor`
- `Papers.arxiv_2302_11130.chuMutualCoupling`
- `Papers.arxiv_2302_11130.chuMutualCoupling_reciprocity`
- `Papers.arxiv_2302_11130.chuMutualCoupling_reciprocity_pi_sub`
- `Papers.arxiv_2302_11130.chuMutualCoupling_broadside`
- `Papers.arxiv_2302_11130.chuMutualCoupling_collinear`
- `Papers.arxiv_2302_11130.irsImpedanceMatrix`
- `Papers.arxiv_2302_11130.isSymm_irsImpedanceMatrix`
- `Papers.arxiv_2302_11130.diagMatrix_irsImpedanceMatrix`
- `Papers.arxiv_2302_11130.irsGridDist`
- `Papers.arxiv_2302_11130.irsGridDist_symm`
- `Papers.arxiv_2302_11130.irsGridParallelAngle`
- `Papers.arxiv_2302_11130.isSymm_irsGridImpedanceMatrix`
- `Papers.arxiv_2302_11130.multipathPhase`
- `Papers.arxiv_2302_11130.steeringVector`
- `Papers.arxiv_2302_11130.realDiagSqrt`
- `Papers.arxiv_2302_11130.realDiagSqrt_irsImpedanceMatrix_const`
- `Papers.arxiv_2302_11130.multipathTransimpedance`
- `Papers.arxiv_2302_11130.multipathTransimpedance_diagMatrix_eq`

## Source correspondence

- Section I-C (`main.tex` line 106): matrix diagonal extraction $\mathrm{diag}(\bm{A})$, entrywise
  complex conjugation $\bm{A}^*$, and free-space wavenumber
  $k_0 = \omega\sqrt{\epsilon\mu} = \frac{2\pi}{\lambda}$.
- Section II-A, Figure 2 (`\label{fig:tm1}`, `main.tex` lines 114–131) and Eq. (1)
  (`\label{eq:Z1-chu}`, `main.tex` lines 134–139): equivalent $\mathrm{TM}_1$ circuit parameters,
  ladder-circuit KVL/KCL derivation (`chuImpedance_ohmLaw`, `chuImpedance_eq_div`), and input
  impedance $Z_{\mathrm{Chu}}(f)$ of a Chu CMS antenna enclosed in a sphere of radius $a$.
- Section II-B, Figure 3 (`\label{fig:two-hertz-antennas}`, `main.tex` lines 163–169) and Eq. (2)
  (`\label{eq:mutual-coupling-SISO}`, `main.tex` lines 144–151): mutual coupling impedance
  $Z_{\mathrm{TR}} = Z_{\mathrm{RT}} = \mathcal{MC}(d, \beta, \gamma)$ between two Chu CMS
  antennas, planar 2D IRS grid geometry, and the resulting IRS mutual impedance matrix
  $\bm{Z}_{\mathrm{S}}$.
- Section III-A, Eq. (5) (`\label{eq:transimpedance-multipath}`, `main.tex` lines 236–250):
  multi-path transimpedance matrix $\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f)$, phase shift $\phi$, and
  array steering vectors $\bm{a}_{\mathrm{X}}(\theta_{\mathrm{X},\ell})$ and
  $\bm{a}_{\mathrm{Y}}(\theta_{\mathrm{Y},\ell})$.

## Formalization Notes

See `README.md#formalization-notes` for minor notation typos in Section III-A Eq. (5)
(`main.tex` lines 240, 248) and gradient errata in Section IV and Appendix I.
-/

public section

namespace Papers.arxiv_2302_11130

open scoped Matrix BigOperators

/-! ### Section I-C: Matrix Notations and Free-Space Wavenumber -/

/-- The diagonal matrix $\mathrm{diag}(\bm{A})$ obtained by setting all off-diagonal entries of a
square matrix $\bm{A}$ to zero while preserving its main diagonal. -/
def diagMatrix {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) : Matrix n n α :=
  Matrix.diagonal (Matrix.diag A)

theorem diagMatrix_def {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) :
    diagMatrix A = Matrix.diagonal (Matrix.diag A) := by
  rfl

@[grind =]
theorem diagMatrix_apply {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) (i j : n) :
    diagMatrix A i j = if i = j then A i i else 0 := by
  simp [diagMatrix, Matrix.diagonal_apply]

@[simp]
theorem diagMatrix_apply_same {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) (i : n) :
    diagMatrix A i i = A i i := by
  simp [diagMatrix]

@[simp]
theorem diagMatrix_apply_ne {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) {i j : n}
    (h : i ≠ j) : diagMatrix A i j = 0 := by
  simp [diagMatrix, Matrix.diagonal_apply_ne _ h]

theorem isDiag_diagMatrix {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) :
    (diagMatrix A).IsDiag :=
  Matrix.isDiag_diagonal (Matrix.diag A)

theorem isSymm_diagMatrix {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) :
    (diagMatrix A).IsSymm :=
  Matrix.isSymm_diagonal (Matrix.diag A)

@[simp]
theorem diagMatrix_diagonal {n α : Type*} [DecidableEq n] [Zero α] (d : n → α) :
    diagMatrix (Matrix.diagonal d) = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

@[simp]
theorem diag_diagMatrix {n α : Type*} [DecidableEq n] [Zero α] (A : Matrix n n α) :
    Matrix.diag (diagMatrix A) = Matrix.diag A :=
  Matrix.diag_diagonal (Matrix.diag A)

/-- Entrywise complex conjugate $\bm{A}^*$ of a complex matrix $\bm{A}$. -/
def conjMatrix {m n : Type*} (A : Matrix m n ℂ) : Matrix m n ℂ :=
  A.map star

theorem conjMatrix_def {m n : Type*} (A : Matrix m n ℂ) :
    conjMatrix A = A.map star := by
  rfl

@[simp, grind =]
theorem conjMatrix_apply {m n : Type*} (A : Matrix m n ℂ) (i : m) (j : n) :
    conjMatrix A i j = star (A i j) := by
  rfl

@[simp]
theorem conjMatrix_conjMatrix {m n : Type*} (A : Matrix m n ℂ) :
    conjMatrix (conjMatrix A) = A := by
  ext i j
  simp

theorem conjTranspose_eq_transpose_conjMatrix {m n : Type*} (A : Matrix m n ℂ) :
    A.conjTranspose = (conjMatrix A).transpose := by
  rfl

theorem transpose_conjMatrix_eq_conjTranspose {m n : Type*} (A : Matrix m n ℂ) :
    (conjMatrix A).transpose = A.conjTranspose := by
  rfl

/-- Free-space wavenumber $k_0 = \omega \sqrt{\epsilon \mu}$ expressed in terms of angular frequency
$\omega$, permittivity $\epsilon$, and permeability $\mu$. -/
noncomputable def freeSpaceWavenumber (ω ε μ : ℝ) : ℝ :=
  ω * Real.sqrt (ε * μ)

theorem freeSpaceWavenumber_def (ω ε μ : ℝ) :
    freeSpaceWavenumber ω ε μ = ω * Real.sqrt (ε * μ) := by
  rfl

/-- Free-space wavenumber $k_0 = \frac{2\pi}{\lambda}$ expressed in terms of the wavelength
$\lambda$. -/
noncomputable def wavenumberOfWavelength (wavelength : ℝ) : ℝ :=
  2 * Real.pi / wavelength

theorem wavenumberOfWavelength_def (wavelength : ℝ) :
    wavenumberOfWavelength wavelength = 2 * Real.pi / wavelength := by
  rfl

/-- Equivalence of the two free-space wavenumber expressions
$k_0 = \omega \sqrt{\epsilon \mu} = \frac{2\pi}{\lambda}$ when $\omega = 2\pi f$,
$c = \frac{1}{\sqrt{\epsilon \mu}}$, and $\lambda = \frac{c}{f}$. -/
theorem freeSpaceWavenumber_eq_wavenumberOfWavelength (ω ε μ f c wavelength : ℝ)
    (hω : ω = 2 * Real.pi * f) (hc : c = 1 / Real.sqrt (ε * μ))
    (hwavelength : wavelength = c / f) (hf : f ≠ 0) (hε : 0 < ε) (hμ : 0 < μ) :
    freeSpaceWavenumber ω ε μ = wavenumberOfWavelength wavelength := by
  have hsqrt : Real.sqrt (ε * μ) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hε hμ)).ne'
  rw [freeSpaceWavenumber_def, wavenumberOfWavelength_def, hω, hwavelength, hc]
  field_simp

/-! ### Section II-A: Chu's CMS Antenna Model with Size Constraint -/

/-- Equivalent capacitance $C = \frac{a}{cR}$ of the $\mathrm{TM}_1$ radiation mode of a Chu
canonical minimum scattering (CMS) antenna enclosed in a sphere of radius $a$, with speed of light
$c$ and radiation resistance $R$. -/
noncomputable def chuCapacitance (a c R : ℝ) : ℝ :=
  a / (c * R)

theorem chuCapacitance_def (a c R : ℝ) :
    chuCapacitance a c R = a / (c * R) := by
  rfl

theorem chuCapacitance_pos {a c R : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) :
    0 < chuCapacitance a c R :=
  div_pos ha (mul_pos hc hR)

/-- Equivalent inductance $L = \frac{aR}{c}$ of the $\mathrm{TM}_1$ radiation mode of a Chu
canonical minimum scattering (CMS) antenna enclosed in a sphere of radius $a$, with speed of light
$c$ and radiation resistance $R$. -/
noncomputable def chuInductance (a c R : ℝ) : ℝ :=
  a * R / c

theorem chuInductance_def (a c R : ℝ) :
    chuInductance a c R = a * R / c := by
  rfl

theorem chuInductance_pos {a c R : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) :
    0 < chuInductance a c R :=
  div_pos (mul_pos ha hR) hc

/-- Series capacitive branch impedance $Z_C(f) = \frac{1}{\mathrm{j}2\pi f \frac{a}{cR}}$ in the
$\mathrm{TM}_1$ equivalent ladder circuit of a Chu CMS antenna. -/
noncomputable def chuCapImpedance (a c R f : ℝ) : ℂ :=
  1 / (Complex.I * 2 * Real.pi * f * (a / (c * R)))

theorem chuCapImpedance_def (a c R f : ℝ) :
    chuCapImpedance a c R f = 1 / (Complex.I * 2 * Real.pi * f * (a / (c * R))) := by
  rfl

theorem chuCapImpedance_eq_of_chuCapacitance (a c R f : ℝ) :
    chuCapImpedance a c R f = 1 / (Complex.I * 2 * Real.pi * f * (chuCapacitance a c R : ℂ)) := by
  unfold chuCapImpedance chuCapacitance
  push_cast
  rfl

/-- Shunt inductive branch impedance $Z_L(f) = \mathrm{j}2\pi f \frac{aR}{c}$ in the
$\mathrm{TM}_1$ equivalent ladder circuit of a Chu CMS antenna. -/
noncomputable def chuIndImpedance (a c R f : ℝ) : ℂ :=
  Complex.I * 2 * Real.pi * f * (a * R / c)

theorem chuIndImpedance_def (a c R f : ℝ) :
    chuIndImpedance a c R f = Complex.I * 2 * Real.pi * f * (a * R / c) := by
  rfl

theorem chuIndImpedance_eq_of_chuInductance (a c R f : ℝ) :
    chuIndImpedance a c R f = Complex.I * 2 * Real.pi * f * (chuInductance a c R : ℂ) := by
  unfold chuIndImpedance chuInductance
  push_cast
  rfl

/-- Parallel RL shunt impedance
$Z_L(f) \parallel Z_R(f) = \frac{1}{\frac{1}{\mathrm{j}2\pi f \frac{aR}{c}} + \frac{1}{R}}$
in the $\mathrm{TM}_1$ equivalent ladder circuit of a Chu CMS antenna. -/
noncomputable def chuParallelRLImpedance (a c R f : ℝ) : ℂ :=
  1 / (1 / (Complex.I * 2 * Real.pi * f * (a * R / c)) + 1 / (R : ℂ))

theorem chuParallelRLImpedance_def (a c R f : ℝ) :
    chuParallelRLImpedance a c R f =
      1 / (1 / (Complex.I * 2 * Real.pi * f * (a * R / c)) + 1 / (R : ℂ)) := by
  rfl

/-- Total self/input impedance $Z_{\mathrm{Chu}}(f) = Z_C(f) + (Z_L(f) \parallel Z_R(f))$ of the
$\mathrm{TM}_1$ radiation mode of a Chu CMS antenna enclosed in a sphere of radius $a$. -/
noncomputable def chuImpedance (a c R f : ℝ) : ℂ :=
  chuCapImpedance a c R f + chuParallelRLImpedance a c R f

theorem chuImpedance_def (a c R f : ℝ) :
    chuImpedance a c R f = chuCapImpedance a c R f + chuParallelRLImpedance a c R f := by
  rfl

private lemma chu_c_add_I_ne_zero {a c f : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) + Complex.I * 2 * Real.pi * f * a) ≠ 0 := by
  intro h
  have hre : ((c : ℂ) + Complex.I * 2 * Real.pi * f * a).re = 0 := by
    rw [h, Complex.zero_re]
  have hre_val : ((c : ℂ) + Complex.I * 2 * Real.pi * f * a).re = c := by simp
  rw [hre_val] at hre
  exact hc hre

/-- Ladder-circuit Kirchhoff derivation of Chu's $\mathrm{TM}_1$ input impedance (Figure 2):
if the input current $I_1$ splits into parallel inductive and resistive branches
$I_1 = I_L + I_R$ with shared shunt node voltage $V_{\mathrm{shunt}} = Z_L I_L = R I_R$ and
input port voltage $V_1 = Z_C I_1 + V_{\mathrm{shunt}}$, then $V_1 = Z_{\mathrm{Chu}}(f) I_1$. -/
theorem chuImpedance_ohmLaw {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0)
    {V₁ V_shunt I₁ I_L I_R : ℂ}
    (hkcl : I₁ = I_L + I_R)
    (hL : V_shunt = chuIndImpedance a c R f * I_L)
    (hR_ohm : V_shunt = (R : ℂ) * I_R)
    (hkvl : V₁ = chuCapImpedance a c R f * I₁ + V_shunt) :
    V₁ = chuImpedance a c R f * I₁ := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hZL_ne : chuIndImpedance a c R f ≠ 0 := by
    rw [chuIndImpedance_def]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero two_ne_zero) hpiC)
      hfC) (div_ne_zero (mul_ne_zero haC hRC) hcC)
  have hcI : (c : ℂ) + Complex.I * 2 * Real.pi * f * a ≠ 0 := chu_c_add_I_ne_zero hc
  have hY_ne : 1 / chuIndImpedance a c R f + 1 / (R : ℂ) ≠ 0 := by
    intro h0
    have hmul :
        (1 / chuIndImpedance a c R f + 1 / (R : ℂ)) * (chuIndImpedance a c R f * R) = 0 := by
      rw [h0, zero_mul]
    rw [add_mul, ← mul_assoc, one_div_mul_cancel hZL_ne, one_mul,
      mul_comm (chuIndImpedance a c R f) R, ← mul_assoc, one_div_mul_cancel hRC, one_mul,
      chuIndImpedance_def] at hmul
    have hfac : (R : ℂ) + Complex.I * 2 * Real.pi * f * (a * R / c) =
        ((R : ℂ) / c) * ((c : ℂ) + Complex.I * 2 * Real.pi * f * a) := by
      field_simp [hcC]
    rw [hfac] at hmul
    exact (mul_ne_zero (div_ne_zero hRC hcC) hcI) hmul
  have hI_rel : I₁ = (1 / chuIndImpedance a c R f + 1 / (R : ℂ)) * V_shunt := by
    rw [hkcl, add_mul]
    congr 1
    · rw [hL, ← mul_assoc, one_div_mul_cancel hZL_ne, one_mul]
    · rw [hR_ohm, ← mul_assoc, one_div_mul_cancel hRC, one_mul]
  have hV_shunt : V_shunt = chuParallelRLImpedance a c R f * I₁ := by
    rw [hI_rel, ← mul_assoc, chuParallelRLImpedance_def, ← chuIndImpedance_def,
      one_div_mul_cancel hY_ne, one_mul]
  rw [hkvl, hV_shunt, ← add_mul, chuImpedance_def]

/-- Port-ratio form of Chu's $\mathrm{TM}_1$ input impedance (Eq. (1)):
$V_1 / I_1 = Z_{\mathrm{Chu}}(f)$ for any nonzero port current $I_1 \ne 0$. -/
theorem chuImpedance_eq_div {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0)
    {V₁ V_shunt I₁ I_L I_R : ℂ} (hI₁ : I₁ ≠ 0)
    (hkcl : I₁ = I_L + I_R)
    (hL : V_shunt = chuIndImpedance a c R f * I_L)
    (hR_ohm : V_shunt = (R : ℂ) * I_R)
    (hkvl : V₁ = chuCapImpedance a c R f * I₁ + V_shunt) :
    V₁ / I₁ = chuImpedance a c R f := by
  rw [chuImpedance_ohmLaw ha hc hR hf hkcl hL hR_ohm hkvl, mul_div_cancel_right₀ _ hI₁]

/-- Closed-form rational expression
$\frac{c^2 R + \mathrm{j}2\pi f c a R - (2\pi f a)^2 R}{\mathrm{j}2\pi f c a - (2\pi f a)^2}$
for the input impedance $Z_{\mathrm{Chu}}(f)$ of a Chu CMS antenna. -/
noncomputable def chuImpedanceClosedForm (a c R f : ℝ) : ℂ :=
  ((c : ℂ) ^ 2 * R + Complex.I * 2 * Real.pi * f * c * a * R - (2 * Real.pi * f * a) ^ 2 * R) /
    (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2)

theorem chuImpedanceClosedForm_def (a c R f : ℝ) :
    chuImpedanceClosedForm a c R f =
      ((c : ℂ) ^ 2 * R + Complex.I * 2 * Real.pi * f * c * a * R -
        (2 * Real.pi * f * a) ^ 2 * R) /
      (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2) := by
  rfl

private lemma chu_denom_ne_zero {a c f : ℝ} (ha : a ≠ 0) (hf : f ≠ 0) :
    (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2 : ℂ) ≠ 0 := by
  intro h
  have hre : (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2 : ℂ).re = 0 := by
    rw [h, Complex.zero_re]
  have hre_val :
      (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2 : ℂ).re =
        -(2 * Real.pi * f * a) ^ 2 := by
    simp [sq]
  rw [hre_val] at hre
  have hprod : 2 * Real.pi * f * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) ha
  exact hprod (sq_eq_zero_iff.mp (neg_eq_zero.mp hre))

/-- Equivalence between the ladder-circuit impedance sum and the closed-form rational formula for
Chu's $\mathrm{TM}_1$ input impedance $Z_{\mathrm{Chu}}(f)$. -/
theorem chuImpedance_eq_closedForm {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hf : f ≠ 0) :
    chuImpedance a c R f = chuImpedanceClosedForm a c R f := by
  unfold chuImpedance chuCapImpedance chuParallelRLImpedance chuImpedanceClosedForm
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hIw : (Complex.I * 2 * Real.pi * f * a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero two_ne_zero) hpiC) hfC) haC
  have hIwR : (Complex.I * 2 * Real.pi * f * a * R : ℂ) ≠ 0 := mul_ne_zero hIw hRC
  have hcI : ((c : ℂ) + Complex.I * 2 * Real.pi * f * a) ≠ 0 := chu_c_add_I_ne_zero hc
  have hCap :
      (1 / (Complex.I * 2 * Real.pi * f * (a / (c * R))) : ℂ) =
        (c * R) / (Complex.I * 2 * Real.pi * f * a) := by
    rw [mul_div_assoc', one_div_div]
  have hInd :
      (1 / (Complex.I * 2 * Real.pi * f * (a * R / c)) : ℂ) =
        c / (Complex.I * 2 * Real.pi * f * a * R) := by
    rw [mul_div_assoc', one_div_div]
    ring
  have hRL_inv :
      (c / (Complex.I * 2 * Real.pi * f * a * R) + 1 / (R : ℂ)) =
        ((c : ℂ) + Complex.I * 2 * Real.pi * f * a) / (Complex.I * 2 * Real.pi * f * a * R) := by
    rw [div_add_div _ _ hIwR hRC, div_eq_div_iff (mul_ne_zero hIwR hRC) hIwR]
    ring
  rw [hCap, hInd, hRL_inv, one_div_div, div_add_div _ _ hIw hcI]
  congr 1
  · linear_combination ((2 * (Real.pi : ℂ) * f * a) ^ 2 * R) * Complex.I_sq
  · linear_combination ((2 * (Real.pi : ℂ) * f * a) ^ 2) * Complex.I_sq

private lemma chuImpedance_eq_re_add_im {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0)
    (hf : f ≠ 0) :
    chuImpedance a c R f =
      Complex.ofReal ((2 * Real.pi * f * a) ^ 2 * R / (c ^ 2 + (2 * Real.pi * f * a) ^ 2)) +
      Complex.ofReal
        (-(c ^ 3 * R) / (2 * Real.pi * f * a * (c ^ 2 + (2 * Real.pi * f * a) ^ 2))) *
        Complex.I := by
  rw [chuImpedance_eq_closedForm ha hc hR hf, chuImpedanceClosedForm_def]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hfC : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hD : (Complex.I * 2 * Real.pi * f * c * a - (2 * Real.pi * f * a) ^ 2 : ℂ) ≠ 0 :=
    chu_denom_ne_zero ha hf
  have hsum_pos : 0 < c ^ 2 + (2 * Real.pi * f * a) ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hc) (sq_nonneg _)
  have hsumC : ((c : ℂ) ^ 2 + (2 * Real.pi * f * a) ^ 2) ≠ 0 := by
    exact_mod_cast hsum_pos.ne'
  have hwC : (2 * (Real.pi : ℂ) * f * a) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpiC) hfC) haC
  have hden2 : (2 * (Real.pi : ℂ) * f * a * ((c : ℂ) ^ 2 + (2 * Real.pi * f * a) ^ 2)) ≠ 0 :=
    mul_ne_zero hwC hsumC
  push_cast
  have hRHS :
      (2 * (Real.pi : ℂ) * f * a) ^ 2 * R / ((c : ℂ) ^ 2 + (2 * Real.pi * f * a) ^ 2) +
        -(c ^ 3 * R) / (2 * Real.pi * f * a * ((c : ℂ) ^ 2 + (2 * Real.pi * f * a) ^ 2)) *
          Complex.I =
        ((2 * (Real.pi : ℂ) * f * a) ^ 3 * R - (c : ℂ) ^ 3 * R * Complex.I) /
          (2 * Real.pi * f * a * ((c : ℂ) ^ 2 + (2 * Real.pi * f * a) ^ 2)) := by
    rw [div_mul_eq_mul_div, div_add_div _ _ hsumC hden2,
      div_eq_div_iff (mul_ne_zero hsumC hden2) hden2]
    ring
  rw [hRHS, div_eq_div_iff hD hden2]
  linear_combination ((c : ℂ) ^ 4 * R * (2 * Real.pi * f * a)) * Complex.I_sq

/-- Real part of Chu's $\mathrm{TM}_1$ input impedance:
$\Re\{Z_{\mathrm{Chu}}(f)\} = \frac{(2\pi f a)^2 R}{c^2 + (2\pi f a)^2}$. -/
theorem re_chuImpedance {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    (chuImpedance a c R f).re =
      (2 * Real.pi * f * a) ^ 2 * R / (c ^ 2 + (2 * Real.pi * f * a) ^ 2) := by
  rw [chuImpedance_eq_re_add_im ha hc hR hf]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

/-- Positivity of the radiation resistance (real part of $Z_{\mathrm{Chu}}(f)$) for any nonzero
sphere radius $a$, speed of light $c$, frequency $f$, and positive resistance $R > 0$. -/
theorem re_chuImpedance_pos {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hR : 0 < R) :
    0 < (chuImpedance a c R f).re := by
  rw [re_chuImpedance ha hc hR.ne' hf]
  have hprod : 2 * Real.pi * f * a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hf) ha
  exact div_pos (mul_pos (sq_pos_of_ne_zero hprod) hR)
    (add_pos (sq_pos_of_ne_zero hc) (sq_pos_of_ne_zero hprod))

/-- Strict upper bound $\Re\{Z_{\mathrm{Chu}}(f)\} < R$ on the radiation resistance for nonzero
$a, c, f$ and positive $R > 0$. -/
theorem re_chuImpedance_lt {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hf : f ≠ 0) (hR : 0 < R) :
    (chuImpedance a c R f).re < R := by
  rw [re_chuImpedance ha hc hR.ne' hf]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hden : 0 < c ^ 2 + (2 * Real.pi * f * a) ^ 2 :=
    add_pos_of_pos_of_nonneg hc2 (sq_nonneg _)
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Imaginary part of Chu's $\mathrm{TM}_1$ input impedance:
$\Im\{Z_{\mathrm{Chu}}(f)\} = -\frac{c^3 R}{2\pi f a (c^2 + (2\pi f a)^2)}$. -/
theorem im_chuImpedance {a c R f : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) (hf : f ≠ 0) :
    (chuImpedance a c R f).im =
      -(c ^ 3 * R) / (2 * Real.pi * f * a * (c ^ 2 + (2 * Real.pi * f * a) ^ 2)) := by
  rw [chuImpedance_eq_re_add_im ha hc hR hf]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- Strict negativity of the reactive part $\Im\{Z_{\mathrm{Chu}}(f)\}$ for positive physical
parameters $a, c, R, f > 0$ (capacitive dominance at finite size). -/
theorem im_chuImpedance_neg {a c R f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f) :
    (chuImpedance a c R f).im < 0 := by
  rw [im_chuImpedance ha.ne' hc.ne' hR.ne' hf.ne']
  have hnum : -(c ^ 3 * R) < 0 := neg_neg_of_pos (mul_pos (pow_pos hc 3) hR)
  have hprod : 0 < 2 * Real.pi * f * a :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) ha
  have hden : 0 < 2 * Real.pi * f * a * (c ^ 2 + (2 * Real.pi * f * a) ^ 2) :=
    mul_pos hprod (add_pos (sq_pos_of_pos hc) (sq_pos_of_pos hprod))
  exact div_neg_of_neg_of_pos hnum hden

/-- Chu's $\mathrm{TM}_1$ input impedance is strictly non-real (not equal to its complex conjugate)
for positive physical parameters $a, c, R, f > 0$. -/
theorem chuImpedance_ne_star {a c R f : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 < R) (hf : 0 < f) :
    chuImpedance a c R f ≠ star (chuImpedance a c R f) := by
  intro h
  have him := congr_arg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  have hneg := im_chuImpedance_neg ha hc hR hf
  linarith

/-! ### Section II-B: Mutual Coupling Model Between Two Chu's CMS Antennas -/

/-- Transverse distance factor
$\frac{1}{\mathrm{j}k_0 d} + \frac{1}{(\mathrm{j}k_0 d)^2} + \frac{1}{(\mathrm{j}k_0 d)^3}$
in the mutual coupling impedance between two Chu CMS dipole antennas. -/
noncomputable def dipoleTransverseFactor (k₀ d : ℝ) : ℂ :=
  1 / (Complex.I * k₀ * d) + 1 / (Complex.I * k₀ * d) ^ 2 + 1 / (Complex.I * k₀ * d) ^ 3

theorem dipoleTransverseFactor_def (k₀ d : ℝ) :
    dipoleTransverseFactor k₀ d =
      1 / (Complex.I * k₀ * d) + 1 / (Complex.I * k₀ * d) ^ 2 + 1 / (Complex.I * k₀ * d) ^ 3 := by
  rfl

/-- Radial distance factor
$\frac{1}{(\mathrm{j}k_0 d)^2} + \frac{1}{(\mathrm{j}k_0 d)^3}$
in the mutual coupling impedance between two Chu CMS dipole antennas. -/
noncomputable def dipoleRadialFactor (k₀ d : ℝ) : ℂ :=
  1 / (Complex.I * k₀ * d) ^ 2 + 1 / (Complex.I * k₀ * d) ^ 3

theorem dipoleRadialFactor_def (k₀ d : ℝ) :
    dipoleRadialFactor k₀ d =
      1 / (Complex.I * k₀ * d) ^ 2 + 1 / (Complex.I * k₀ * d) ^ 3 := by
  rfl

/-- Mutual coupling impedance $\mathcal{MC}(d, \beta, \gamma)$ between two Chu CMS antennas with
self-impedances $Z_{\mathrm{T}}$ and $Z_{\mathrm{R}}$, separated by distance $d$ at free-space
wavenumber $k_0$, and oriented at angles $\beta$ and $\gamma$ with respect to their connecting
axis. -/
noncomputable def chuMutualCoupling (Z_T Z_R : ℂ) (k₀ d β γ : ℝ) : ℂ :=
  (-3 * (Real.sqrt (Z_T.re * Z_R.re) : ℂ)) *
    ((1 / 2 : ℂ) * Real.sin β * Real.sin γ * dipoleTransverseFactor k₀ d +
      Real.cos γ * Real.cos β * dipoleRadialFactor k₀ d) *
    Complex.exp (-Complex.I * k₀ * d)

theorem chuMutualCoupling_def (Z_T Z_R : ℂ) (k₀ d β γ : ℝ) :
    chuMutualCoupling Z_T Z_R k₀ d β γ =
      (-3 * (Real.sqrt (Z_T.re * Z_R.re) : ℂ)) *
        ((1 / 2 : ℂ) * Real.sin β * Real.sin γ * dipoleTransverseFactor k₀ d +
          Real.cos γ * Real.cos β * dipoleRadialFactor k₀ d) *
        Complex.exp (-Complex.I * k₀ * d) := by
  rfl

/-- Electromagnetic reciprocity of Chu's mutual coupling model:
$Z_{\mathrm{TR}} = Z_{\mathrm{RT}}$ under simultaneous exchange of the two antenna self-impedances
$(Z_{\mathrm{T}}, Z_{\mathrm{R}})$ and orientation angles $(\beta, \gamma)$. -/
theorem chuMutualCoupling_reciprocity (Z_T Z_R : ℂ) (k₀ d β γ : ℝ) :
    chuMutualCoupling Z_T Z_R k₀ d β γ = chuMutualCoupling Z_R Z_T k₀ d γ β := by
  unfold chuMutualCoupling
  rw [mul_comm Z_T.re Z_R.re]
  ring

/-- Symmetry of the mutual coupling impedance $\mathcal{MC}(d, \beta, \gamma)$ with respect to the
orientation angles $\beta$ and $\gamma$ for identical antenna elements ($Z_{\mathrm{T}} =
Z_{\mathrm{R}} = Z$). -/
theorem chuMutualCoupling_self_angle_comm (Z : ℂ) (k₀ d β γ : ℝ) :
    chuMutualCoupling Z Z k₀ d β γ = chuMutualCoupling Z Z k₀ d γ β :=
  chuMutualCoupling_reciprocity Z Z k₀ d β γ

/-- Orientation-axis reversal reciprocity for Figure 3: reversing the directed axis connecting
the two Chu CMS antennas transforms $(\beta, \gamma) \mapsto (\pi - \gamma, \pi - \beta)$ while
preserving the mutual coupling impedance. -/
theorem chuMutualCoupling_reciprocity_pi_sub (Z_T Z_R : ℂ) (k₀ d β γ : ℝ) :
    chuMutualCoupling Z_T Z_R k₀ d β γ =
      chuMutualCoupling Z_R Z_T k₀ d (Real.pi - γ) (Real.pi - β) := by
  unfold chuMutualCoupling
  rw [mul_comm Z_T.re Z_R.re, Real.sin_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub,
    Real.cos_pi_sub]
  push_cast
  ring

/-- Broadside specialization ($\beta = \gamma = \pi / 2$) of Chu's mutual coupling impedance
(Eq. (2)): two parallel dipoles perpendicular to their connecting axis retain only the
transverse coupling factor $\frac{1}{2} \left(\frac{1}{\mathrm{j}k_0 d} +
\frac{1}{(\mathrm{j}k_0 d)^2} + \frac{1}{(\mathrm{j}k_0 d)^3}\right)$. -/
theorem chuMutualCoupling_broadside (Z_T Z_R : ℂ) (k₀ d : ℝ) :
    chuMutualCoupling Z_T Z_R k₀ d (Real.pi / 2) (Real.pi / 2) =
      (-3 / 2 * (Real.sqrt (Z_T.re * Z_R.re) : ℂ)) *
        dipoleTransverseFactor k₀ d * Complex.exp (-Complex.I * k₀ * d) := by
  rw [chuMutualCoupling_def, Real.sin_pi_div_two, Real.cos_pi_div_two]
  push_cast
  ring

/-- Collinear specialization ($\beta = \gamma = 0$) of Chu's mutual coupling impedance (Eq. (2)):
two end-to-end dipoles aligned along their connecting axis retain only the radial coupling factor
$\frac{1}{(\mathrm{j}k_0 d)^2} + \frac{1}{(\mathrm{j}k_0 d)^3}$. -/
theorem chuMutualCoupling_collinear (Z_T Z_R : ℂ) (k₀ d : ℝ) :
    chuMutualCoupling Z_T Z_R k₀ d 0 0 =
      (-3 * (Real.sqrt (Z_T.re * Z_R.re) : ℂ)) *
        dipoleRadialFactor k₀ d * Complex.exp (-Complex.I * k₀ * d) := by
  rw [chuMutualCoupling_def, Real.sin_zero, Real.cos_zero]
  push_cast
  ring

/-- Mutual impedance matrix $\bm{Z}_{\mathrm{S}}$ of an intelligent reflective surface (IRS)
composed of Chu CMS elements indexed by `ιS`, with self-impedances `Z_self` on the diagonal and
pairwise mutual coupling impedances `chuMutualCoupling` off the diagonal. Here `angle m n` and
`angle n m` denote the orientation angles $\beta$ and $\gamma$ of elements `m` and `n` measured
with respect to a shared directed connecting axis for the pair `{m, n}` (as in Figure 3). -/
noncomputable def irsImpedanceMatrix {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) : Matrix ιS ιS ℂ :=
  Matrix.of fun m n ↦
    if m = n then Z_self m
    else chuMutualCoupling (Z_self m) (Z_self n) k₀ (dist m n) (angle m n) (angle n m)

theorem irsImpedanceMatrix_def {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) :
    irsImpedanceMatrix Z_self k₀ dist angle =
      Matrix.of fun m n ↦
        if m = n then Z_self m
        else chuMutualCoupling (Z_self m) (Z_self n) k₀ (dist m n) (angle m n) (angle n m) := by
  rfl

@[simp]
theorem irsImpedanceMatrix_apply_same {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) (m : ιS) :
    irsImpedanceMatrix Z_self k₀ dist angle m m = Z_self m := by
  simp [irsImpedanceMatrix]

theorem irsImpedanceMatrix_apply_ne {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) {m n : ιS} (h : m ≠ n) :
    irsImpedanceMatrix Z_self k₀ dist angle m n =
      chuMutualCoupling (Z_self m) (Z_self n) k₀ (dist m n) (angle m n) (angle n m) := by
  simp [irsImpedanceMatrix, h]

/-- Reciprocity (matrix symmetry $\bm{Z}_{\mathrm{S}}^{\mathsf{T}} = \bm{Z}_{\mathrm{S}}$) of the
IRS mutual impedance matrix whenever inter-element distances are symmetric. -/
theorem isSymm_irsImpedanceMatrix {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) (hdist : ∀ m n, dist m n = dist n m) :
    (irsImpedanceMatrix Z_self k₀ dist angle).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, irsImpedanceMatrix, Matrix.of_apply]
  by_cases h : m = n
  · subst h
    simp
  · have h' : n ≠ m := Ne.symm h
    simp only [h, h', ↓reduceIte, hdist n m]
    exact chuMutualCoupling_reciprocity (Z_self n) (Z_self m) k₀ (dist m n) (angle n m) (angle m n)

/-- Setting off-diagonal mutual coupling entries of $\bm{Z}_{\mathrm{S}}$ to zero yields the
decoupled diagonal IRS impedance matrix $\mathrm{diag}(Z_{\mathrm{self}})$ comparing Scenario 1
(full mutual coupling) and Scenario 2 (decoupled model) in Section V. -/
@[simp]
theorem diagMatrix_irsImpedanceMatrix {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) :
    diagMatrix (irsImpedanceMatrix Z_self k₀ dist angle) = Matrix.diagonal Z_self := by
  ext m n
  by_cases h : m = n
  · subst h
    simp
  · simp [h]

/-- Euclidean center-to-center distance between elements on a uniform $N_{s_1} \times N_{s_2}$
planar 2D IRS grid with inter-element spacing $\delta$ (Figure 5 and Sections III, V). -/
noncomputable def irsGridDist {N₁ N₂ : ℕ} (δ : ℝ) (p q : Fin N₁ × Fin N₂) : ℝ :=
  δ * Real.sqrt (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2)

theorem irsGridDist_def {N₁ N₂ : ℕ} (δ : ℝ) (p q : Fin N₁ × Fin N₂) :
    irsGridDist δ p q = δ * Real.sqrt (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) := by
  rfl

/-- The planar 2D IRS grid distance is symmetric. -/
theorem irsGridDist_symm {N₁ N₂ : ℕ} (δ : ℝ) (p q : Fin N₁ × Fin N₂) :
    irsGridDist δ p q = irsGridDist δ q p := by
  simp only [irsGridDist_def]
  rw [sub_sq (p.1 : ℝ) q.1, sub_sq (q.1 : ℝ) p.1, sub_sq (p.2 : ℝ) q.2, sub_sq (q.2 : ℝ) p.2]
  ring_nf

/-- Shared-axis orientation angle
$\beta = \gamma = \arccos\big(\frac{|p_2 - q_2|}{\sqrt{(p_1 - q_1)^2 + (p_2 - q_2)^2}}\big)
\in [0, \pi / 2]$ for parallel Chu CMS dipoles aligned along the second grid axis on a uniform
$N_{s_1} \times N_{s_2}$ planar 2D IRS grid (Figure 5). -/
noncomputable def irsGridParallelAngle {N₁ N₂ : ℕ} (p q : Fin N₁ × Fin N₂) : ℝ :=
  Real.arccos
    (|(p.2 : ℝ) - q.2| / Real.sqrt (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2))

theorem irsGridParallelAngle_def {N₁ N₂ : ℕ} (p q : Fin N₁ × Fin N₂) :
    irsGridParallelAngle p q =
      Real.arccos
        (|(p.2 : ℝ) - q.2| / Real.sqrt (((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2)) := by
  rfl

/-- Symmetry of the shared-axis parallel-dipole planar grid angle. -/
theorem irsGridParallelAngle_symm {N₁ N₂ : ℕ} (p q : Fin N₁ × Fin N₂) :
    irsGridParallelAngle p q = irsGridParallelAngle q p := by
  simp only [irsGridParallelAngle_def, abs_sub_comm]
  congr 3
  ring_nf

/-- Distinct elements sharing the second grid coordinate ($p_1 \ne q_1$, $p_2 = q_2$) lie
broadside to one another with orientation angle $\pi / 2$. -/
theorem irsGridParallelAngle_broadside {N₁ N₂ : ℕ} {p q : Fin N₁ × Fin N₂}
    (hpq₁ : p.1 ≠ q.1) (hpq₂ : p.2 = q.2) :
    irsGridParallelAngle p q = Real.pi / 2 := by
  rw [irsGridParallelAngle_def, hpq₂, sub_self, abs_zero]
  have hne : (p.1 : ℝ) - q.1 ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_injective.ne hpq₁))
  have hden : Real.sqrt (((p.1 : ℝ) - q.1) ^ 2 + (0 : ℝ) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _))).ne'
  rw [(div_eq_iff hden).mpr (zero_mul _).symm, Real.arccos_zero]

/-- Distinct elements sharing the first grid coordinate ($p_1 = q_1$, $p_2 \ne q_2$) are collinear
along the dipole axis with orientation angle $0$. -/
theorem irsGridParallelAngle_collinear {N₁ N₂ : ℕ} {p q : Fin N₁ × Fin N₂}
    (hpq₁ : p.1 = q.1) (hpq₂ : p.2 ≠ q.2) :
    irsGridParallelAngle p q = 0 := by
  have hne : ((p.2 : ℝ) - q.2) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_injective.ne hpq₂))
  simp [irsGridParallelAngle_def, hpq₁, Real.sqrt_sq_eq_abs, div_self (abs_ne_zero.mpr hne)]

/-- Symmetry of the mutual impedance matrix on a uniform $N_{s_1} \times N_{s_2}$ planar 2D IRS
grid. -/
theorem isSymm_irsGridImpedanceMatrix {N₁ N₂ : ℕ} (Z_self : Fin N₁ × Fin N₂ → ℂ) (k₀ δ : ℝ)
    (angle : Fin N₁ × Fin N₂ → Fin N₁ × Fin N₂ → ℝ) :
    (irsImpedanceMatrix Z_self k₀ (irsGridDist δ) angle).IsSymm :=
  isSymm_irsImpedanceMatrix Z_self k₀ (irsGridDist δ) angle (irsGridDist_symm δ)

/-! ### Section III-A: Multi-Path Transimpedance Matrices -/

/-- Phase shift $\phi = \pi - \arctan(2\pi f a_{\mathrm{X}} / c) -
\arctan(2\pi f a_{\mathrm{Y}} / c)$ induced by the finite Chu sphere radii $a_{\mathrm{X}}$ and
$a_{\mathrm{Y}}$ of the transmit and receive antenna elements. -/
noncomputable def multipathPhase (f c a_X a_Y : ℝ) : ℝ :=
  Real.pi - Real.arctan (2 * Real.pi * f * a_X / c) - Real.arctan (2 * Real.pi * f * a_Y / c)

theorem multipathPhase_def (f c a_X a_Y : ℝ) :
    multipathPhase f c a_X a_Y =
      Real.pi - Real.arctan (2 * Real.pi * f * a_X / c) -
        Real.arctan (2 * Real.pi * f * a_Y / c) := by
  rfl

theorem multipathPhase_comm (f c a_X a_Y : ℝ) :
    multipathPhase f c a_X a_Y = multipathPhase f c a_Y a_X := by
  unfold multipathPhase
  ring

/-- Array steering vector
$\bm{a}_{\mathrm{X}}(\theta) = [1, e^{-\mathrm{j}\frac{2\pi}{\lambda}\delta\cos\theta}, \dots,
e^{-\mathrm{j}\frac{2\pi}{\lambda}(N-1)\delta\cos\theta}]^{\mathsf{T}}$ for an $N$-element array
with wavelength $\lambda$, inter-element spacing $\delta$, and angle of arrival/departure $\theta$.
-/
noncomputable def steeringVector (N : ℕ) (wavelength δ θ : ℝ) : Fin N → ℂ :=
  fun k ↦ Complex.exp (-Complex.I * (2 * Real.pi / wavelength) * (k.1 : ℂ) * δ * Real.cos θ)

theorem steeringVector_def (N : ℕ) (wavelength δ θ : ℝ) :
    steeringVector N wavelength δ θ = fun k ↦
      Complex.exp (-Complex.I * (2 * Real.pi / wavelength) * (k.1 : ℂ) * δ * Real.cos θ) := by
  rfl

@[grind =]
theorem steeringVector_apply (N : ℕ) (wavelength δ θ : ℝ) (k : Fin N) :
    steeringVector N wavelength δ θ k =
      Complex.exp (-Complex.I * (2 * Real.pi / wavelength) * (k.1 : ℂ) * δ * Real.cos θ) := by
  rfl

@[simp]
theorem steeringVector_zero {N : ℕ} (hN : 0 < N) (wavelength δ θ : ℝ) :
    steeringVector N wavelength δ θ ⟨0, hN⟩ = 1 := by
  simp [steeringVector]

@[simp]
theorem norm_steeringVector_apply (N : ℕ) (wavelength δ θ : ℝ) (k : Fin N) :
    ‖steeringVector N wavelength δ θ k‖ = 1 := by
  rw [steeringVector_apply]
  have hEq :
      -Complex.I * (2 * Real.pi / wavelength) * (k.1 : ℂ) * δ * Real.cos θ =
        ((-(2 * Real.pi / wavelength * (k.1 : ℝ) * δ * Real.cos θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hEq]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Diagonal matrix square root $\mathrm{diag}(\Re\{\bm{Z}(f)\})^{1/2}$ of the real part of the
diagonal entries of an impedance matrix $\bm{Z}(f)$. -/
noncomputable def realDiagSqrt {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (Z i i).re : ℂ)

theorem realDiagSqrt_def {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) :
    realDiagSqrt Z = Matrix.diagonal fun i ↦ (Real.sqrt (Z i i).re : ℂ) := by
  rfl

@[simp]
theorem realDiagSqrt_apply_same {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) (i : n) :
    realDiagSqrt Z i i = (Real.sqrt (Z i i).re : ℂ) := by
  simp [realDiagSqrt]

@[simp]
theorem realDiagSqrt_apply_ne {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) {i j : n}
    (h : i ≠ j) : realDiagSqrt Z i j = 0 := by
  simp [realDiagSqrt, Matrix.diagonal_apply_ne _ h]

theorem isDiag_realDiagSqrt {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) :
    (realDiagSqrt Z).IsDiag :=
  Matrix.isDiag_diagonal _

theorem isSymm_realDiagSqrt {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) :
    (realDiagSqrt Z).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Squaring $\mathrm{diag}(\Re\{\bm{Z}(f)\})^{1/2}$ recovers the diagonal real-part matrix
$\mathrm{diag}(\Re\{\bm{Z}(f)\})$ whenever the diagonal real parts are non-negative (passive
antenna elements). -/
theorem realDiagSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ)
    (hZ : ∀ i, 0 ≤ (Z i i).re) :
    realDiagSqrt Z * realDiagSqrt Z = Matrix.diagonal fun i ↦ ((Z i i).re : ℂ) := by
  unfold realDiagSqrt
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact_mod_cast Real.mul_self_sqrt (hZ i)

@[simp]
theorem realDiagSqrt_diagMatrix {n : Type*} [DecidableEq n] (Z : Matrix n n ℂ) :
    realDiagSqrt (diagMatrix Z) = realDiagSqrt Z := by
  unfold realDiagSqrt
  congr 1
  ext i
  simp

@[simp]
theorem realDiagSqrt_irsImpedanceMatrix {ιS : Type*} [DecidableEq ιS] (Z_self : ιS → ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) :
    realDiagSqrt (irsImpedanceMatrix Z_self k₀ dist angle) =
      Matrix.diagonal fun i ↦ (Real.sqrt (Z_self i).re : ℂ) := by
  unfold realDiagSqrt
  congr 1
  ext i
  simp

/-- Diagonal real-part square root $\mathrm{diag}(\Re\{\bm{Z}_{\mathrm{S}}\})^{1/2}$ for an IRS
with uniform element self-impedance $Z$. -/
theorem realDiagSqrt_irsImpedanceMatrix_const {ιS : Type*} [DecidableEq ιS] (Z : ℂ) (k₀ : ℝ)
    (dist : ιS → ιS → ℝ) (angle : ιS → ιS → ℝ) :
    realDiagSqrt (irsImpedanceMatrix (fun _ ↦ Z) k₀ dist angle) =
      (Real.sqrt Z.re : ℂ) • (1 : Matrix ιS ιS ℂ) := by
  rw [realDiagSqrt_irsImpedanceMatrix]
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Multi-path transimpedance matrix $\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f)$ from transmitter array
$\mathrm{X}$ ($N_{\mathrm{X}}$ elements) to receiver array $\mathrm{Y}$ ($N_{\mathrm{Y}}$ elements)
with $L$ propagation paths:
$$\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f) = \frac{c\sqrt{G_{\mathrm{X}} G_{\mathrm{Y}}}}{2\pi f
d^{\alpha / 2}} \mathrm{diag}(\Re\{\bm{Z}_{\mathrm{Y}}(f)\})^{1/2}
\left(\sum_{\ell=1}^{L} \bm{a}_{\mathrm{Y}}(\theta_{\mathrm{Y},\ell})
\bm{a}_{\mathrm{X}}^{\mathsf{T}}(\theta_{\mathrm{X},\ell})\right)
\mathrm{diag}(\Re\{\bm{Z}_{\mathrm{X}}(f)\})^{1/2} e^{-\mathrm{j}\phi}.$$ -/
noncomputable def multipathTransimpedance {N_Y N_X L : ℕ}
    (c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X : ℝ)
    (Z_Y : Matrix (Fin N_Y) (Fin N_Y) ℂ) (Z_X : Matrix (Fin N_X) (Fin N_X) ℂ)
    (θ_Y θ_X : Fin L → ℝ) : Matrix (Fin N_Y) (Fin N_X) ℂ :=
  (((c * Real.sqrt (G_X * G_Y) / (2 * Real.pi * f * d ^ (α / 2)) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * multipathPhase f c a_X a_Y)) •
    (realDiagSqrt Z_Y *
      (∑ l : Fin L,
        Matrix.vecMulVec (steeringVector N_Y wavelength δ_Y (θ_Y l))
          (steeringVector N_X wavelength δ_X (θ_X l))) *
      realDiagSqrt Z_X)

theorem multipathTransimpedance_def {N_Y N_X L : ℕ}
    (c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X : ℝ)
    (Z_Y : Matrix (Fin N_Y) (Fin N_Y) ℂ) (Z_X : Matrix (Fin N_X) (Fin N_X) ℂ)
    (θ_Y θ_X : Fin L → ℝ) :
    multipathTransimpedance c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X Z_Y Z_X θ_Y θ_X =
      (((c * Real.sqrt (G_X * G_Y) / (2 * Real.pi * f * d ^ (α / 2)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * multipathPhase f c a_X a_Y)) •
        (realDiagSqrt Z_Y *
          (∑ l : Fin L,
            Matrix.vecMulVec (steeringVector N_Y wavelength δ_Y (θ_Y l))
              (steeringVector N_X wavelength δ_X (θ_X l))) *
          realDiagSqrt Z_X) := by
  rfl

/-- Since the multi-path transimpedance matrix $\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f)$ depends on
$\bm{Z}_{\mathrm{Y}}$ and $\bm{Z}_{\mathrm{X}}$ only through their diagonal real parts
$\mathrm{diag}(\Re\{\bm{Z}(f)\})^{1/2}$, replacing $\bm{Z}_{\mathrm{Y}}$ and $\bm{Z}_{\mathrm{X}}$
by their decoupled diagonal counterparts $\mathrm{diag}(\bm{Z}_{\mathrm{Y}})$ and
$\mathrm{diag}(\bm{Z}_{\mathrm{X}})$ leaves $\bm{Z}_{\mathrm{YX}}^{\mathrm{MP}}(f)$ unchanged. -/
@[simp]
theorem multipathTransimpedance_diagMatrix_eq {N_Y N_X L : ℕ}
    (c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X : ℝ)
    (Z_Y : Matrix (Fin N_Y) (Fin N_Y) ℂ) (Z_X : Matrix (Fin N_X) (Fin N_X) ℂ)
    (θ_Y θ_X : Fin L → ℝ) :
    multipathTransimpedance c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X
        (diagMatrix Z_Y) (diagMatrix Z_X) θ_Y θ_X =
      multipathTransimpedance c G_X G_Y f d α a_X a_Y wavelength δ_Y δ_X Z_Y Z_X θ_Y θ_X := by
  simp [multipathTransimpedance]

end Papers.arxiv_2302_11130
