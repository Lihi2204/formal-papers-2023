module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2307_15899.LawsonCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# 1dx-2dv Fourier Vlasov–Maxwell Exact Matrix Exponential and Poisson Conservation (Appendix D)

Formalization of Appendix D of Nicolas Crouseilles and Xue Hong, *Exponential DG methods for
Vlasov equations* (`arXiv:2307.15899`):

1. State index `Fourier1D2VIdx` and linear block operator `fourier1D2VLinearMatrix` ($L$, eq.
   `\eqref{L_fourier}`, L2492–2504) acting on
   $U = (\hat{\mathbf{f}}_k, \hat{B}_k, \hat{E}_{2,k}, \hat{E}_{1,k})^T$.
2. Homogeneous 1D Fourier Maxwell $3 \times 3$ matrix `fourierMaxwell1DMatrix` and exact
   closed-form exponential `exp_fourierMaxwell1DMatrix` (L2530–2534, L2657–2669).
3. Coupling coefficients `fourierAlpha` ($\alpha_{j_1}$, L2548) and `fourierBeta` ($\beta_{j_1}$,
   L2549) with exact initial values and ODE derivatives, closed-form matrix exponential
   `fourier1D2VExpMatrix` (with the repaired factor $\Delta t$ in ${}_e\mathcal{E}_{1,k}$ matching
   proof L2623), and **Appendix D Proposition** (`appendixD_exp_fourier1D2V`, L2519–2563):
   $\exp(\Delta t\, L) = \mathrm{fourier1D2VExpMatrix}(\Delta t)$ for all $k \ne 0$ and
   $v_{1, j_1} \ne \pm 1$.
4. Discrete Poisson linear invariant `fourier1D2VPoissonResidual` and exact preservation of
   $i k \hat{E}_{1,k}^n = \Delta v_1 \Delta v_2 \sum_{j_2, j_1} \hat{f}_{k, j_1, j_2}^n$ under
   Lawson Euler and arbitrary explicit $s$-stage Lawson Runge–Kutta integrators (including CD4).

## Main declarations

- `Fourier1D2VIdx`, `fourier1D2VDistPart`, `fourier1D2VBPart`, `fourier1D2VE2Part`,
  `fourier1D2VE1Part`, `fourier1D2VState`, `fourier1D2VLinearMatrix`
- `fourierMaxwell1DMatrix`, `fourierMaxwell1DExp`, `exp_fourierMaxwell1DMatrix`
- `fourierAlpha`, `fourierBeta`, `fourierAlpha_zero`, `fourierBeta_zero`,
  `hasDerivAt_fourierAlpha`, `hasDerivAt_fourierBeta`
- `fourier1D2VExpMatrix`, `appendixD_exp_fourier1D2V`
- `fourier1D2VPoissonResidual`, `fourier1D2VPoissonResidual_linear_eq_zero`,
  `fourier1D2VNonlinear`, `fourier1D2V_lawsonEuler_poisson`, `fourier1D2V_lawsonRK_poisson`,
  `fourier1D2V_lawsonRK_CD4_poisson`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Appendix D: eq. `\eqref{eq:model_fourier}`–`\eqref{L_fourier}`
  (L2444–2510), Appendix D Proposition (L2519–2563), and proof (L2565–2794).

## Formalization Notes

See `README.md#formalization-notes`:
- In L2544, the proposition statement omits $\Delta t$ in ${}_e\mathcal{E}_{1,k}$, writing
  $\frac{i\Delta v_1 \Delta v_2}{k}(1 - e^{-i k \vec{v}_1})$; the proof at L2623 yields the
  exact formula $\frac{i\Delta v_1 \Delta v_2}{k}(1 - e^{-i k \Delta t \vec{v}_1})$, formalized
  here.
- In L2608–2609, the intermediate $3 \times 3$ display writes $+i\sin(k\Delta t)$ instead of the
  correct $-i\sin(k\Delta t)$ appearing in the proposition statement (L2530–2532) and L2666–2667.
-/

namespace Papers.arxiv_2307_15899

open Matrix

public section

noncomputable section

private lemma fin3_cases_1d {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasDerivAt_ofReal_cos_mul_left (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (k * s) : ℂ)) (-(k : ℂ) * (Real.sin (k * t) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (k * s)) (-Real.sin (k * t) * k) t :=
    (Real.hasDerivAt_cos (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos (k * s) : ℂ)) ((-Real.sin (k * t) * k : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private lemma hasDerivAt_ofReal_sin_mul_left (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (k * s) : ℂ)) ((k : ℂ) * (Real.cos (k * t) : ℂ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (k * s)) (Real.cos (k * t) * k) t :=
    (Real.hasDerivAt_sin (k * t)).comp t (by simpa using (hasDerivAt_id t).const_mul k)
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin (k * s) : ℂ)) ((Real.cos (k * t) * k : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul]
  ring

private lemma hasDerivAt_cexp_const_mul_1d (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ c * z) c (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul c
    exact (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) hmul
  convert h1.comp_ofReal using 1
  ring

/-! ### 1. State Index and 1dx-2dv Fourier Linear Operator `L` (eq. `L_fourier`, L2492) -/

/-- State index for the 1dx-2dv Fourier Vlasov–Maxwell system (L2463–2504): left indices
`(j2, j1)` label $\hat{f}_{k, j_1, j_2}$, and right indices `0, 1, 2` label
$(\hat{B}_k, \hat{E}_{2,k}, \hat{E}_{1,k})$. -/
abbrev Fourier1D2VIdx (Nv1 Nv2 : ℕ) := (Fin Nv2 × Fin Nv1) ⊕ Fin 3

/-- Distribution component $\hat{f}_{k, j_1, j_2}$ of a 1dx-2dv Fourier state. -/
def fourier1D2VDistPart {Nv1 Nv2 : ℕ} (U : Fourier1D2VIdx Nv1 Nv2 → ℂ)
    (j : Fin Nv2 × Fin Nv1) : ℂ :=
  U (Sum.inl j)

/-- Magnetic field $\hat{B}_k$ (field index `0`). -/
def fourier1D2VBPart {Nv1 Nv2 : ℕ} (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 0)

/-- Transverse electric field $\hat{E}_{2,k}$ (field index `1`). -/
def fourier1D2VE2Part {Nv1 Nv2 : ℕ} (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 1)

/-- Longitudinal electric field $\hat{E}_{1,k}$ (field index `2`). -/
def fourier1D2VE1Part {Nv1 Nv2 : ℕ} (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 2)

/-- Assemble a 1dx-2dv Fourier state
$U = (\hat{\mathbf{f}}_k, \hat{B}_k, \hat{E}_{2,k}, \hat{E}_{1,k})$. -/
def fourier1D2VState {Nv1 Nv2 : ℕ} (f : Fin Nv2 × Fin Nv1 → ℂ) (B E2 E1 : ℂ) :
    Fourier1D2VIdx Nv1 Nv2 → ℂ
  | Sum.inl j => f j
  | Sum.inr i =>
      match i.1 with
      | 0 => B
      | 1 => E2
      | _ => E1

/-- Entry evaluation of `fourier1D2VDistPart`. -/
@[simp]
lemma fourier1D2VDistPart_apply {Nv1 Nv2 : ℕ} (U : Fourier1D2VIdx Nv1 Nv2 → ℂ)
    (j : Fin Nv2 × Fin Nv1) :
    fourier1D2VDistPart U j = U (Sum.inl j) := by
  rfl

/-! ### 2. Homogeneous 1D Fourier Maxwell $3 \times 3$ Exponential -/

/-- Homogeneous 1D Fourier Maxwell $3 \times 3$ block matrix (L2498–2500, L2598–2604) acting on
$(\hat{B}_k, \hat{E}_{2,k}, \hat{E}_{1,k})^T$. -/
def fourierMaxwell1DMatrix (kmode : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, -(Complex.I * (kmode : ℂ)), 0],
    ![-(Complex.I * (kmode : ℂ)), 0, 0],
    ![0, 0, 0]]

/-- Exact closed-form exponential of the homogeneous 1D Fourier Maxwell block
(L2530–2534, L2666–2667): $\cos(k\Delta t)$ on the $(0,0),(1,1)$ diagonal,
$-i\sin(k\Delta t)$ on $(0,1),(1,0)$, and $1$ at $(2,2)$. -/
def fourierMaxwell1DExp (kmode dt : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![(Real.cos (kmode * dt) : ℂ), -(Complex.I * (Real.sin (kmode * dt) : ℂ)), 0],
    ![-(Complex.I * (Real.sin (kmode * dt) : ℂ)), (Real.cos (kmode * dt) : ℂ), 0],
    ![0, 0, 1]]

/-- Linear block matrix $L$ of the 1dx-2dv Fourier Vlasov–Maxwell system
(eq. `\eqref{L_fourier}`, L2492–2504). -/
def fourier1D2VLinearMatrix {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) :
    Matrix (Fourier1D2VIdx Nv1 Nv2) (Fourier1D2VIdx Nv1 Nv2) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (j2, j1), Sum.inl (j2', j1') =>
        if j2 = j2' ∧ j1 = j1' then -(Complex.I * (kmode : ℂ) * (v1 j1 : ℂ)) else 0
    | Sum.inr i, Sum.inr j => fourierMaxwell1DMatrix kmode i j
    | Sum.inr i, Sum.inl (j2, j1) =>
        match i.1 with
        | 1 => -((dv1 * dv2 * v2 j2 : ℝ) : ℂ)
        | 2 => -((dv1 * dv2 * v1 j1 : ℝ) : ℂ)
        | _ => 0
    | Sum.inl _, Sum.inr _ => 0

/-- Initial value `fourierMaxwell1DExp kmode 0 = 1`. -/
theorem fourierMaxwell1DExp_zero (kmode : ℝ) : fourierMaxwell1DExp kmode 0 = 1 := by
  ext i j
  induction i using fin3_cases_1d <;> induction j using fin3_cases_1d <;>
    simp [fourierMaxwell1DExp]

/-- Entrywise derivative of `fourierMaxwell1DExp` matching
`fourierMaxwell1DMatrix kmode * fourierMaxwell1DExp kmode t`. -/
private lemma hasDerivAt_fourierMaxwell1DExp_entry (kmode t : ℝ) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ fourierMaxwell1DExp kmode s i j)
      ((fourierMaxwell1DMatrix kmode * fourierMaxwell1DExp kmode t) i j) t := by
  have hcos := hasDerivAt_ofReal_cos_mul_left kmode t
  have hsin := hasDerivAt_ofReal_sin_mul_left kmode t
  induction i using fin3_cases_1d <;> induction j using fin3_cases_1d
  · refine hcos.congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change -(kmode : ℂ) * (Real.sin (kmode * t) : ℂ) =
      0 * _ + -(Complex.I * (kmode : ℂ)) * -(Complex.I * (Real.sin (kmode * t) : ℂ)) + 0 * _
    calc -(kmode : ℂ) * (Real.sin (kmode * t) : ℂ)
        = (Complex.I ^ 2) * (kmode : ℂ) * (Real.sin (kmode * t) : ℂ) := by
          rw [Complex.I_sq]; ring
      _ = 0 * _ + -(Complex.I * (kmode : ℂ)) * -(Complex.I * (Real.sin (kmode * t) : ℂ)) +
            0 * _ := by ring
  · convert hsin.const_mul (-Complex.I) using 1
    · funext s
      change -(Complex.I * (Real.sin (kmode * s) : ℂ)) = -Complex.I * (Real.sin (kmode * s) : ℂ)
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      change 0 * _ + -(Complex.I * (kmode : ℂ)) * (Real.cos (kmode * t) : ℂ) + 0 * _ =
        -Complex.I * ((kmode : ℂ) * (Real.cos (kmode * t) : ℂ))
      ring
  · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℂ) = 0 * (0 : ℂ) + -(Complex.I * (kmode : ℂ)) * 0 + 0 * 1
    ring
  · convert hsin.const_mul (-Complex.I) using 1
    · funext s
      change -(Complex.I * (Real.sin (kmode * s) : ℂ)) = -Complex.I * (Real.sin (kmode * s) : ℂ)
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      change -(Complex.I * (kmode : ℂ)) * (Real.cos (kmode * t) : ℂ) + 0 * _ + 0 * _ =
        -Complex.I * ((kmode : ℂ) * (Real.cos (kmode * t) : ℂ))
      ring
  · refine hcos.congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change -(kmode : ℂ) * (Real.sin (kmode * t) : ℂ) =
      -(Complex.I * (kmode : ℂ)) * -(Complex.I * (Real.sin (kmode * t) : ℂ)) + 0 * _ + 0 * _
    calc -(kmode : ℂ) * (Real.sin (kmode * t) : ℂ)
        = (Complex.I ^ 2) * (kmode : ℂ) * (Real.sin (kmode * t) : ℂ) := by
          rw [Complex.I_sq]; ring
      _ = -(Complex.I * (kmode : ℂ)) * -(Complex.I * (Real.sin (kmode * t) : ℂ)) +
            0 * _ + 0 * _ := by ring
  · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℂ) = -(Complex.I * (kmode : ℂ)) * 0 + 0 * 0 + 0 * 1
    ring
  · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℂ) = 0 * _ + 0 * _ + 0 * 0
    ring
  · refine (hasDerivAt_const t (0 : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℂ) = 0 * _ + 0 * _ + 0 * 0
    ring
  · refine (hasDerivAt_const t (1 : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change (0 : ℂ) = 0 * 0 + 0 * 0 + 0 * 1
    ring

/-- Exact matrix ODE derivative $\frac{d}{dt} \mathrm{fourierMaxwell1DExp}(k, t)
= \mathrm{fourierMaxwell1DMatrix}(k) \cdot \mathrm{fourierMaxwell1DExp}(k, t)$. -/
theorem hasDerivAt_fourierMaxwell1DExp (kmode t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourierMaxwell1DExp kmode s)
      (fourierMaxwell1DMatrix kmode * fourierMaxwell1DExp kmode t) t :=
  hasDerivAt_matrix_of_entries (E := fun s ↦ fourierMaxwell1DExp kmode s)
    (E' := fun s ↦ fourierMaxwell1DMatrix kmode * fourierMaxwell1DExp kmode s) t
    (hasDerivAt_fourierMaxwell1DExp_entry kmode t)

/-- Exact $3 \times 3$ homogeneous 1D Fourier Maxwell exponential:
$\exp(\Delta t\, M_1(k)) = \mathrm{fourierMaxwell1DExp}(k, \Delta t)$ for all
$k, \Delta t \in \mathbb{R}$. -/
theorem exp_fourierMaxwell1DMatrix (kmode dt : ℝ) :
    NormedSpace.exp (dt • fourierMaxwell1DMatrix kmode) = fourierMaxwell1DExp kmode dt :=
  (eq_exp_smul_of_hasDerivAt (fourierMaxwell1DMatrix kmode) (fourierMaxwell1DExp kmode)
    (fourierMaxwell1DExp_zero kmode) (hasDerivAt_fourierMaxwell1DExp kmode) dt).symm

/-! ### 3. Coupling Coefficients `α`, `β` and Appendix D Proposition (L2519–2563) -/

/-- Coupling coefficient $\alpha_{j_1}(\Delta t)$ for the magnetic-field row ${}_e\mathcal{B}_k$
(L2548, L2738):
$\alpha(k, v_1, \Delta t) = -\frac{e^{-i k \Delta t}}{2(1 - v_1)}
  - \frac{e^{i k \Delta t}}{2(1 + v_1)} + \frac{e^{-i k \Delta t v_1}}{1 - v_1^2}$. -/
def fourierAlpha (kmode v1val dt : ℝ) : ℂ :=
  -(Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ)))) / (2 * (1 - (v1val : ℂ))) -
    Complex.exp (Complex.I * (kmode : ℂ) * (dt : ℂ)) / (2 * (1 + (v1val : ℂ))) +
    Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ) * (v1val : ℂ))) / (1 - (v1val : ℂ) ^ 2)

/-- Coupling coefficient $\beta_{j_1}(\Delta t)$ for the transverse electric-field row
${}_e\mathcal{E}_{2,k}$ (L2549, L2737):
$\beta(k, v_1, \Delta t) = -\frac{e^{-i k \Delta t}}{2(1 - v_1)}
  + \frac{e^{i k \Delta t}}{2(1 + v_1)} + \frac{v_1 e^{-i k \Delta t v_1}}{1 - v_1^2}$. -/
def fourierBeta (kmode v1val dt : ℝ) : ℂ :=
  -(Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ)))) / (2 * (1 - (v1val : ℂ))) +
    Complex.exp (Complex.I * (kmode : ℂ) * (dt : ℂ)) / (2 * (1 + (v1val : ℂ))) +
    (v1val : ℂ) * Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ) * (v1val : ℂ))) /
      (1 - (v1val : ℂ) ^ 2)

private lemma one_sub_coe_ne_zero {v : ℝ} (h1 : v ≠ 1) : (1 : ℂ) - (v : ℂ) ≠ 0 := by
  intro h
  apply h1
  have h' : (v : ℂ) = 1 := (sub_eq_zero.mp h).symm
  exact_mod_cast h'

private lemma one_add_coe_ne_zero {v : ℝ} (hm1 : v ≠ -1) : (1 : ℂ) + (v : ℂ) ≠ 0 := by
  intro h
  apply hm1
  have h' : (v : ℂ) = -1 := by linear_combination h
  exact_mod_cast h'

private lemma one_sub_sq_coe_ne_zero {v : ℝ} (h1 : v ≠ 1) (hm1 : v ≠ -1) :
    (1 : ℂ) - (v : ℂ) ^ 2 ≠ 0 := by
  have hfac : (1 : ℂ) - (v : ℂ) ^ 2 = (1 - (v : ℂ)) * (1 + (v : ℂ)) := by ring
  rw [hfac]
  exact mul_ne_zero (one_sub_coe_ne_zero h1) (one_add_coe_ne_zero hm1)

/-- Initial value $\alpha(k, v_1, 0) = 0$ for $v_1 \ne \pm 1$. -/
theorem fourierAlpha_zero {kmode v1val : ℝ} (h1 : v1val ≠ 1) (hm1 : v1val ≠ -1) :
    fourierAlpha kmode v1val 0 = 0 := by
  have hsub := one_sub_coe_ne_zero h1
  have hadd := one_add_coe_ne_zero hm1
  have hsq := one_sub_sq_coe_ne_zero h1 hm1
  simp only [fourierAlpha, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero]
  field_simp [hsub, hadd, hsq]
  ring

/-- Initial value $\beta(k, v_1, 0) = 0$ for $v_1 \ne \pm 1$. -/
theorem fourierBeta_zero {kmode v1val : ℝ} (h1 : v1val ≠ 1) (hm1 : v1val ≠ -1) :
    fourierBeta kmode v1val 0 = 0 := by
  have hsub := one_sub_coe_ne_zero h1
  have hadd := one_add_coe_ne_zero hm1
  have hsq := one_sub_sq_coe_ne_zero h1 hm1
  simp only [fourierBeta, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one]
  field_simp [hsub, hadd, hsq]
  ring

/-- Exact ODE derivative of `fourierAlpha`:
$\frac{d}{dt}\alpha(k, v_1, t) = -i k\, \beta(k, v_1, t)$ for $v_1 \ne \pm 1$. -/
theorem hasDerivAt_fourierAlpha {kmode v1val : ℝ} (h1 : v1val ≠ 1) (hm1 : v1val ≠ -1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourierAlpha kmode v1val s)
      (-(Complex.I * (kmode : ℂ)) * fourierBeta kmode v1val t) t := by
  have hsub := one_sub_coe_ne_zero h1
  have hadd := one_add_coe_ne_zero hm1
  have hsq := one_sub_sq_coe_ne_zero h1 hm1
  have he1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (kmode : ℂ) * (s : ℂ))))
      (-(Complex.I * (kmode : ℂ)) * Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ)))) t := by
    have h := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ))) t
    convert h using 1
    · funext s; congr 1; ring
    · congr 2; ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (kmode : ℂ) * (s : ℂ)))
      (Complex.I * (kmode : ℂ) * Complex.exp (Complex.I * (kmode : ℂ) * (t : ℂ))) t :=
    hasDerivAt_cexp_const_mul_1d (Complex.I * (kmode : ℂ)) t
  have he3 : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-(Complex.I * (kmode : ℂ) * (s : ℂ) * (v1val : ℂ))))
      (-(Complex.I * (kmode : ℂ) * (v1val : ℂ)) *
        Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1val : ℂ)))) t := by
    have h := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ) * (v1val : ℂ))) t
    convert h using 1
    · funext s; congr 1; ring
    · congr 2; ring
  have hd := (((he1.neg.div_const (2 * (1 - (v1val : ℂ)))).sub
    (he2.div_const (2 * (1 + (v1val : ℂ))))).add
    (he3.div_const (1 - (v1val : ℂ) ^ 2)))
  refine hd.congr_deriv ?_
  simp only [fourierBeta]
  field_simp [hsub, hadd, hsq]
  ring

/-- Exact ODE derivative of `fourierBeta`:
$\frac{d}{dt}\beta(k, v_1, t) = -i k\, \alpha(k, v_1, t) + i k\, e^{-i k t v_1}$
for $v_1 \ne \pm 1$. -/
theorem hasDerivAt_fourierBeta {kmode v1val : ℝ} (h1 : v1val ≠ 1) (hm1 : v1val ≠ -1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourierBeta kmode v1val s)
      (-(Complex.I * (kmode : ℂ)) * fourierAlpha kmode v1val t +
        Complex.I * (kmode : ℂ) *
          Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1val : ℂ)))) t := by
  have hsub := one_sub_coe_ne_zero h1
  have hadd := one_add_coe_ne_zero hm1
  have hsq := one_sub_sq_coe_ne_zero h1 hm1
  have he1 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (kmode : ℂ) * (s : ℂ))))
      (-(Complex.I * (kmode : ℂ)) * Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ)))) t := by
    have h := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ))) t
    convert h using 1
    · funext s; congr 1; ring
    · congr 2; ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (kmode : ℂ) * (s : ℂ)))
      (Complex.I * (kmode : ℂ) * Complex.exp (Complex.I * (kmode : ℂ) * (t : ℂ))) t :=
    hasDerivAt_cexp_const_mul_1d (Complex.I * (kmode : ℂ)) t
  have he3 : HasDerivAt
      (fun s : ℝ ↦ Complex.exp (-(Complex.I * (kmode : ℂ) * (s : ℂ) * (v1val : ℂ))))
      (-(Complex.I * (kmode : ℂ) * (v1val : ℂ)) *
        Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1val : ℂ)))) t := by
    have h := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ) * (v1val : ℂ))) t
    convert h using 1
    · funext s; congr 1; ring
    · congr 2; ring
  have hd := (((he1.neg.div_const (2 * (1 - (v1val : ℂ)))).add
    (he2.div_const (2 * (1 + (v1val : ℂ))))).add
    ((he3.const_mul (v1val : ℂ)).div_const (1 - (v1val : ℂ) ^ 2)))
  refine hd.congr_deriv ?_
  simp only [fourierAlpha]
  field_simp [hsub, hadd, hsq]
  ring

/-- Explicit closed-form matrix exponential $\exp(\Delta t\, L)$ for the 1dx-2dv Fourier
Vlasov–Maxwell system (Appendix D Proposition, L2524–2550, with the repaired $\Delta t$ factor
in ${}_e\mathcal{E}_{1,k} = \frac{i\Delta v_1 \Delta v_2}{k}(1 - e^{-i k \Delta t v_{1, j_1}})$
matching proof L2623). -/
def fourier1D2VExpMatrix {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) :
    Matrix (Fourier1D2VIdx Nv1 Nv2) (Fourier1D2VIdx Nv1 Nv2) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (j2, j1), Sum.inl (j2', j1') =>
        if j2 = j2' ∧ j1 = j1' then
          Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ) * (v1 j1 : ℂ)))
        else 0
    | Sum.inr i, Sum.inl (j2, j1) =>
        match i.1 with
        | 0 =>
            (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2 : ℂ) *
              fourierAlpha kmode (v1 j1) dt
        | 1 =>
            (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2 : ℂ) *
              fourierBeta kmode (v1 j1) dt
        | _ =>
            (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) *
              (1 - Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ) * (v1 j1 : ℂ))))
    | Sum.inr i, Sum.inr j => fourierMaxwell1DExp kmode dt i j
    | Sum.inl _, Sum.inr _ => 0

/-- `(E_1, f_{j_2, j_1})` entry of `fourier1D2VExpMatrix`: the repaired ${}_e\mathcal{E}_{1,k}$
block $\frac{i\Delta v_1 \Delta v_2}{k}(1 - e^{-i k \Delta t v_{1, j_1}})$. -/
@[simp]
lemma fourier1D2VExpMatrix_inr2_inl {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) (j2 : Fin Nv2) (j1 : Fin Nv1) :
    fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 dt (Sum.inr 2) (Sum.inl (j2, j1)) =
      (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) *
        (1 - Complex.exp (-(Complex.I * (kmode : ℂ) * (dt : ℂ) * (v1 j1 : ℂ)))) := by
  rfl

/-- Initial value `fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 0 = 1` whenever
$v_{1, j_1} \ne \pm 1$ for all $j_1$. -/
theorem fourier1D2VExpMatrix_zero {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (hv1 : ∀ j1 : Fin Nv1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1) :
    fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 0 = 1 := by
  ext r c
  rcases r with ⟨j2, j1⟩ | i <;> rcases c with ⟨j2', j1'⟩ | j
  · by_cases h : j2 = j2' ∧ j1 = j1'
    · rcases h with ⟨rfl, rfl⟩
      simp [fourier1D2VExpMatrix]
    · have hne : (Sum.inl (j2, j1) : Fourier1D2VIdx Nv1 Nv2) ≠ Sum.inl (j2', j1') := by
        intro heq
        apply h
        have hp := Sum.inl.inj heq
        exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      simp [fourier1D2VExpMatrix, h, hne]
  · simp [fourier1D2VExpMatrix]
  · induction i using fin3_cases_1d
    · change (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
          fourierAlpha kmode (v1 j1') 0 = 0
      rw [fourierAlpha_zero (hv1 j1').1 (hv1 j1').2, mul_zero]
    · change (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
          fourierBeta kmode (v1 j1') 0 = 0
      rw [fourierBeta_zero (hv1 j1').1 (hv1 j1').2, mul_zero]
    · change (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) *
          (1 - Complex.exp (-(Complex.I * (kmode : ℂ) * ((0 : ℝ) : ℂ) * (v1 j1' : ℂ)))) = 0
      simp
  · have hmax := congr_fun (congr_fun (fourierMaxwell1DExp_zero kmode) i) j
    by_cases hij : i = j
    · subst hij
      simpa [fourier1D2VExpMatrix] using hmax
    · have hne : (Sum.inr i : Fourier1D2VIdx Nv1 Nv2) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
      simpa [fourier1D2VExpMatrix, hij, hne] using hmax

/-- Exact matrix ODE derivative of `fourier1D2VExpMatrix`:
$\frac{d}{dt} E(t) = L E(t)$ whenever $k \ne 0$ and $v_{1, j_1} \ne \pm 1$. -/
theorem hasDerivAt_fourier1D2VExpMatrix {Nv1 Nv2 : ℕ} {kmode : ℝ} (hk : kmode ≠ 0)
    (dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (hv1 : ∀ j1 : Fin Nv1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 s)
      (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
        fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) t := by
  have hkC : (kmode : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  apply hasDerivAt_matrix_of_entries (E := fun s ↦ fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 s)
    (E' := fun s ↦ fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
      fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 s)
  intro r c
  rcases r with ⟨j2, j1⟩ | i <;> rcases c with ⟨j2', j1'⟩ | j
  · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
        fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inl (j2, j1)) (Sum.inl (j2', j1')) =
        if j2 = j2' ∧ j1 = j1' then
          -(Complex.I * (kmode : ℂ) * (v1 j1 : ℂ)) *
            Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1 : ℂ)))
        else 0 := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        fourier1D2VLinearMatrix, fourier1D2VExpMatrix, Matrix.of_apply, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j2]
      · rw [Finset.sum_eq_single j1]
        · simp
        · intro a _ ha; simp [Ne.symm ha]
        · simp
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [Ne.symm hb]
      · simp
    rw [hmul]
    by_cases h : j2 = j2' ∧ j1 = j1'
    · rcases h with ⟨rfl, rfl⟩
      simp only [fourier1D2VExpMatrix, Matrix.of_apply, and_self, ↓reduceIte]
      have hd := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ) * (v1 j1 : ℂ))) t
      convert hd using 1
      · funext s; congr 1; ring
      · congr 2; ring
    · simp only [fourier1D2VExpMatrix, Matrix.of_apply, h, ↓reduceIte]
      exact hasDerivAt_const t (0 : ℂ)
  · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
        fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inl (j2, j1)) (Sum.inr j) = 0 := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, fourier1D2VLinearMatrix, fourier1D2VExpMatrix]
    rw [hmul]
    simpa [fourier1D2VExpMatrix] using hasDerivAt_const t (0 : ℂ)
  · induction i using fin3_cases_1d
    · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
          fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inr 0) (Sum.inl (j2', j1')) =
          -(Complex.I * (kmode : ℂ)) *
            ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
              fourierBeta kmode (v1 j1') t) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_three]
        have hL0 : ∑ x : Fin Nv2 × Fin Nv1,
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 0) (Sum.inl x) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inl x) (Sum.inl (j2', j1')) = 0 := by
          refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
          change (0 : ℂ) * _ = 0
          exact zero_mul _
        rw [hL0, zero_add]
        change (0 : ℂ) * _ + -(Complex.I * (kmode : ℂ)) *
            ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
              fourierBeta kmode (v1 j1') t) + (0 : ℂ) * _ = _
        ring
      rw [hmul]
      have hd := (hasDerivAt_fourierAlpha (kmode := kmode) (hv1 j1').1 (hv1 j1').2 t).const_mul
        ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ))
      refine hd.congr_deriv ?_
      ring
    · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
          fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inr 1) (Sum.inl (j2', j1')) =
          -((dv1 * dv2 * v2 j2' : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ))) +
          -(Complex.I * (kmode : ℂ)) *
            ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
              fourierAlpha kmode (v1 j1') t) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_three]
        have hsum : ∑ x : Fin Nv2, ∑ y : Fin Nv1,
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 1) (Sum.inl (x, y)) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inl (x, y)) (Sum.inl (j2', j1')) =
            -((dv1 * dv2 * v2 j2' : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ))) := by
          rw [Finset.sum_eq_single j2']
          · rw [Finset.sum_eq_single j1']
            · change -((dv1 * dv2 * v2 j2' : ℝ) : ℂ) *
                (if j2' = j2' ∧ j1' = j1' then
                  Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ)))
                else 0) = _
              simp
            · intro a _ ha
              change -((dv1 * dv2 * v2 j2' : ℝ) : ℂ) *
                (if j2' = j2' ∧ a = j1' then _ else 0) = 0
              simp [ha]
            · simp
          · intro b _ hb
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            change -((dv1 * dv2 * v2 b : ℝ) : ℂ) * (if b = j2' ∧ a = j1' then _ else 0) = 0
            simp [hb]
          · simp
        rw [hsum]
        congr 1
        change -(Complex.I * (kmode : ℂ)) *
            ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ) *
              fourierAlpha kmode (v1 j1') t) + (0 : ℂ) * _ + (0 : ℂ) * _ = _
        ring
      rw [hmul]
      have hd := (hasDerivAt_fourierBeta (kmode := kmode) (hv1 j1').1 (hv1 j1').2 t).const_mul
        ((Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ)) * (v2 j2' : ℂ))
      refine hd.congr_deriv ?_
      push_cast
      field_simp [hkC]
      rw [Complex.I_sq]
      ring
    · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
          fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inr 2) (Sum.inl (j2', j1')) =
          -((dv1 * dv2 * v1 j1' : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ))) := by
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_three]
        have hsum : ∑ x : Fin Nv2, ∑ y : Fin Nv1,
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inl (x, y)) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inl (x, y)) (Sum.inl (j2', j1')) =
            -((dv1 * dv2 * v1 j1' : ℝ) : ℂ) *
              Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ))) := by
          rw [Finset.sum_eq_single j2']
          · rw [Finset.sum_eq_single j1']
            · change -((dv1 * dv2 * v1 j1' : ℝ) : ℂ) *
                (if j2' = j2' ∧ j1' = j1' then
                  Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ)))
                else 0) = _
              simp
            · intro a _ ha
              change -((dv1 * dv2 * v1 a : ℝ) : ℂ) *
                (if j2' = j2' ∧ a = j1' then _ else 0) = 0
              simp [ha]
            · simp
          · intro b _ hb
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            change -((dv1 * dv2 * v1 a : ℝ) : ℂ) * (if b = j2' ∧ a = j1' then _ else 0) = 0
            simp [hb]
          · simp
        rw [hsum]
        have htail :
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 0) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inr 0) (Sum.inl (j2', j1')) +
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 1) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inr 1) (Sum.inl (j2', j1')) +
            fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 2) *
              fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t (Sum.inr 2) (Sum.inl (j2', j1')) = 0 := by
          change (0 : ℂ) * _ + (0 : ℂ) * _ + (0 : ℂ) * _ = 0
          ring
        rw [htail, add_zero]
      rw [hmul]
      have he : HasDerivAt
          (fun s : ℝ ↦ Complex.exp (-(Complex.I * (kmode : ℂ) * (s : ℂ) * (v1 j1' : ℂ))))
          (-(Complex.I * (kmode : ℂ) * (v1 j1' : ℂ)) *
            Complex.exp (-(Complex.I * (kmode : ℂ) * (t : ℂ) * (v1 j1' : ℂ)))) t := by
        have h := hasDerivAt_cexp_const_mul_1d (-(Complex.I * (kmode : ℂ) * (v1 j1' : ℂ))) t
        convert h using 1
        · funext s; congr 1; ring
        · congr 2; ring
      have hd := (he.const_sub (1 : ℂ)).const_mul
        (Complex.I * ((dv1 * dv2 : ℝ) : ℂ) / (kmode : ℂ))
      refine hd.congr_deriv ?_
      push_cast
      field_simp [hkC]
      rw [Complex.I_sq]
      ring
  · have hmul : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *
        fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 t) (Sum.inr i) (Sum.inr j) =
        (fourierMaxwell1DMatrix kmode * fourierMaxwell1DExp kmode t) i j := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, fourier1D2VLinearMatrix,
        fourier1D2VExpMatrix, Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
    rw [hmul]
    exact hasDerivAt_fourierMaxwell1DExp_entry kmode t i j

/-- **Appendix D Proposition** (L2519–2563, with the repaired $\Delta t$ factor in
${}_e\mathcal{E}_{1,k}$ matching proof L2623): for every nonzero wave number $k \ne 0$, every
velocity grid with $v_{1, j_1} \ne \pm 1$, and every $\Delta t \in \mathbb{R}$,
$\exp(\Delta t\, L)
  = \mathrm{fourier1D2VExpMatrix}(k, \Delta v_1, \Delta v_2, v_1, v_2, \Delta t)$. -/
theorem appendixD_exp_fourier1D2V {Nv1 Nv2 : ℕ} {kmode : ℝ} (hk : kmode ≠ 0)
    (dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (hv1 : ∀ j1 : Fin Nv1, v1 j1 ≠ 1 ∧ v1 j1 ≠ -1) (dt : ℝ) :
    NormedSpace.exp (dt • fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) =
      fourier1D2VExpMatrix kmode dv1 dv2 v1 v2 dt :=
  (eq_exp_smul_of_hasDerivAt (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2)
    (fourier1D2VExpMatrix kmode dv1 dv2 v1 v2)
    (fourier1D2VExpMatrix_zero kmode dv1 dv2 v1 v2 hv1)
    (hasDerivAt_fourier1D2VExpMatrix hk dv1 dv2 v1 v2 hv1) dt).symm

/-! ### 4. Discrete Poisson Preservation for 1dx-2dv Fourier Lawson–RK Schemes -/

/-- Discrete 1dx-2dv Fourier Poisson residual functional (L2456):
$\Phi(U) = i k \hat{E}_{1,k} - \Delta v_1 \Delta v_2 \sum_{j_2, j_1} \hat{f}_{k, j_1, j_2}$. -/
def fourier1D2VPoissonResidual (Nv1 Nv2 : ℕ) (kmode dv1 dv2 : ℝ) :
    (Fourier1D2VIdx Nv1 Nv2 → ℂ) →ₗ[ℂ] ℂ where
  toFun U :=
    Complex.I * (kmode : ℂ) * U (Sum.inr 2) -
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1))
  map_add' U V := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c U := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Evaluation of `fourier1D2VPoissonResidual`. -/
@[simp]
lemma fourier1D2VPoissonResidual_apply (Nv1 Nv2 : ℕ) (kmode dv1 dv2 : ℝ)
    (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) :
    fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2 U =
      Complex.I * (kmode : ℂ) * U (Sum.inr 2) -
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1)) := by
  rfl

/-- Characterization of vanishing 1dx-2dv Fourier Poisson residual. -/
lemma fourier1D2VPoissonResidual_eq_zero_iff (Nv1 Nv2 : ℕ) (kmode dv1 dv2 : ℝ)
    (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) :
    fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2 U = 0 ↔
      Complex.I * (kmode : ℂ) * U (Sum.inr 2) =
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1)) :=
  sub_eq_zero

/-- The 1dx-2dv Fourier linear matrix $L$ annihilates `fourier1D2VPoissonResidual`:
$\Phi(L U) = 0$ for every state $U$. -/
theorem fourier1D2VPoissonResidual_linear_eq_zero {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) :
    fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2
      (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *ᵥ U) = 0 := by
  have hinr2 : (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *ᵥ U) (Sum.inr 2) =
      -((dv1 * dv2 : ℝ) : ℂ) *
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1)) := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_three]
    have hR : ∑ x : Fin Nv2, ∑ y : Fin Nv1,
        fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inl (x, y)) *
          U (Sum.inl (x, y)) =
        -((dv1 * dv2 : ℝ) : ℂ) *
          ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1)) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ ?_
      change -((dv1 * dv2 * v1 j1 : ℝ) : ℂ) * U (Sum.inl (j2, j1)) = _
      push_cast
      ring
    have hM : fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 0) * U (Sum.inr 0) +
        fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 1) * U (Sum.inr 1) +
        fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 2) * U (Sum.inr 2) =
        0 := by
      change (0 : ℂ) * U (Sum.inr 0) + (0 : ℂ) * U (Sum.inr 1) + (0 : ℂ) * U (Sum.inr 2) = 0
      ring
    rw [hR, hM, add_zero]
  have hinl : ∀ (j2 : Fin Nv2) (j1 : Fin Nv1),
      (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2 *ᵥ U) (Sum.inl (j2, j1)) =
        -(Complex.I * (kmode : ℂ) * (v1 j1 : ℂ)) * U (Sum.inl (j2, j1)) := by
    intro j2 j1
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      fourier1D2VLinearMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single j2]
    · rw [Finset.sum_eq_single j1]
      · simp
      · intro i1 _ hi1; simp [Ne.symm hi1]
      · simp
    · intro i2 _ hi2
      refine Finset.sum_eq_zero fun i1 _ ↦ ?_
      simp [Ne.symm hi2]
    · simp
  rw [fourier1D2VPoissonResidual_apply, hinr2]
  simp_rw [hinl]
  have hsum : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      -(Complex.I * (kmode : ℂ) * (v1 j1 : ℂ)) * U (Sum.inl (j2, j1)) =
      -(Complex.I * (kmode : ℂ)) *
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Invariance of `fourier1D2VPoissonResidual` under $\exp(\Delta t\, L)$. -/
theorem fourier1D2VPoissonResidual_exp_eq {Nv1 Nv2 : ℕ} (kmode dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) :
    fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2
      (NormedSpace.exp (dt • fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) *ᵥ U) =
      fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2 U :=
  linear_invariant_exp_smul (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2)
    (fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2)
    (fourier1D2VPoissonResidual_linear_eq_zero kmode dv1 dv2 v1 v2) dt U

/-- Conservative velocity-difference nonlinearity in 1dx-2dv Fourier space. -/
def fourier1D2VNonlinear {Nv1 Nv2 : ℕ}
    (F1 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) : Fourier1D2VIdx Nv1 Nv2 → ℂ
  | Sum.inl (j2, j1) =>
      -(F1 U j2 * velDiff1 (fun i1 ↦ U (Sum.inl (j2, i1))) j1 +
        F2 U j1 * velDiff2 (fun i2 ↦ U (Sum.inl (i2, j1))) j2)
  | Sum.inr _ => 0

/-- Field components of `fourier1D2VNonlinear` vanish identically. -/
lemma fourier1D2VNonlinear_inr {Nv1 Nv2 : ℕ}
    (F1 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) (i : Fin 3) :
    fourier1D2VNonlinear F1 F2 velDiff1 velDiff2 U (Sum.inr i) = 0 := by
  rfl

/-- Zero-sum conservation of `fourier1D2VNonlinear`. -/
theorem sum_fourier1D2VNonlinear_eq_zero {Nv1 Nv2 : ℕ}
    (F1 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (hcons1 : ∀ g : Fin Nv1 → ℂ, ∑ j1 : Fin Nv1, velDiff1 g j1 = 0)
    (hcons2 : ∀ g : Fin Nv2 → ℂ, ∑ j2 : Fin Nv2, velDiff2 g j2 = 0)
    (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) :
    ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      fourier1D2VNonlinear F1 F2 velDiff1 velDiff2 U (Sum.inl (j2, j1)) = 0 := by
  simp only [fourier1D2VNonlinear, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have h1 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      F1 U j2 * velDiff1 (fun i1 ↦ U (Sum.inl (j2, i1))) j1 = 0 := by
    refine Finset.sum_eq_zero fun j2 _ ↦ ?_
    rw [← Finset.mul_sum, hcons1, mul_zero]
  have h2 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      F2 U j1 * velDiff2 (fun i2 ↦ U (Sum.inl (i2, j1))) j2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j1 _ ↦ ?_
    rw [← Finset.mul_sum, hcons2, mul_zero]
  rw [h1, h2, add_zero, neg_zero]

/-- Discrete Poisson preservation for the 1dx-2dv Fourier Lawson Euler scheme: for any
conservative nonlinearity $N$,
$i k \hat{E}_{1,k}^n = \Delta v_1 \Delta v_2 \sum_{j_2, j_1} \hat{f}_{k, j_1, j_2}^n$
for all $n \in \mathbb{N}$ whenever it holds at $n = 0$. -/
theorem fourier1D2V_lawsonEuler_poisson {Nv1 Nv2 : ℕ}
    (kmode dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → (Fourier1D2VIdx Nv1 Nv2 → ℂ))
    (hN_field : ∀ (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) (i : Fin 3), N U (Sum.inr i) = 0)
    (hN_sum : ∀ U : Fourier1D2VIdx Nv1 Nv2 → ℂ,
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, N U (Sum.inl (j2, j1)) = 0)
    (dt : ℝ) (U₀ : Fourier1D2VIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kmode : ℂ) * U₀ (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let Un := lawsonEulerIter (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) N dt U₀ n
    Complex.I * (kmode : ℂ) * Un (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro Un
  rw [← fourier1D2VPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2 (N V) = 0 := fun V ↦ by
    simp [fourier1D2VPoissonResidual_apply, hN_field V 2, hN_sum V]
  rw [lawsonEulerIter_preserves_invariant (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) N
    (fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2)
    (fourier1D2VPoissonResidual_linear_eq_zero kmode dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (fourier1D2VPoissonResidual_eq_zero_iff Nv1 Nv2 kmode dv1 dv2 U₀).mpr hinit

/-- Discrete Poisson preservation for every explicit $s$-stage Lawson Runge–Kutta scheme
applied to the 1dx-2dv Fourier Vlasov–Maxwell system. -/
theorem fourier1D2V_lawsonRK_poisson {s Nv1 Nv2 : ℕ} (T : ButcherTableau s)
    (kmode dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → (Fourier1D2VIdx Nv1 Nv2 → ℂ))
    (hN_field : ∀ (U : Fourier1D2VIdx Nv1 Nv2 → ℂ) (i : Fin 3), N U (Sum.inr i) = 0)
    (hN_sum : ∀ U : Fourier1D2VIdx Nv1 Nv2 → ℂ,
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, N U (Sum.inl (j2, j1)) = 0)
    (dt : ℝ) (U₀ : Fourier1D2VIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kmode : ℂ) * U₀ (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let Un := lawsonRKIter T (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) N dt U₀ n
    Complex.I * (kmode : ℂ) * Un (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro Un
  rw [← fourier1D2VPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2 (N V) = 0 := fun V ↦ by
    simp [fourier1D2VPoissonResidual_apply, hN_field V 2, hN_sum V]
  rw [lawsonRKIter_preserves_invariant T (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2) N
    (fourier1D2VPoissonResidual Nv1 Nv2 kmode dv1 dv2)
    (fourier1D2VPoissonResidual_linear_eq_zero kmode dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (fourier1D2VPoissonResidual_eq_zero_iff Nv1 Nv2 kmode dv1 dv2 U₀).mpr hinit

/-- Discrete Poisson preservation for 1dx-2dv Fourier Lawson–RK concretely instantiated with
fourth-order centered finite differences `centralDiff4` (CD4) in both $v_1$ and $v_2$. -/
theorem fourier1D2V_lawsonRK_CD4_poisson {s Nv1 Nv2 : ℕ} [NeZero Nv1] [NeZero Nv2]
    (T : ButcherTableau s) (kmode dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (dt : ℝ) (U₀ : Fourier1D2VIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kmode : ℂ) * U₀ (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let F1 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ :=
      fun U j2 ↦ U (Sum.inr 2) + (v2 j2 : ℂ) * U (Sum.inr 0)
    let F2 : (Fourier1D2VIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ :=
      fun U j1 ↦ U (Sum.inr 1) - (v1 j1 : ℂ) * U (Sum.inr 0)
    let Un := lawsonRKIter T (fourier1D2VLinearMatrix kmode dv1 dv2 v1 v2)
      (fourier1D2VNonlinear F1 F2 (centralDiff4 dv1) (centralDiff4 dv2)) dt U₀ n
    Complex.I * (kmode : ℂ) * Un (Sum.inr 2) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro F1 F2 Un
  exact fourier1D2V_lawsonRK_poisson T kmode dv1 dv2 v1 v2
    (fourier1D2VNonlinear F1 F2 (centralDiff4 dv1) (centralDiff4 dv2))
    (fourier1D2VNonlinear_inr F1 F2 (centralDiff4 dv1) (centralDiff4 dv2))
    (sum_fourier1D2VNonlinear_eq_zero F1 F2 (centralDiff4 dv1) (centralDiff4 dv2)
      (sum_centralDiff4 dv1) (sum_centralDiff4 dv2))
    dt U₀ hinit n

end

end

end Papers.arxiv_2307_15899
