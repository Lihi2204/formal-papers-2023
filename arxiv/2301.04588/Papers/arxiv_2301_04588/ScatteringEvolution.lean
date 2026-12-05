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

public import Papers.arxiv_2301_04588.LaxLemma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4: Asymptotic Jost Evolution and Continuous-Spectrum Scattering Equations

## Source correspondence
- Reference: Anvar Reyimberganov, *Integration of the nonlinear Schrödinger equation with a
  self-consistent source and nonzero boundary conditions*, `arXiv:2301.04588v1` (2023), Section 4
  (`main.tex`, lines 355–406 and 495–524).
- Asymptotic Lax time evolution (`main.tex`, lines 363–376, Eq. `\label{ZEqnNum408091}`, and
  lines 495–498, Eq. `\label{ZEqnNum355034}`):
  `zsTimeMatrixAsymp`, `entrywiseDeriv_jostModelMatrix_sub_mul`,
  `exists_const_right_mul_of_satisfiesSpectralMatAt`, `eq_mul_of_satisfiesSpectralMatAt_of_tendsto`.
- Continuous-spectrum scattering matrix evolution (`main.tex`, lines 378–405, Eqs.
  `\label{ZEqnNum911293}`–`\label{ZEqnNum724214}`, and lines 499–524, Eqs.
  `\label{ZEqnNum469933}`–`\label{ZEqnNum157313}`):
  `curlyH_eq_commutator`, `curlyH_eq_fPlus_mul_deriv_S`, `scatteringMatrix_ode_of_lax`.
- Integration of the linear complex evolution ODEs and time-invariance of discrete eigenvalues
  (`main.tex`, lines 404–405, 445–448, 522–523, 566–569):
  `solve_complex_linear_ode`, `scattering_a_const_of_deriv_zero`, `scattering_b_evolution`,
  `discrete_eigenvalue_const_of_isolated_zeros`.

## Mathematical summary
This module proves the shared asymptotic Lax evolution, continuous-spectrum transition matrix
differential equation $S_t = (i\rho^2 + 2i\xi p)[\sigma_3, S]$, and first-order complex ODE
integration lemmas used in both Section 4.1 (Condition (A), Theorem 1) and Section 4.2
(Condition (B), Theorem 2). All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2301_04588

open Complex Matrix MeasureTheory Filter Topology

public section
noncomputable section

/-! ### Asymptotic Lax matrix $A_\pm(\xi, t)$ and evolution of $E^\pm(x, \xi, t)$ -/

/-- Asymptotic limit of the Lax time-evolution matrix $A(x, \xi, t)$ as $x \to \pm\infty$, where
$u(x, t) \to \rho e^{i\alpha - 2i\rho^2 t}$ and $u_x(x, t) \to 0$
(Section 4.1, lines 367–370). -/
def zsTimeMatrixAsymp (ρ α : ℝ) (ξ : ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let uInf : ℂ := (ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))
  matrixTwo (I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2) (-2 * ξ * star uInf) (-2 * ξ * uInf)
    (-I * (ρ : ℂ) ^ 2 - 2 * I * ξ ^ 2)

theorem zsTimeMatrixAsymp_def (ρ α : ℝ) (ξ : ℂ) (t : ℝ) :
    zsTimeMatrixAsymp ρ α ξ t =
      matrixTwo (I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2)
        (-2 * ξ * star ((ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))))
        (-2 * ξ * ((ρ : ℂ) * Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))))
        (-I * (ρ : ℂ) ^ 2 - 2 * I * ξ ^ 2) := by rfl

private theorem star_exp_phase (ρ α t : ℝ) :
    star (Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))) =
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_sub, map_mul, map_pow, conj_I, conj_ofReal, map_ofNat]
  ring

private theorem exp_phase_mul_inv (ρ α t : ℝ) :
    Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h0 :
      (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) +
        (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ)) = 0 := by ring
  rw [h0, Complex.exp_zero]

/-- Exact time-evolution identity for the asymptotic Jost model matrix $E^\pm(x, \xi, t)$
(Section 4.1, lines 368–370): whenever $\rho \ne 0$ and $p^2 = \xi^2 - \rho^2$,
$\partial_t E^\pm(x, \xi, t) - A_\pm(\xi, t) E^\pm(x, \xi, t) =
  -(i\rho^2 + 2i\xi p) E^\pm(x, \xi, t) \sigma_3$. -/
theorem entrywiseDeriv_jostModelMatrix_sub_mul {ρ α : ℝ} {ξ p : ℂ} (hρ : ρ ≠ 0)
    (hp : p ^ 2 = ξ ^ 2 - (ρ : ℂ) ^ 2) (x t : ℝ) :
    entrywiseDeriv (fun s ↦ jostModelMatrix ρ α ξ p x s) t -
      zsTimeMatrixAsymp ρ α ξ t * jostModelMatrix ρ α ξ p x t =
      -(I * (ρ : ℂ) ^ 2 + 2 * I * ξ * p) • (jostModelMatrix ρ α ξ p x t * pauli3) := by
  set eP : ℂ := Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))
  set eM : ℂ := Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))
  set exM : ℂ := Complex.exp (-I * p * (x : ℂ))
  set exP : ℂ := Complex.exp (I * p * (x : ℂ))
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have hstar_eP : star eP = eM := star_exp_phase ρ α t
  have hePM : eP * eM = 1 := exp_phase_mul_inv ρ α t
  have hfun : (fun s : ℝ ↦ jostModelMatrix ρ α ξ p x s) = fun s : ℝ ↦
      matrixTwo exM
        (-I * (ξ - p) / (ρ : ℂ) *
          Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)) * exP)
        (I * (ξ - p) / (ρ : ℂ) *
          Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)) * exM)
        exP := by
    funext s
    rw [jostModelMatrix_def, matrixTwo_mul]
    simp only [mul_zero, add_zero, zero_add, one_mul, exM, exP]
  have hd_eM :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)))
        (eM * (2 * I * (ρ : ℂ) ^ 2)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ))
        (2 * I * (ρ : ℂ) ^ 2) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * I * (ρ : ℂ) ^ 2)
      simpa using h1.const_add (-I * (α : ℂ))
    simpa [eM] using hlin.cexp
  have hd_eP :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)))
        (eP * (-(2 * I * (ρ : ℂ) ^ 2))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ))
        (-(2 * I * (ρ : ℂ) ^ 2)) t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * I * (ρ : ℂ) ^ 2)
      simpa using h1.const_sub (I * (α : ℂ))
    simpa [eP] using hlin.cexp
  have hd01 :
      deriv (fun s : ℝ ↦ -I * (ξ - p) / (ρ : ℂ) *
        Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)) * exP) t =
        -I * (ξ - p) / (ρ : ℂ) * (eM * (2 * I * (ρ : ℂ) ^ 2)) * exP :=
    ((hd_eM.const_mul (-I * (ξ - p) / (ρ : ℂ))).mul_const exP).deriv
  have hd10 :
      deriv (fun s : ℝ ↦ I * (ξ - p) / (ρ : ℂ) *
        Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (s : ℂ)) * exM) t =
        I * (ξ - p) / (ρ : ℂ) * (eP * (-(2 * I * (ρ : ℂ) ^ 2))) * exM :=
    ((hd_eP.const_mul (I * (ξ - p) / (ρ : ℂ))).mul_const exM).deriv
  have hE : jostModelMatrix ρ α ξ p x t =
      matrixTwo exM (-I * (ξ - p) / (ρ : ℂ) * eM * exP) (I * (ξ - p) / (ρ : ℂ) * eP * exM) exP :=
    congrFun hfun t
  have hstar_ρ : star (ρ : ℂ) = (ρ : ℂ) := by rw [Complex.star_def, conj_ofReal]
  have hA : zsTimeMatrixAsymp ρ α ξ t =
      matrixTwo (I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2) (-2 * ξ * (ρ : ℂ) * eM)
        (-2 * ξ * (ρ : ℂ) * eP) (-I * (ρ : ℂ) ^ 2 - 2 * I * ξ ^ 2) := by
    rw [zsTimeMatrixAsymp_def, star_mul, hstar_ρ, matrixTwo_inj]
    refine ⟨rfl, ?_, ?_, rfl⟩
    · change -2 * ξ * (star eP * (ρ : ℂ)) = -2 * ξ * (ρ : ℂ) * eM
      rw [hstar_eP]; ring
    · change -2 * ξ * ((ρ : ℂ) * eP) = -2 * ξ * (ρ : ℂ) * eP
      ring
  rw [hfun, entrywiseDeriv_matrixTwo, deriv_const, deriv_const, hd01, hd10, hA, hE,
    pauli3_eq_matrixTwo, matrixTwo_mul, matrixTwo_mul, matrixTwo_sub, matrixTwo_smul,
    matrixTwo_inj]
  simp only [smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep :
        0 - ((I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2) * exM +
          -2 * ξ * (ρ : ℂ) * eM * (I * (ξ - p) / (ρ : ℂ) * eP * exM)) =
        -(I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2) * exM +
          2 * I * ξ * (ξ - p) * ((ρ : ℂ) / (ρ : ℂ)) * (eP * eM) * exM := by ring
    rw [hstep, div_self hρC, hePM]
    ring
  · field_simp [hρC]
    linear_combination
      2 * ξ * eM * exP * hp + 2 * ξ * (ξ ^ 2 - p ^ 2) * eM * exP * I_mul_I
  · field_simp [hρC]
    linear_combination
      2 * ξ * eP * exM * hp + 2 * ξ * (ξ ^ 2 - p ^ 2) * eP * exM * I_mul_I
  · have hstep :
        0 - (-2 * ξ * (ρ : ℂ) * eP * (-I * (ξ - p) / (ρ : ℂ) * eM * exP) +
          (-I * (ρ : ℂ) ^ 2 - 2 * I * ξ ^ 2) * exP) =
        (I * (ρ : ℂ) ^ 2 + 2 * I * ξ ^ 2) * exP -
          2 * I * ξ * (ξ - p) * ((ρ : ℂ) / (ρ : ℂ)) * (eP * eM) * exP := by ring
    rw [hstep, div_self hρC, hePM]
    ring

/-- Uniform entrywise bound on `jostModelMatrix` for real $\xi, p \in \mathbb{R}$,
independent of $x$ and $t$. -/
theorem norm_jostModelMatrix_le_of_real (ρ α ξ p x t : ℝ) (i j : Fin 2) :
    ‖jostModelMatrix ρ α (ξ : ℂ) (p : ℂ) x t i j‖ ≤ max 1 (|ξ - p| / |ρ|) := by
  have hnorm_exM : ‖Complex.exp (-I * (p : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : -I * (p : ℂ) * (x : ℂ) = ((-p * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_exP : ‖Complex.exp (I * (p : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : I * (p : ℂ) * (x : ℂ) = ((p * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_eM : ‖Complex.exp (-I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))‖ = 1 := by
    have harg : -I * (α : ℂ) + 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ) =
        ((-α + 2 * ρ ^ 2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnorm_eP : ‖Complex.exp (I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ))‖ = 1 := by
    have harg : I * (α : ℂ) - 2 * I * (ρ : ℂ) ^ 2 * (t : ℂ) =
        ((α - 2 * ρ ^ 2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [jostModelMatrix_def, matrixTwo_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero, matrixTwo_zero_one,
      matrixTwo_one_zero, matrixTwo_one_one, mul_zero, add_zero, zero_add, one_mul,
      norm_mul, norm_div, norm_neg, Complex.norm_I, hnorm_exM, hnorm_exP, hnorm_eM, hnorm_eP,
      mul_one]
  · exact le_max_left _ _
  · have hsub : ‖(ξ : ℂ) - (p : ℂ)‖ = |ξ - p| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hρn : ‖(ρ : ℂ)‖ = |ρ| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsub, hρn]
    exact le_max_right _ _
  · have hsub : ‖(ξ : ℂ) - (p : ℂ)‖ = |ξ - p| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hρn : ‖(ρ : ℂ)‖ = |ρ| := by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsub, hρn]
    exact le_max_right _ _
  · exact le_max_left _ _

/-! ### Fundamental matrix proportionality and asymptotic identification of $H^\pm$ -/

private theorem adjugate_matrixTwo (a b c d : ℂ) :
    (matrixTwo a b c d).adjugate = matrixTwo d (-b) (-c) a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_apply, Matrix.updateRow_apply, Matrix.det_fin_two]

/-- If $f$ and $H$ both solve the first-order Zakharov–Shabat matrix ODE
$(L(t) - \xi I) g = 0$ on all of $\mathbb{R}$ and $\det f(0) \ne 0$, then there exists a
constant $2 \times 2$ matrix $C_0$ (independent of $x$) such that $H(x) = f(x) C_0$ for all
$x \in \mathbb{R}$ (Section 4.1, lines 363–366). -/
theorem exists_const_right_mul_of_satisfiesSpectralMatAt (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f H : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (hf : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ f x t)
    (hH : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ H x t)
    (hdet : (f 0).det ≠ 0) :
    ∃ C₀ : Matrix (Fin 2) (Fin 2) ℂ, ∀ x : ℝ, H x = f x * C₀ := by
  have hdet_all : ∀ x : ℝ, (f x).det = (f 0).det := fun x ↦
    det_eq_of_satisfiesSpectralMatAt u ξ f t hf x 0
  have hadj_deriv : ∀ x : ℝ,
      HasEntryDerivAt (fun y ↦ (f y).adjugate * H y) 0 x := by
    intro x
    have hf' := (satisfiesSpectralMatAt_iff_hasEntryDerivAt u ξ f x t).mp (hf x)
    have hH' := (satisfiesSpectralMatAt_iff_hasEntryDerivAt u ξ H x t).mp (hH x)
    have hf_adj :
        HasEntryDerivAt (fun y ↦ (f y).adjugate)
          (matrixTwo (entrywiseDeriv f x 1 1) (-entrywiseDeriv f x 0 1)
            (-entrywiseDeriv f x 1 0) (entrywiseDeriv f x 0 0)) x := by
      have hfun : (fun y ↦ (f y).adjugate) =
          fun y ↦ matrixTwo (f y 1 1) (-f y 0 1) (-f y 1 0) (f y 0 0) := by
        funext y
        conv_lhs => rw [← eta_matrixTwo (f y), adjugate_matrixTwo]
      rw [hfun, hasEntryDerivAt_matrixTwo_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hf'.entrywiseDeriv_eq]; exact hf'.apply 1 1
      · rw [hf'.entrywiseDeriv_eq]; exact (hf'.apply 0 1).neg
      · rw [hf'.entrywiseDeriv_eq]; exact (hf'.apply 1 0).neg
      · rw [hf'.entrywiseDeriv_eq]; exact hf'.apply 0 0
    have hprod := hf_adj.mul hH'
    convert hprod using 1
    have hfeq := hf'.entrywiseDeriv_eq
    rw [hfeq]
    set U := zsSpatialMatrix u ξ x t
    have htr : U 0 0 + U 1 1 = 0 := by
      simp [U, zsSpatialMatrix_def]
    conv_rhs =>
      rw [← eta_matrixTwo (f x), adjugate_matrixTwo, ← eta_matrixTwo U, ← eta_matrixTwo (H x),
        matrixTwo_mul, matrixTwo_mul, matrixTwo_mul, matrixTwo_mul, matrixTwo_add]
    rw [← matrixTwo_zero, matrixTwo_inj]
    simp only [matrixTwo_zero_zero, matrixTwo_zero_one, matrixTwo_one_zero, matrixTwo_one_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -(f x 1 1 * H x 0 0 - f x 0 1 * H x 1 0) * htr
    · linear_combination -(f x 1 1 * H x 0 1 - f x 0 1 * H x 1 1) * htr
    · linear_combination -(f x 0 0 * H x 1 0 - f x 1 0 * H x 0 0) * htr
    · linear_combination -(f x 0 0 * H x 1 1 - f x 1 0 * H x 0 1) * htr
  have hconst : ∀ x : ℝ, (f x).adjugate * H x = (f 0).adjugate * H 0 := by
    intro x
    ext i j
    apply is_const_of_deriv_eq_zero (f := fun y ↦ ((f y).adjugate * H y) i j)
    · intro y; exact ((hadj_deriv y).apply i j).differentiableAt
    · intro y; exact ((hadj_deriv y).apply i j).deriv
  refine ⟨((f 0).det)⁻¹ • ((f 0).adjugate * H 0), fun x ↦ ?_⟩
  have hmul : f x * ((f x).adjugate * H x) = (f x).det • H x := by
    rw [← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  rw [hconst x, hdet_all x] at hmul
  rw [Matrix.mul_smul, hmul, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- **Equations (43) / (56)** (`\label{ZEqnNum408091}`, Section 4,
lines 373–375 and 497):
If $f$ and $H$ solve Eq. (10) $(L(t) - \xi I)g = 0$ on $\mathbb{R}$, $\det f(0) \ne 0$, and along
a non-trivial filter $l$ ($x \to -\infty$ or $x \to +\infty$) we have $f(x) - E(x) \to 0$ and
$H(x) - E(x) M \to 0$ where $E(x)$ is bounded along $l$, then $H(x) = f(x) M$ for all
$x \in \mathbb{R}$. -/
theorem eq_mul_of_satisfiesSpectralMatAt_of_tendsto (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (f H E : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ)
    (l : Filter ℝ) [l.NeBot]
    (hf : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ f x t)
    (hH : ∀ x : ℝ, SatisfiesSpectralMatAt u ξ H x t)
    (hdet : (f 0).det ≠ 0)
    (hE_bdd : ∃ B : ℝ, ∀ᶠ x in l, ∀ i j : Fin 2, ‖E x i j‖ ≤ B)
    (hf_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ (f x - E x) i j) l (nhds 0))
    (hH_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ (H x - E x * M) i j) l (nhds 0)) :
    ∀ x : ℝ, H x = f x * M := by
  obtain ⟨C₀, hC₀⟩ := exists_const_right_mul_of_satisfiesSpectralMatAt u ξ f H t hf hH hdet
  have hdet_all : ∀ x : ℝ, (f x).det = (f 0).det := fun x ↦
    det_eq_of_satisfiesSpectralMatAt u ξ f t hf x 0
  have hf_bdd : ∃ B : ℝ, ∀ᶠ x in l, ∀ i j : Fin 2, ‖f x i j‖ ≤ B := by
    obtain ⟨B, hB⟩ := hE_bdd
    have h1 : ∀ i j : Fin 2, ∀ᶠ x in l, ‖(f x - E x) i j‖ < 1 := fun i j ↦ by
      simpa only [Metric.mem_ball, dist_zero_right] using
        (hf_lim i j).eventually (Metric.ball_mem_nhds 0 zero_lt_one)
    refine ⟨B + 1, ?_⟩
    have h00 := h1 0 0
    have h01 := h1 0 1
    have h10 := h1 1 0
    have h11 := h1 1 1
    filter_upwards [hB, h00, h01, h10, h11] with x hxB hx00 hx01 hx10 hx11 i j
    have hdiff : ‖f x i j - E x i j‖ ≤ 1 := by
      fin_cases i <;> fin_cases j
      · exact le_of_lt (by simpa using hx00)
      · exact le_of_lt (by simpa using hx01)
      · exact le_of_lt (by simpa using hx10)
      · exact le_of_lt (by simpa using hx11)
    calc ‖f x i j‖ = ‖E x i j + (f x i j - E x i j)‖ := by ring_nf
      _ ≤ ‖E x i j‖ + ‖f x i j - E x i j‖ := norm_add_le _ _
      _ ≤ B + 1 := add_le_add (hxB i j) hdiff
  have hdiff_lim : ∀ i j : Fin 2, Tendsto (fun x ↦ (f x * (C₀ - M)) i j) l (nhds 0) := by
    intro i j
    have heq : (fun x ↦ (f x * (C₀ - M)) i j) =
        fun x ↦ (H x - E x * M) i j - ((f x - E x) * M) i j := by
      funext x
      have hM : f x * (C₀ - M) = (H x - E x * M) - (f x - E x) * M := by
        rw [Matrix.mul_sub, ← hC₀ x, Matrix.sub_mul]
        abel
      rw [hM, Matrix.sub_apply]
    rw [heq]
    have h2 : Tendsto (fun x ↦ ((f x - E x) * M) i j) l (nhds 0) := by
      have hsum : (fun x ↦ ((f x - E x) * M) i j) =
          fun x ↦ (f x - E x) i 0 * M 0 j + (f x - E x) i 1 * M 1 j := by
        funext x
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsum]
      simpa using ((hf_lim i 0).mul_const (M 0 j)).add ((hf_lim i 1).mul_const (M 1 j))
    simpa using (hH_lim i j).sub h2
  have hCM : C₀ = M := by
    ext i j
    have hconst_lim : Tendsto (fun _ : ℝ ↦ ((f 0).det • (C₀ - M)) i j) l (nhds 0) := by
      have hfun : (fun _ : ℝ ↦ ((f 0).det • (C₀ - M)) i j) =
          fun x ↦ ((f x).adjugate * (f x * (C₀ - M))) i j := by
        funext x
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul, hdet_all x]
      rw [hfun]
      obtain ⟨B, hB⟩ := hf_bdd
      have hterm : ∀ k : Fin 2,
          Tendsto (fun x ↦ (f x).adjugate i k * (f x * (C₀ - M)) k j) l (nhds 0) := by
        intro k
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hBpos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
        have hsmall := Metric.tendsto_nhds.mp (hdiff_lim k j) (ε / max B 1) (div_pos hε hBpos)
        filter_upwards [hB, hsmall] with x hxB hxS
        have hadj_le : ‖(f x).adjugate i k‖ ≤ max B 1 := by
          have hadj : (f x).adjugate =
              matrixTwo (f x 1 1) (-f x 0 1) (-f x 1 0) (f x 0 0) := by
            conv_lhs => rw [← eta_matrixTwo (f x), adjugate_matrixTwo]
          rw [hadj]
          fin_cases i <;> fin_cases k <;>
            simp only [Fin.zero_eta, Fin.mk_one, matrixTwo_zero_zero, matrixTwo_zero_one,
              matrixTwo_one_zero, matrixTwo_one_one, norm_neg]
          · exact le_trans (hxB 1 1) (le_max_left _ _)
          · exact le_trans (hxB 0 1) (le_max_left _ _)
          · exact le_trans (hxB 1 0) (le_max_left _ _)
          · exact le_trans (hxB 0 0) (le_max_left _ _)
        rw [dist_zero_right] at hxS ⊢
        calc ‖(f x).adjugate i k * (f x * (C₀ - M)) k j‖
            = ‖(f x).adjugate i k‖ * ‖(f x * (C₀ - M)) k j‖ := norm_mul _ _
          _ ≤ max B 1 * ‖(f x * (C₀ - M)) k j‖ :=
              mul_le_mul_of_nonneg_right hadj_le (norm_nonneg _)
          _ < max B 1 * (ε / max B 1) :=
              mul_lt_mul_of_pos_left hxS hBpos
          _ = ε := mul_div_cancel₀ ε (ne_of_gt hBpos)
      have hsum : (fun x ↦ ((f x).adjugate * (f x * (C₀ - M))) i j) =
          fun x ↦ (f x).adjugate i 0 * (f x * (C₀ - M)) 0 j +
            (f x).adjugate i 1 * (f x * (C₀ - M)) 1 j := by
        funext x
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsum]
      simpa using (hterm 0).add (hterm 1)
    have hzero : ((f 0).det • (C₀ - M)) i j = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst_lim
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_eq_zero] at hzero
    exact sub_eq_zero.mp (hzero.resolve_left hdet)
  intro x
  rw [hC₀ x, hCM]

/-! ### Continuous-spectrum transition matrix ODE $S_t = (i\rho^2 + 2i\xi p)[\sigma_3, S]$ -/

/-- **Equations (44) / (57)** (`\label{ZEqnNum911293}`, Section 4,
lines 382 and 503):
From $H^- = -(i\rho^2 + 2i\xi p) f^- \sigma_3$, $H^+ = -(i\rho^2 + 2i\xi p) f^+ \sigma_3$,
and $f^- = f^+ S$, we have
$\mathcal{H} := H^- - H^+ S = (i\rho^2 + 2i\xi p) f^+ [\sigma_3, S]$. -/
theorem curlyH_eq_commutator {fMinus fPlus HMinus HPlus S : Matrix (Fin 2) (Fin 2) ℂ} {ω : ℂ}
    (hrel : fMinus = fPlus * S)
    (hHM : HMinus = (-ω) • (fMinus * pauli3))
    (hHP : HPlus = (-ω) • (fPlus * pauli3)) :
    HMinus - HPlus * S = ω • (fPlus * adCommutator pauli3 S) := by
  rw [hHM, hHP, hrel, adCommutator_apply, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, neg_smul, neg_smul, smul_sub]
  abel

/-- Matrix commutator $[\sigma_3, S]$ for
$S = \begin{pmatrix} a & \bar{b} \\ b & \bar{a} \end{pmatrix}$:
$[\sigma_3, S] = \begin{pmatrix} 0 & 2\bar{b} \\ -2b & 0 \end{pmatrix}$. -/
theorem adCommutator_pauli3_scatteringMatrix (a b : ℂ) :
    adCommutator pauli3 (scatteringMatrix a b) = matrixTwo 0 (2 * star b) (-2 * b) 0 := by
  rw [pauli3_eq_matrixTwo, scatteringMatrix_def, adCommutator_matrixTwo, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Equations (45)–(46) / (59)** (`\label{ZEqnNum777118}`, Section 4, lines 385–398 and 506–516):
When $f^- = f^+ S$ and the auxiliary row-vector functions $\phi_k^\pm$ satisfy Lemma 1 Eq. (33)
for $\xi \ne \xi_k$, the source sums cancel identically in $H^- - H^+ S$, yielding
$H^-(x, \xi, t) - H^+(x, \xi, t) S(\xi, t) = f^+(x, \xi, t) S_t(\xi, t)$. -/
theorem curlyH_eq_fPlus_mul_deriv_S (N : ℕ) (u : ℝ → ℝ → ℂ) (ξ : ℂ)
    (ξn : Fin N → ℝ → ℝ) (F G : Fin N → ℝ → ℝ → Fin 2 → ℂ)
    (fMinus fPlus : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (φMinus φPlus : (Fin N ⊕ Fin N) → ℝ → ℝ → Fin 2 → ℂ)
    (S : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (x t : ℝ)
    (hrel : ∀ s : ℝ, fMinus x s = fPlus x s * S s)
    (hfP_t : ∀ i j : Fin 2, DifferentiableAt ℝ (fun s ↦ fPlus x s i j) t)
    (hS_t : ∀ i j : Fin 2, DifferentiableAt ℝ (fun s ↦ S s i j) t)
    (hξ_ne : ∀ k : Fin N ⊕ Fin N, ξ - (extEigenvalue ξn k t : ℂ) ≠ 0)
    (hφM : ∀ k : Fin N ⊕ Fin N,
      sigma3Pairing (extSourceVec G k x t) (col0 (fMinus x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φMinus k x t 0 = 0 ∧
        sigma3Pairing (extSourceVec G k x t) (col1 (fMinus x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φMinus k x t 1 = 0)
    (hφP : ∀ k : Fin N ⊕ Fin N,
      sigma3Pairing (extSourceVec G k x t) (col0 (fPlus x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φPlus k x t 0 = 0 ∧
        sigma3Pairing (extSourceVec G k x t) (col1 (fPlus x t)) +
          I * (ξ - (extEigenvalue ξn k t : ℂ)) * φPlus k x t 1 = 0) :
    laxEvolutionMat N u ξ F fMinus φMinus x t -
      laxEvolutionMat N u ξ F fPlus φPlus x t * S t =
      fPlus x t * entrywiseDeriv S t := by
  have hderiv_rel :
      entrywiseDeriv (fun s ↦ fMinus x s) t =
        entrywiseDeriv (fun s ↦ fPlus x s) t * S t + fPlus x t * entrywiseDeriv S t := by
    have hfun : (fun s ↦ fMinus x s) = fun s ↦ fPlus x s * S s := funext hrel
    rw [hfun, entrywiseDeriv_mul hfP_t hS_t]
  have hsource_cancel : ∀ k : Fin N ⊕ Fin N,
      outerMatrix (extSourceVec F k x t) (φMinus k x t) =
        outerMatrix (extSourceVec F k x t) (φPlus k x t) * S t := by
    intro k
    have hIξ : I * (ξ - (extEigenvalue ξn k t : ℂ)) ≠ 0 :=
      mul_ne_zero I_ne_zero (hξ_ne k)
    have hφM0 : φMinus k x t 0 =
        -(sigma3Pairing (extSourceVec G k x t) (col0 (fMinus x t))) /
          (I * (ξ - (extEigenvalue ξn k t : ℂ))) := by
      rw [eq_div_iff hIξ]
      linear_combination (hφM k).1
    have hφM1 : φMinus k x t 1 =
        -(sigma3Pairing (extSourceVec G k x t) (col1 (fMinus x t))) /
          (I * (ξ - (extEigenvalue ξn k t : ℂ))) := by
      rw [eq_div_iff hIξ]
      linear_combination (hφM k).2
    have hφP0 : φPlus k x t 0 =
        -(sigma3Pairing (extSourceVec G k x t) (col0 (fPlus x t))) /
          (I * (ξ - (extEigenvalue ξn k t : ℂ))) := by
      rw [eq_div_iff hIξ]
      linear_combination (hφP k).1
    have hφP1 : φPlus k x t 1 =
        -(sigma3Pairing (extSourceVec G k x t) (col1 (fPlus x t))) /
          (I * (ξ - (extEigenvalue ξn k t : ℂ))) := by
      rw [eq_div_iff hIξ]
      linear_combination (hφP k).2
    have hrel_t := hrel t
    rw [outerMatrix_def, outerMatrix_def, hφM0, hφM1, hφP0, hφP1]
    conv_rhs => rw [← eta_matrixTwo (S t), matrixTwo_mul]
    rw [matrixTwo_inj]
    have hm00 : fMinus x t 0 0 = fPlus x t 0 0 * S t 0 0 + fPlus x t 0 1 * S t 1 0 := by
      rw [hrel_t]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm01 : fMinus x t 0 1 = fPlus x t 0 0 * S t 0 1 + fPlus x t 0 1 * S t 1 1 := by
      rw [hrel_t]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm10 : fMinus x t 1 0 = fPlus x t 1 0 * S t 0 0 + fPlus x t 1 1 * S t 1 0 := by
      rw [hrel_t]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hm11 : fMinus x t 1 1 = fPlus x t 1 0 * S t 0 1 + fPlus x t 1 1 * S t 1 1 := by
      rw [hrel_t]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [sigma3Pairing_def, col0_zero, col0_one, col1_zero, col1_one, hm00, hm01, hm10, hm11]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hIξ] <;> ring
  rw [laxEvolutionMat_def, laxEvolutionMat_def, hderiv_rel, hrel t, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_assoc, Finset.sum_mul]
  have hsum_eq :
      ∑ k : Fin N ⊕ Fin N, outerMatrix (extSourceVec F k x t) (φMinus k x t) =
        ∑ k : Fin N ⊕ Fin N, outerMatrix (extSourceVec F k x t) (φPlus k x t) * S t :=
    Finset.sum_congr rfl fun k _ ↦ hsource_cancel k
  rw [hsum_eq]
  abel

/-- Extraction of the componentwise scattering ODEs $\frac{da}{dt} = 0$ and
$\frac{db}{dt} = -2(i\rho^2 + 2i\xi p) b$ from
$f^+(x, \xi, t) S_t(\xi, t) = (i\rho^2 + 2i\xi p) f^+(x, \xi, t) [\sigma_3, S(\xi, t)]$
when $\det f^+(x, \xi, t) \ne 0$ (Section 4, lines 400–404 and 518–522). -/
theorem scatteringMatrix_ode_of_lax {fPlus : Matrix (Fin 2) (Fin 2) ℂ} {a b : ℝ → ℂ} {ω : ℂ}
    {t : ℝ} (hdet : fPlus.det ≠ 0)
    (heq : fPlus * entrywiseDeriv (fun s ↦ scatteringMatrix (a s) (b s)) t =
      ω • (fPlus * adCommutator pauli3 (scatteringMatrix (a t) (b t)))) :
    deriv a t = 0 ∧ deriv b t = -2 * ω * b t := by
  have hS : entrywiseDeriv (fun s ↦ scatteringMatrix (a s) (b s)) t =
      ω • adCommutator pauli3 (scatteringMatrix (a t) (b t)) := by
    have hmul := congrArg (fun M ↦ fPlus.adjugate * M) heq
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul] at hmul
    have hcancel := congrArg (fun M ↦ (fPlus.det)⁻¹ • M) hmul
    rw [smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hdet, one_smul, mul_right_comm,
      inv_mul_cancel₀ hdet, one_mul] at hcancel
    exact hcancel
  have hfun : (fun s ↦ scatteringMatrix (a s) (b s)) =
      fun s ↦ matrixTwo (a s) (star (b s)) (b s) (star (a s)) := by
    funext s; exact scatteringMatrix_def (a s) (b s)
  rw [hfun, entrywiseDeriv_matrixTwo, adCommutator_pauli3_scatteringMatrix, matrixTwo_smul,
    matrixTwo_inj] at hS
  simp only [smul_eq_mul, mul_zero] at hS
  exact ⟨hS.1, by linear_combination hS.2.2.1⟩

/-! ### First-order linear complex ODE integration and eigenvalue constancy -/

/-- Solution of the first-order complex linear ODE $y'(s) = q(s) y(s)$ on $[0, t]$:
if $q$ is continuous and $y$ satisfies $y'(s) = q(s) y(s)$ for all $s \in [0, t]$ ($t \ge 0$),
then $y(t) = y(0) \exp\left(\int_0^t q(\tau)\,d\tau\right)$. -/
theorem solve_complex_linear_ode {y q : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hq : Continuous q)
    (hy : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt y (q s * y s) s) :
    y t = y 0 * Complex.exp (∫ τ in (0 : ℝ)..t, q τ) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let G : ℝ → ℂ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  let w : ℝ → ℂ := fun s ↦ y s * Complex.exp (-G s)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (q s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 s)
      (hq.stronglyMeasurableAtFilter volume (𝓝 s)) hq.continuousAt
  have hw_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt w 0 s := by
    intro s hs
    have h1 := hy s hs
    have h2 : HasDerivAt (fun r ↦ Complex.exp (-G r)) (Complex.exp (-G s) * (-q s)) s :=
      (hG_deriv s).neg.cexp
    have hmul := h1.mul h2
    convert hmul using 1
    ring
  have hw_const : w t = w 0 := by
    have hconv : Convex ℝ (Set.Icc (0 : ℝ) t) := convex_Icc 0 t
    have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) t) := uniqueDiffOn_Icc htpos
    exact hconv.is_const_of_fderivWithin_eq_zero
      (fun s hs ↦ (hw_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hwithin := (hw_deriv s hs).hasDerivWithinAt (s := Set.Icc 0 t)
        rw [hwithin.hasFDerivWithinAt.fderivWithin (huniq s hs)]
        ext
        simp)
      (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hw0 : w 0 = y 0 := by simp [w, hG0]
  rw [hw0] at hw_const
  calc y t = w t * Complex.exp (G t) := by
        simp only [w]
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = y 0 * Complex.exp (G t) := by rw [hw_const]

/-- Integration of $\frac{da}{dt} = 0$ on $[0, t]$: $a(t) = a(0)$ for all $t \ge 0$. -/
theorem scattering_a_const_of_deriv_zero {a : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt a 0 s) :
    a t = a 0 := by
  have h := solve_complex_linear_ode (y := a) (q := fun _ ↦ 0) ht continuous_const
    (fun s hs ↦ by simpa using ha s hs)
  simpa using h

/-- Integration of $\frac{db}{dt} = (-2i\rho^2 - 4i\xi p) b$ on $[0, t]$:
$b(t) = b(0) \exp(-2i\rho^2 t - 4i\xi p t)$ for all $t \ge 0$
(Theorems 1 and 2, lines 446 and 567). -/
theorem scattering_b_evolution {b : ℝ → ℂ} {ρ ξ p : ℂ} {t : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt b ((-2 * I * ρ ^ 2 - 4 * I * ξ * p) * b s) s) :
    b t = b 0 * Complex.exp (-2 * I * ρ ^ 2 * (t : ℂ) - 4 * I * ξ * p * (t : ℂ)) := by
  have h := solve_complex_linear_ode (y := b)
    (q := fun _ ↦ -2 * I * ρ ^ 2 - 4 * I * ξ * p) ht continuous_const hb
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul] at h
  rw [h]
  congr 2
  ring

/-- Constancy of discrete eigenvalues $\xi_k(t) = \xi_k(0)$ (Section 4, lines 405 and 523):
if $a(\xi, t) = a(\xi, 0)$ for all $t \ge 0$, $t \mapsto \xi_k(t)$ is continuous on $[0, \infty)$,
$a(\xi_k(t), t) = 0$ for all $t \ge 0$, and zeros of $\xi \mapsto a(\xi, 0)$ are isolated, then
$\xi_k(t) = \xi_k(0)$ for all $t \ge 0$. -/
theorem discrete_eigenvalue_const_of_isolated_zeros {a : ℂ → ℝ → ℂ} {ξk : ℝ → ℝ}
    (ha_const : ∀ (ξ : ℝ) (t : ℝ), 0 ≤ t → a (ξ : ℂ) t = a (ξ : ℂ) 0)
    (hξ_cont : ContinuousOn ξk (Set.Ici 0))
    (hzero : ∀ t : ℝ, 0 ≤ t → a (ξk t : ℂ) t = 0)
    (hisol : ∀ x : ℝ, a (x : ℂ) 0 = 0 → ∀ᶠ y : ℝ in 𝓝 x, a (y : ℂ) 0 = 0 → y = x) :
    ∀ t : ℝ, 0 ≤ t → ξk t = ξk 0 := by
  have hzero0 : ∀ t ∈ Set.Ici (0 : ℝ), a (ξk t : ℂ) 0 = 0 := fun t ht ↦ by
    rw [← ha_const (ξk t) t ht]
    exact hzero t ht
  have hloc : ∀ t ∈ Set.Ici (0 : ℝ), ∀ᶠ s in 𝓝[Set.Ici 0] t, ξk s = ξk t := by
    intro t ht
    have hcont_t : ContinuousWithinAt ξk (Set.Ici 0) t := hξ_cont t ht
    have hev := hcont_t.eventually (hisol (ξk t) (hzero0 t ht))
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hsmem
    exact hs (hzero0 s hsmem)
  have hopen : IsOpen {p : Set.Ici (0 : ℝ) | ξk p.1 = ξk 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨t, ht⟩ (heq : ξk t = ξk 0)
    have hnhds : ∀ᶠ p : Set.Ici (0 : ℝ) in 𝓝 ⟨t, ht⟩, ξk p.1 = ξk t := by
      have h := hloc t ht
      rw [nhdsWithin_eq_map_subtype_coe] at h
      exact h
    filter_upwards [hnhds] with p hp
    exact hp.trans heq
  have hclosed : IsClosed {p : Set.Ici (0 : ℝ) | ξk p.1 = ξk 0} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hξ_cont) continuous_const
  have hpreconn : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
    Subtype.preconnectedSpace (isPreconnected_Ici (a := (0 : ℝ)))
  have hne : ({p : Set.Ici (0 : ℝ) | ξk p.1 = ξk 0}).Nonempty := ⟨⟨0, le_rfl⟩, rfl⟩
  have huniv : {p : Set.Ici (0 : ℝ) | ξk p.1 = ξk 0} = Set.univ :=
    @IsClopen.eq_univ _ _ hpreconn _ ⟨hclosed, hopen⟩ hne
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Ici (0 : ℝ)) ∈ {p : Set.Ici (0 : ℝ) | ξk p.1 = ξk 0} := by
    rw [huniv]; trivial
  exact hmem

end
end

end Papers.arxiv_2301_04588
