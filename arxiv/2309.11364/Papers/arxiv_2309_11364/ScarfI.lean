module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne,
   "Rational extensions of an oscillator-shaped quantum well potential in a position-dependent mass
   background", arXiv:2309.11364 (rat-ext-PDM-1-copie.tex; Phys. Scr. 98 (2023) 125264),
   https://arxiv.org/abs/2309.11364.
   Original paper copyright (c) 2023 C. Quesne, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holder is implied. See README.md. -/

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi

import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Scarf I Quantum Well System (`arXiv:2309.11364`, Section 2)

Formalizes the constant-mass Scarf I Schrödinger system on `(-π/2, π/2)` from Section 2 of C.
Quesne, *Rational extensions of an oscillator-shaped quantum well potential in a position-dependent
mass background* (`arXiv:2309.11364`, `rat-ext-PDM-1-copie.tex`):
the potential `scarfIPotential`, energy spectrum `scarfIEnergy`, Gamma normalization `scarfINorm`,
ground state `scarfIGround`, Jacobi eigenfunctions `scarfIWave`, exact eigenvalue equations,
Dirichlet boundary vanishing at `±π/2`, exact `L²(-π/2, π/2)` orthonormality and Hilbert-space
completeness under the sharp parameter regime `0 < A`, `-1/2 < A - B`, `-1/2 < A + B` (strictly
generalizing `0 < B < A - 1`), and the concrete `(A, B) = (7/2, 3/2)` benchmark corresponding to
`ω = a = 1, b = 3`.

## Main declarations

* `scarfIPotential`, `scarfIPotential_def`, `scarfIPotential_eq_tan_sec`.
* `scarfIEnergy`, `scarfIEnergy_def`, `scarfIEnergy_zero`.
* `scarfINorm`, `scarfINorm_def`, `scarfINorm_pos`, `scarfINorm_sq`.
* `scarfIGround`, `scarfIGround_def`, `scarfIGround_pos`, `scarfIWave`, `scarfIWave_def`,
  `scarfIWave_zero`, `contDiffAt_scarfIGround`, `contDiffAt_scarfIWave`.
* `schrodingerOp_scarfIGround`, `schrodingerOp_scarfIWave`.
* `tendsto_scarfIWave_pi_div_two`, `tendsto_scarfIWave_neg_pi_div_two`.
* `integrableOn_scarfIWave_mul`, `integral_scarfIWave_mul_Ioo`, `intervalIntegral_scarfIWave_mul`.
* `ae_eq_zero_on_Ioo_of_forall_integral_scarfIWave_mul_eq_zero`.
* `scarfI_benchmark_witness`.

## Source correspondence

* `rat-ext-PDM-1-copie.tex`, Section 2, eqs. (2.6)–(2.10):
  - `\label{eq:U}` (eq. (2.7)): `scarfIPotential`, `scarfIPotential_def`,
    `scarfIPotential_eq_tan_sec`.
  - `\label{eq:epsilon}` (eq. (2.8)): `scarfIEnergy`, `scarfIEnergy_def`, `scarfIEnergy_zero`.
  - `\label{eq:N-bis}` (eq. (2.10)): `scarfINorm`, `scarfINorm_def`, `scarfINorm_pos`,
    `scarfINorm_sq`.
  - `\label{eq:phi}` (eq. (2.9)): `scarfIGround`, `scarfIWave`, and regularity lemmas.
  - `\label{eq:SE}` (eq. (2.6)): `schrodingerOp_scarfIGround`, `schrodingerOp_scarfIWave`, boundary
    vanishing, `L²` orthonormality, and `L²` completeness.
* Section 3 (`ω = a = 1, b = 3` benchmark via `\label{eq:A-B}` (eq. (2.20)) and
  `\label{eq:pot-ext}` (eq. (3.7))): `scarfI_benchmark_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2309_11364

open ODE

/-! ### 1. Potential, Spectrum, and Normalization -/

/-- The Scarf I potential `U(u) = (A² + B² - A) sec² u - B(2A - 1) tan u sec u`. -/
noncomputable def scarfIPotential (A B u : ℝ) : ℝ :=
  (A ^ 2 + B ^ 2 - A) / Real.cos u ^ 2 - B * (2 * A - 1) * Real.sin u / Real.cos u ^ 2

/-- Definitional formula for `scarfIPotential`. -/
theorem scarfIPotential_def (A B u : ℝ) :
    scarfIPotential A B u =
      (A ^ 2 + B ^ 2 - A) / Real.cos u ^ 2 - B * (2 * A - 1) * Real.sin u / Real.cos u ^ 2 :=
  rfl

/-- Trigonometric `tan`–`sec` form of `scarfIPotential` using `sec u = (Real.cos u)⁻¹`. -/
theorem scarfIPotential_eq_tan_sec (A B u : ℝ) :
    scarfIPotential A B u =
      (A ^ 2 + B ^ 2 - A) * (Real.cos u)⁻¹ ^ 2 -
        B * (2 * A - 1) * Real.tan u * (Real.cos u)⁻¹ := by
  rw [scarfIPotential_def, Real.tan_eq_sin_div_cos]
  simp only [div_eq_mul_inv, inv_pow]
  ring

/-- The Scarf I eigenvalue `ε_n = (A + n)²`. -/
def scarfIEnergy (A : ℝ) (n : ℕ) : ℝ := (A + n) ^ 2

/-- Definitional formula for `scarfIEnergy`. -/
theorem scarfIEnergy_def (A : ℝ) (n : ℕ) : scarfIEnergy A n = (A + n) ^ 2 := rfl

/-- Ground-state Scarf I eigenvalue `ε₀ = A²`. -/
@[simp, grind =]
theorem scarfIEnergy_zero (A : ℝ) : scarfIEnergy A 0 = A ^ 2 := by
  simp [scarfIEnergy_def]

/-- The `L²(-π/2, π/2)` normalization constant `\mathcal{N}_n` of the `n`-th Scarf I
eigenfunction. -/
noncomputable def scarfINorm (A B : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt
    ((2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
      ((2 : ℝ) ^ (2 * A) * Real.Gamma (A - B + n + 1 / 2) *
        Real.Gamma (A + B + n + 1 / 2)))

/-- Definitional formula for `scarfINorm`. -/
theorem scarfINorm_def (A B : ℝ) (n : ℕ) :
    scarfINorm A B n =
      Real.sqrt
        ((2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
          ((2 : ℝ) ^ (2 * A) * Real.Gamma (A - B + n + 1 / 2) *
            Real.Gamma (A + B + n + 1 / 2))) :=
  rfl

private lemma scarfINorm_radicand_pos {A B : ℝ} (hA : 0 < A) (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (n : ℕ) :
    0 < (2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
      ((2 : ℝ) ^ (2 * A) * Real.Gamma (A - B + n + 1 / 2) * Real.Gamma (A + B + n + 1 / 2)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : 0 < 2 * A + 2 * (n : ℝ) := by linarith
  have h2 : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  have h3 : 0 < Real.Gamma (2 * A + n) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : (0 : ℝ) < (2 : ℝ) ^ (2 * A) := Real.rpow_pos_of_pos two_pos _
  have h5 : 0 < Real.Gamma (A - B + n + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h6 : 0 < Real.Gamma (A + B + n + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  exact div_pos (mul_pos (mul_pos h1 h2) h3) (mul_pos (mul_pos h4 h5) h6)

/-- Strict positivity of `scarfINorm` when `0 < A`, `-(1 / 2) < A - B`, and
`-(1 / 2) < A + B`. -/
theorem scarfINorm_pos {A B : ℝ} (hA : 0 < A) (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (n : ℕ) : 0 < scarfINorm A B n := by
  rw [scarfINorm_def]
  exact Real.sqrt_pos.mpr (scarfINorm_radicand_pos hA hAB₁ hAB₂ n)

/-- Squared normalization constant `scarfINorm A B n ^ 2` when `0 < A`, `-(1 / 2) < A - B`,
and `-(1 / 2) < A + B`. -/
theorem scarfINorm_sq {A B : ℝ} (hA : 0 < A) (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (n : ℕ) :
    scarfINorm A B n ^ 2 =
      (2 * A + 2 * n) * (n ! : ℝ) * Real.Gamma (2 * A + n) /
        ((2 : ℝ) ^ (2 * A) * Real.Gamma (A - B + n + 1 / 2) *
          Real.Gamma (A + B + n + 1 / 2)) := by
  rw [scarfINorm_def]
  exact Real.sq_sqrt (scarfINorm_radicand_pos hA hAB₁ hAB₂ n).le

/-! ### 2. Ground State, Wavefunctions, Regularity, and Schrödinger Equation -/

/-- The unnormalized Scarf I ground state
`φ₀(u) = (1 - sin u)^((A - B) / 2) (1 + sin u)^((A + B) / 2)`. -/
noncomputable def scarfIGround (A B u : ℝ) : ℝ :=
  (1 - Real.sin u) ^ ((A - B) / 2) * (1 + Real.sin u) ^ ((A + B) / 2)

/-- Definitional formula for `scarfIGround`. -/
theorem scarfIGround_def (A B u : ℝ) :
    scarfIGround A B u = (1 - Real.sin u) ^ ((A - B) / 2) * (1 + Real.sin u) ^ ((A + B) / 2) :=
  rfl

private lemma sin_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin u ∈ Ioo (-1 : ℝ) 1 :=
  Real.sinPartialHomeomorph.map_source' hu

private lemma one_sub_sin_pos {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 - Real.sin u :=
  sub_pos.mpr (sin_mem_Ioo hu).2

private lemma one_add_sin_pos {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < 1 + Real.sin u := by
  linarith [(sin_mem_Ioo hu).1]

/-- Strict positivity of `scarfIGround` on `(-π/2, π/2)` for all real parameters `A, B`. -/
theorem scarfIGround_pos (A B : ℝ) {u : ℝ} (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < scarfIGround A B u := by
  rw [scarfIGround_def]
  exact mul_pos (Real.rpow_pos_of_pos (one_sub_sin_pos hu) _)
    (Real.rpow_pos_of_pos (one_add_sin_pos hu) _)

/-- The normalized `n`-th Scarf I eigenfunction
`φ_n(u) = \mathcal{N}_n φ₀(u) P_n^{(A - B - 1/2, A + B - 1/2)}(sin u)`. -/
noncomputable def scarfIWave (A B : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  scarfINorm A B n * scarfIGround A B u *
    (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u)

/-- Definitional formula for `scarfIWave`. -/
theorem scarfIWave_def (A B : ℝ) (n : ℕ) (u : ℝ) :
    scarfIWave A B n u =
      scarfINorm A B n * scarfIGround A B u *
        (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u) :=
  rfl

/-- Degree-zero Scarf I wavefunction `φ₀(u)` up to normalization. -/
@[simp, grind =]
theorem scarfIWave_zero (A B u : ℝ) :
    scarfIWave A B 0 u = scarfINorm A B 0 * scarfIGround A B u := by
  simp [scarfIWave_def]

private lemma contDiffAt_poly_eval (P : ℝ[X]) {k : WithTop ℕ∞} (y : ℝ) :
    ContDiffAt ℝ k (fun t ↦ P.eval t) y :=
  P.induction_on' (fun _ _ hp hq ↦ by simpa only [eval_add] using hp.add hq) fun m a ↦ by
    simpa only [eval_monomial] using
      (contDiffAt_const.mul (contDiffAt_id.pow m) : ContDiffAt ℝ k (fun t : ℝ ↦ a * t ^ m) y)

private lemma deriv_poly_eval (P : ℝ[X]) :
    deriv (fun t ↦ P.eval t) = fun t ↦ P.derivative.eval t :=
  funext fun t ↦ (P.hasDerivAt t).deriv

/-- Smoothness (`C^k` for every `k`) of `scarfIGround` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIGround (A B : ℝ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiffAt ℝ k (scarfIGround A B) u := by
  have hfn : scarfIGround A B = fun t ↦
      (1 - Real.sin t) ^ ((A - B) / 2) * (1 + Real.sin t) ^ ((A + B) / 2) :=
    funext (scarfIGround_def A B)
  rw [hfn]
  exact ((contDiffAt_const.sub Real.contDiff_sin.contDiffAt).rpow_const_of_ne
    (one_sub_sin_pos hu).ne').mul
    ((contDiffAt_const.add Real.contDiff_sin.contDiffAt).rpow_const_of_ne
      (one_add_sin_pos hu).ne')

/-- Smoothness (`C^k` for every `k`) of `scarfIWave` on `(-π/2, π/2)`. -/
theorem contDiffAt_scarfIWave (A B : ℝ) (n : ℕ) {k : WithTop ℕ∞} {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ContDiffAt ℝ k (scarfIWave A B n) u := by
  have hfn : scarfIWave A B n = fun t ↦ scarfINorm A B n * scarfIGround A B t *
      (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin t) :=
    funext (scarfIWave_def A B n)
  rw [hfn]
  exact (contDiffAt_const.mul (contDiffAt_scarfIGround A B hu)).mul
    ((contDiffAt_poly_eval _ _).comp u Real.contDiff_sin.contDiffAt)

private lemma hasDerivAt_scarfIGround (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (scarfIGround A B)
      ((B - A * Real.sin u) / Real.cos u * scarfIGround A B u) u := by
  have hfn : scarfIGround A B = fun t ↦
      (1 - Real.sin t) ^ ((A - B) / 2) * (1 + Real.sin t) ^ ((A + B) / 2) :=
    funext (scarfIGround_def A B)
  have hs1 := one_sub_sin_pos hu
  have hs2 := one_add_sin_pos hu
  have hc := Real.cos_pos_of_mem_Ioo hu
  have hd1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (Real.hasDerivAt_sin u)).rpow_const
    (p := (A - B) / 2) (Or.inl hs1.ne')
  have hd2 := ((hasDerivAt_const u (1 : ℝ)).fun_add (Real.hasDerivAt_sin u)).rpow_const
    (p := (A + B) / 2) (Or.inl hs2.ne')
  rw [hfn]
  refine (hd1.fun_mul hd2).congr_deriv ?_
  dsimp only
  rw [Real.rpow_sub hs1, Real.rpow_one, Real.rpow_sub hs2, Real.rpow_one]
  have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  field_simp [hs1.ne', hs2.ne', hc.ne']
  linear_combination (2 * (B - A * Real.sin u)) * hcs

private lemma hasDerivAt_scarfILogDeriv (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    HasDerivAt (fun t ↦ (B - A * Real.sin t) / Real.cos t)
      ((-A + B * Real.sin u) / Real.cos u ^ 2) u := by
  have hc := Real.cos_pos_of_mem_Ioo hu
  refine (((hasDerivAt_const u B).fun_sub ((Real.hasDerivAt_sin u).const_mul A)).fun_div
    (Real.hasDerivAt_cos u) hc.ne').congr_deriv ?_
  field_simp [hc.ne']
  linear_combination -A * Real.sin_sq_add_cos_sq u

/-- Ground-state Schrödinger eigenvalue equation `H φ₀ = A² φ₀` on `(-π/2, π/2)`, valid for all
real parameters `A, B`. -/
theorem schrodingerOp_scarfIGround (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential A B) (scarfIGround A B) u = A ^ 2 * scarfIGround A B u := by
  have hev : deriv (scarfIGround A B) =ᶠ[𝓝 u]
      fun t ↦ ((B - A * Real.sin t) / Real.cos t) * scarfIGround A B t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun _ ht ↦ (hasDerivAt_scarfIGround A B ht).deriv
  have hd2 := ((hasDerivAt_scarfILogDeriv A B hu).fun_mul (hasDerivAt_scarfIGround A B hu)).deriv
  have hc := Real.cos_pos_of_mem_Ioo hu
  have halg : -((-A + B * Real.sin u) / Real.cos u ^ 2 + ((B - A * Real.sin u) / Real.cos u) ^ 2) +
      scarfIPotential A B u = A ^ 2 := by
    rw [scarfIPotential_def]
    have hcs : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    field_simp [hc.ne']
    rw [hcs]
    ring
  rw [schrodingerOp_def, hev.deriv_eq, hd2]
  linear_combination scarfIGround A B u * halg

/-- Exact Scarf I Schrödinger eigenvalue equation `H φ_n = (A + n)² φ_n` on `(-π/2, π/2)` for
all real parameters `A, B` and `n : ℕ`. -/
theorem schrodingerOp_scarfIWave (A B : ℝ) (n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    schrodingerOp (scarfIPotential A B) (scarfIWave A B n) u =
      scarfIEnergy A n * scarfIWave A B n u := by
  set P := jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n
  have hfn : scarfIWave A B n = fun t ↦ scarfINorm A B n *
      (scarfIGround A B t * P.eval (Real.sin t)) := by
    ext t; rw [scarfIWave_def]; ring
  have hφ₀ := scarfIGround_pos A B hu
  have hgauge := inv_mul_schrodingerOp_div_comp (U := scarfIPotential A B)
    (φ₀ := scarfIGround A B) (η := Real.sin) (Ξ := fun _ ↦ 1) (P := fun t ↦ P.eval t)
    (contDiffAt_scarfIGround A B hu) Real.contDiff_sin.contDiffAt contDiffAt_const
    (contDiffAt_poly_eval P _) hφ₀.ne' one_ne_zero
  have hdsin : deriv Real.sin u = Real.cos u := Real.deriv_sin ▸ rfl
  have hd2sin : deriv (deriv Real.sin) u = -Real.sin u := by
    rw [Real.deriv_sin]; exact (Real.hasDerivAt_cos u).deriv
  have hdφ₀ : deriv (scarfIGround A B) u =
      (B - A * Real.sin u) / Real.cos u * scarfIGround A B u :=
    (hasDerivAt_scarfIGround A B hu).deriv
  have hc := Real.cos_pos_of_mem_Ioo hu
  simp only [div_one, deriv_const', mul_zero, sub_zero, add_zero,
    schrodingerOp_scarfIGround A B hu, hdsin, hd2sin, hdφ₀, deriv_poly_eval] at hgauge
  rw [mul_div_cancel_right₀ _ hφ₀.ne', mul_div_cancel_right₀ _ hφ₀.ne',
    show 2 * ((B - A * Real.sin u) / Real.cos u) * Real.cos u = 2 * B - 2 * A * Real.sin u by
      field_simp [hc.ne'],
    show Real.cos u ^ 2 = 1 - Real.sin u ^ 2 by linarith [Real.sin_sq_add_cos_sq u],
    inv_mul_eq_iff_eq_mul₀ hφ₀.ne'] at hgauge
  have hode := congrArg (eval (Real.sin u)) (jacobiPoly_ode ℝ (A - B - 1 / 2) (A + B - 1 / 2) n)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero] at hode
  rw [hfn, schrodingerOp_smul, hgauge, scarfIEnergy_def]
  dsimp only [P]
  linear_combination -(scarfINorm A B n * scarfIGround A B u) * hode

/-! ### 3. Boundary Vanishing at `±π/2` -/

private lemma continuous_scarfIGround {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B) :
    Continuous (scarfIGround A B) := by
  have hfn : scarfIGround A B = fun u ↦
      (1 - Real.sin u) ^ ((A - B) / 2) * (1 + Real.sin u) ^ ((A + B) / 2) :=
    funext (scarfIGround_def A B)
  rw [hfn]
  exact ((continuous_const.sub Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith)).mul
    ((continuous_const.add Real.continuous_sin).rpow_const fun _ ↦ Or.inr (by linarith))

private lemma continuous_scarfIWave {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B) (n : ℕ) :
    Continuous (scarfIWave A B n) := by
  have hfn : scarfIWave A B n = fun u ↦ scarfINorm A B n * scarfIGround A B u *
      (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u) :=
    funext (scarfIWave_def A B n)
  rw [hfn]
  exact (continuous_const.mul (continuous_scarfIGround hAB₁ hAB₂)).mul
    ((jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).continuous.comp Real.continuous_sin)

/-- Dirichlet boundary vanishing `φ_n(u) → 0` as `u → π/2` when `0 < A - B` and `0 < A + B`. -/
theorem tendsto_scarfIWave_pi_div_two {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B)
    (n : ℕ) :
    Tendsto (scarfIWave A B n) (𝓝 (Real.pi / 2)) (𝓝 0) := by
  have hval : scarfIWave A B n (Real.pi / 2) = 0 := by
    rw [scarfIWave_def, scarfIGround_def, Real.sin_pi_div_two, sub_self,
      Real.zero_rpow (by linarith : (A - B) / 2 ≠ 0), zero_mul, mul_zero, zero_mul]
  simpa [hval] using ((continuous_scarfIWave hAB₁ hAB₂ n).continuousAt (x := Real.pi / 2)).tendsto

/-- Dirichlet boundary vanishing `φ_n(u) → 0` as `u → -π/2` when `0 < A - B` and `0 < A + B`. -/
theorem tendsto_scarfIWave_neg_pi_div_two {A B : ℝ} (hAB₁ : 0 < A - B) (hAB₂ : 0 < A + B)
    (n : ℕ) :
    Tendsto (scarfIWave A B n) (𝓝 (-(Real.pi / 2))) (𝓝 0) := by
  have hval : scarfIWave A B n (-(Real.pi / 2)) = 0 := by
    rw [scarfIWave_def, scarfIGround_def, Real.sin_neg, Real.sin_pi_div_two, add_neg_cancel,
      Real.zero_rpow (by linarith : (A + B) / 2 ≠ 0), mul_zero, mul_zero, zero_mul]
  simpa [hval] using
    ((continuous_scarfIWave hAB₁ hAB₂ n).continuousAt (x := -(Real.pi / 2))).tendsto

/-! ### 4. Exact `L²(-π/2, π/2)` Orthonormality -/

private lemma cos_eq_one_sub_sin_mul_one_add_sin_rpow {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos u = (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (1 / 2 : ℝ) := by
  have hc := Real.cos_pos_of_mem_Ioo hu
  have h1 := one_sub_sin_pos hu
  have h2 := one_add_sin_pos hu
  have hsq : Real.cos u ^ 2 = (1 - Real.sin u) * (1 + Real.sin u) := by
    linarith [Real.sin_sq_add_cos_sq u]
  calc Real.cos u = (Real.cos u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hc.le]; norm_num
    _ = ((1 - Real.sin u) * (1 + Real.sin u)) ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_two, hsq]
    _ = (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow h1.le h2.le

private lemma cos_mul_jacobiWeight_sin_eq_ground_sq (A B : ℝ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.cos u * ((1 - Real.sin u) ^ (A - B - 1 / 2) * (1 + Real.sin u) ^ (A + B - 1 / 2)) =
      scarfIGround A B u ^ 2 := by
  have h1 := one_sub_sin_pos hu
  have h2 := one_add_sin_pos hu
  rw [cos_eq_one_sub_sin_mul_one_add_sin_rpow hu, scarfIGround_def, mul_pow]
  have ha : (1 - Real.sin u) ^ (1 / 2 : ℝ) * (1 - Real.sin u) ^ (A - B - 1 / 2) =
      ((1 - Real.sin u) ^ ((A - B) / 2)) ^ 2 := by
    rw [← Real.rpow_add h1, ← Real.rpow_two, ← Real.rpow_mul h1.le]
    congr 1; ring
  have hb : (1 + Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (A + B - 1 / 2) =
      ((1 + Real.sin u) ^ ((A + B) / 2)) ^ 2 := by
    rw [← Real.rpow_add h2, ← Real.rpow_two, ← Real.rpow_mul h2.le]
    congr 1; ring
  linear_combination ((1 + Real.sin u) ^ (1 / 2 : ℝ) * (1 + Real.sin u) ^ (A + B - 1 / 2)) * ha +
    ((1 - Real.sin u) ^ ((A - B) / 2)) ^ 2 * hb

private lemma abs_cos_smul_jacobiIntegrand_eq_scarfIWave_mul (A B : ℝ) (m n : ℕ) {u : ℝ}
    (hu : u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.cos u| • (scarfINorm A B m * scarfINorm A B n *
      ((1 - Real.sin u) ^ (A - B - 1 / 2) * (1 + Real.sin u) ^ (A + B - 1 / 2) *
        (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) m).eval (Real.sin u) *
        (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u))) =
      scarfIWave A B m u * scarfIWave A B n u := by
  have hc := Real.cos_pos_of_mem_Ioo hu
  rw [smul_eq_mul, abs_of_pos hc, scarfIWave_def, scarfIWave_def]
  have hw := cos_mul_jacobiWeight_sin_eq_ground_sq A B hu
  set pm := (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) m).eval (Real.sin u)
  set pn := (jacobiPoly ℝ (A - B - 1 / 2) (A + B - 1 / 2) n).eval (Real.sin u)
  linear_combination (scarfINorm A B m * scarfINorm A B n * pm * pn) * hw

/-- Integrability of `u ↦ scarfIWave A B m u * scarfIWave A B n u` on `(-π/2, π/2)` whenever
`-(1 / 2) < A - B` and `-(1 / 2) < A + B`. -/
theorem integrableOn_scarfIWave_mul {A B : ℝ} (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (m n : ℕ) :
    IntegrableOn (fun u ↦ scarfIWave A B m u * scarfIWave A B n u)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  let S := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let α := A - B - 1 / 2
  let β := A + B - 1 / 2
  have hα : -1 < α := by dsimp only [α]; linarith
  have hβ : -1 < β := by dsimp only [β]; linarith
  let g : ℝ → ℝ := fun x ↦ scarfINorm A B m * scarfINorm A B n *
    ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x)
  have himg : Real.sin '' S = Ioo (-1 : ℝ) 1 :=
    Real.sinPartialHomeomorph.image_source_eq_target
  have hint_g : IntegrableOn g (Ioo (-1 : ℝ) 1) := by
    have hi := (intervalIntegrable_one_sub_rpow_mul_one_add_rpow_mul_jacobi hα hβ m n).const_mul
      (scarfINorm A B m * scarfINorm A B n)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi).mono_set
      Ioo_subset_Ioc_self
  rw [← himg] at hint_g
  rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn] at hint_g
  exact hint_g.congr_fun (fun u hu ↦ by
      dsimp only [g]
      exact abs_cos_smul_jacobiIntegrand_eq_scarfIWave_mul A B m n hu)
    measurableSet_Ioo

/-- Exact `L²(-π/2, π/2)` orthonormality of `scarfIWave` when `0 < A`, `-(1 / 2) < A - B`,
and `-(1 / 2) < A + B`. -/
theorem integral_scarfIWave_mul_Ioo {A B : ℝ} (hA : 0 < A) (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (m n : ℕ) :
    ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), scarfIWave A B m u * scarfIWave A B n u =
      if m = n then 1 else 0 := by
  let S := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let α := A - B - 1 / 2
  let β := A + B - 1 / 2
  have hα : -1 < α := by dsimp only [α]; linarith
  have hβ : -1 < β := by dsimp only [β]; linarith
  let g : ℝ → ℝ := fun x ↦ scarfINorm A B m * scarfINorm A B n *
    ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x)
  have himg : Real.sin '' S = Ioo (-1 : ℝ) 1 :=
    Real.sinPartialHomeomorph.image_source_eq_target
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn g
  change ∫ x in Real.sin '' S, g x = ∫ u in S, |Real.cos u| • g (Real.sin u) at hcov
  rw [himg] at hcov
  have hcongr : ∫ u in S, scarfIWave A B m u * scarfIWave A B n u =
      ∫ u in S, |Real.cos u| • g (Real.sin u) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦
      (abs_cos_smul_jacobiIntegrand_eq_scarfIWave_mul A B m n hu).symm
  rw [hcongr, ← hcov, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  change ∫ x in (-1 : ℝ)..1, scarfINorm A B m * scarfINorm A B n *
      ((1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x * (jacobiPoly ℝ α β n).eval x) = _
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hmn
  · subst hmn
    have hint_eq :
        (∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β * (jacobiPoly ℝ α β m).eval x *
          (jacobiPoly ℝ α β m).eval x) =
        ∫ x in (-1 : ℝ)..1, (1 - x) ^ α * (1 + x) ^ β *
          ((jacobiPoly ℝ α β m).eval x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hint_eq, integral_jacobiPoly_sq hα hβ m (Or.inr (by dsimp only [α, β]; linarith)),
      ← sq, scarfINorm_sq hA hAB₁ hAB₂ m]
    have h1 : α + β + 1 = 2 * A := by dsimp only [α, β]; ring
    have h2 : 2 * (m : ℝ) + α + β + 1 = 2 * A + 2 * m := by dsimp only [α, β]; ring
    have h3 : (m : ℝ) + α + 1 = A - B + m + 1 / 2 := by dsimp only [α]; ring
    have h4 : (m : ℝ) + β + 1 = A + B + m + 1 / 2 := by dsimp only [β]; ring
    have h5 : (m : ℝ) + α + β + 1 = 2 * A + m := by dsimp only [α, β]; ring
    rw [h1, h2, h3, h4, h5]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2A : 2 * A + 2 * (m : ℝ) ≠ 0 := by linarith
    have hfac : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2pow : (2 : ℝ) ^ (2 * A) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hG1 : Real.Gamma (2 * A + m) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (A - B + m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (A + B + m + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [h2A, hfac, h2pow, hG1, hG2, hG3]
    exact div_self (mul_ne_zero (Real.Gamma_pos_of_pos (by linarith)).ne'
      (Real.Gamma_pos_of_pos (by linarith)).ne')
  · rw [integral_jacobiPoly_mul_eq_zero hα hβ hmn, mul_zero]

/-- Interval-integral form of the `L²(-π/2, π/2)` orthonormality of `scarfIWave` when
`0 < A`, `-(1 / 2) < A - B`, and `-(1 / 2) < A + B`. -/
theorem intervalIntegral_scarfIWave_mul {A B : ℝ} (hA : 0 < A) (hAB₁ : -(1 / 2) < A - B)
    (hAB₂ : -(1 / 2) < A + B) (m n : ℕ) :
    ∫ u in (-(Real.pi / 2))..(Real.pi / 2), scarfIWave A B m u * scarfIWave A B n u =
      if m = n then 1 else 0 := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_eq_integral_Ioo, integral_scarfIWave_mul_Ioo hA hAB₁ hAB₂ m n]

/-! ### 5. Completeness in `L²(-π/2, π/2)` -/

/-- **Completeness of `scarfIWave` in `L²(-π/2, π/2)`**: when `0 < A`, `-(1 / 2) < A - B`,
and `-(1 / 2) < A + B`, any `f ∈ L²(-π/2, π/2)` orthogonal to every `scarfIWave A B n` vanishes
Lebesgue-almost everywhere on `(-π/2, π/2)`. -/
theorem ae_eq_zero_on_Ioo_of_forall_integral_scarfIWave_mul_eq_zero {A B : ℝ} (hA : 0 < A)
    (hAB₁ : -(1 / 2) < A - B) (hAB₂ : -(1 / 2) < A + B) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))))
    (hzero : ∀ n : ℕ,
      ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2), f u * scarfIWave A B n u = 0) :
    f =ᵐ[volume.restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))] 0 := by
  let S := Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let T := Ioo (-1 : ℝ) 1
  let α := A - B - 1 / 2
  let β := A + B - 1 / 2
  have hα : -1 < α := by dsimp only [α]; linarith
  have hβ : -1 < β := by dsimp only [β]; linarith
  have himg : Real.sin '' S = T := Real.sinPartialHomeomorph.image_source_eq_target
  let g : ℝ → ℝ := fun x ↦ f (Real.arcsin x) / scarfIGround A B (Real.arcsin x)
  have hg_meas : AEStronglyMeasurable g (volume.restrict T) := by
    let f₀ : ℝ → ℝ := hf.aestronglyMeasurable.mk f
    have hae_f : f =ᵐ[volume.restrict S] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    dsimp only [S] at hae_f
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae_f
    simp only [not_imp] at hae_f
    have hnull_img : volume (Real.sin '' {u | u ∈ S ∧ f u ≠ f₀ u}) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        Real.differentiable_sin.differentiableOn hae_f
    have hsub : {x | x ∈ T ∧ f (Real.arcsin x) ≠ f₀ (Real.arcsin x)} ⊆
        Real.sin '' {u | u ∈ S ∧ f u ≠ f₀ u} := by
      rintro x ⟨hxT, hxne⟩
      refine ⟨Real.arcsin x, ⟨Real.sinPartialHomeomorph.map_target' hxT, hxne⟩, ?_⟩
      exact Real.sinPartialHomeomorph.right_inv' hxT
    have hae_comp : (fun x ↦ f (Real.arcsin x)) =ᵐ[volume.restrict T]
        fun x ↦ f₀ (Real.arcsin x) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
      simp only [not_imp]
      exact measure_mono_null hsub hnull_img
    have hf₀_meas : AEStronglyMeasurable (fun x ↦ f₀ (Real.arcsin x)) (volume.restrict T) :=
      (hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
        Real.continuous_arcsin.measurable).stronglyMeasurable.aestronglyMeasurable
    have hcomp_meas : AEStronglyMeasurable (fun x ↦ f (Real.arcsin x)) (volume.restrict T) :=
      hf₀_meas.congr hae_comp.symm
    have hground_meas : Measurable (fun x ↦ scarfIGround A B (Real.arcsin x)) := by
      have hfn : (fun x ↦ scarfIGround A B (Real.arcsin x)) = fun x ↦
          (1 - Real.sin (Real.arcsin x)) ^ ((A - B) / 2) *
            (1 + Real.sin (Real.arcsin x)) ^ ((A + B) / 2) := by
        ext x; exact scarfIGround_def A B (Real.arcsin x)
      rw [hfn]
      exact (((measurable_const.sub (Real.continuous_sin.measurable.comp
          Real.continuous_arcsin.measurable)).pow_const _).mul
        ((measurable_const.add (Real.continuous_sin.measurable.comp
          Real.continuous_arcsin.measurable)).pow_const _))
    have hg_eq : g = fun x ↦ f (Real.arcsin x) * (scarfIGround A B (Real.arcsin x))⁻¹ :=
      funext fun x ↦ div_eq_mul_inv _ _
    rw [hg_eq]
    exact hcomp_meas.mul hground_meas.inv.stronglyMeasurable.aestronglyMeasurable
  have hg_int : IntegrableOn (fun x ↦ jacobiWeight α β x * g x ^ 2) T volume := by
    have hf_sq : IntegrableOn (fun u ↦ f u ^ 2) S volume :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hcongr_sq : IntegrableOn (fun u ↦ |Real.cos u| •
        (jacobiWeight α β (Real.sin u) * g (Real.sin u) ^ 2)) S volume := by
      refine hf_sq.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
      have hc := Real.cos_pos_of_mem_Ioo hu
      have hφ := (scarfIGround_pos A B hu).ne'
      have harc : Real.arcsin (Real.sin u) = u := Real.sinPartialHomeomorph.left_inv' hu
      have hw := cos_mul_jacobiWeight_sin_eq_ground_sq A B hu
      simp only [smul_eq_mul, abs_of_pos hc, g, harc, div_pow]
      rw [jacobiWeight_def]
      calc f u ^ 2
          = scarfIGround A B u ^ 2 * (f u ^ 2 / scarfIGround A B u ^ 2) :=
              (mul_div_cancel₀ _ (pow_ne_zero 2 hφ)).symm
        _ = (Real.cos u * ((1 - Real.sin u) ^ α * (1 + Real.sin u) ^ β)) *
              (f u ^ 2 / scarfIGround A B u ^ 2) := by rw [hw]
        _ = Real.cos u * ((1 - Real.sin u) ^ α * (1 + Real.sin u) ^ β *
              (f u ^ 2 / scarfIGround A B u ^ 2)) := by ring
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn
      (fun x ↦ jacobiWeight α β x * g x ^ 2)).mpr hcongr_sq
  have hg_memLp : MemLp g 2 (jacobiMeasure α β) :=
    (memLp_two_jacobiMeasure_iff α β hg_meas).mpr hg_int
  have hg_orth : ∀ n : ℕ,
      ∫ x in (-1 : ℝ)..1, g x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x = 0 := by
    intro n
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    change ∫ x in T, g x * (jacobiPoly ℝ α β n).eval x * jacobiWeight α β x = 0
    rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt) Real.sinPartialHomeomorph.injOn]
    have hcongr_n : ∫ u in S, |Real.cos u| •
        (g (Real.sin u) * (jacobiPoly ℝ α β n).eval (Real.sin u) *
          jacobiWeight α β (Real.sin u)) =
        ∫ u in S, (scarfINorm A B n)⁻¹ * (f u * scarfIWave A B n u) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hc := Real.cos_pos_of_mem_Ioo hu
      have hφ := (scarfIGround_pos A B hu).ne'
      have hN := (scarfINorm_pos hA hAB₁ hAB₂ n).ne'
      have harc : Real.arcsin (Real.sin u) = u := Real.sinPartialHomeomorph.left_inv' hu
      have hw := cos_mul_jacobiWeight_sin_eq_ground_sq A B hu
      simp only [smul_eq_mul, abs_of_pos hc, g, harc]
      rw [jacobiWeight_def, scarfIWave_def]
      calc Real.cos u * (f u / scarfIGround A B u *
              (jacobiPoly ℝ α β n).eval (Real.sin u) *
              ((1 - Real.sin u) ^ α * (1 + Real.sin u) ^ β))
          = (Real.cos u * ((1 - Real.sin u) ^ α * (1 + Real.sin u) ^ β)) /
              scarfIGround A B u * (f u * (jacobiPoly ℝ α β n).eval (Real.sin u)) := by ring
        _ = scarfIGround A B u ^ 2 / scarfIGround A B u *
              (f u * (jacobiPoly ℝ α β n).eval (Real.sin u)) := by rw [hw]
        _ = scarfIGround A B u * (f u * (jacobiPoly ℝ α β n).eval (Real.sin u)) := by
              rw [sq, mul_div_cancel_right₀ _ hφ]
        _ = (scarfINorm A B n)⁻¹ * (f u * (scarfINorm A B n * scarfIGround A B u *
              (jacobiPoly ℝ α β n).eval (Real.sin u))) := by
              field_simp [hN]
    rw [hcongr_n, integral_const_mul, hzero n, mul_zero]
  have hg_zero : g =ᵐ[volume.restrict T] 0 :=
    ae_eq_zero_on_Ioo_of_forall_intervalIntegral_jacobiPoly_mul_eq_zero
      hα hβ hg_memLp hg_orth
  dsimp only [T] at hg_zero
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff] at hg_zero
  simp only [Pi.zero_apply, not_imp] at hg_zero
  have hdiff_M : DifferentiableOn ℝ Real.arcsin {x | x ∈ T ∧ g x ≠ 0} :=
    Real.differentiableOn_arcsin.mono fun x hx ↦ by
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl) <;> linarith [hx.1.1, hx.1.2]
  have hnull_S_img : volume (Real.arcsin '' {x | x ∈ T ∧ g x ≠ 0}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_M hg_zero
  have hsub_S : {u | u ∈ S ∧ f u ≠ 0} ⊆ Real.arcsin '' {x | x ∈ T ∧ g x ≠ 0} := by
    rintro u ⟨huS, hfu⟩
    refine ⟨Real.sin u, ⟨sin_mem_Ioo huS, ?_⟩, Real.sinPartialHomeomorph.left_inv' huS⟩
    have harc : Real.arcsin (Real.sin u) = u := Real.sinPartialHomeomorph.left_inv' huS
    change f (Real.arcsin (Real.sin u)) / scarfIGround A B (Real.arcsin (Real.sin u)) ≠ 0
    rw [harc]
    exact div_ne_zero hfu (scarfIGround_pos A B huS).ne'
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo, ae_iff]
  simp only [Pi.zero_apply, not_imp]
  exact measure_mono_null hsub_S hnull_S_img

/-! ### 6. Concrete Benchmark Witness -/

/-- Concrete benchmark witness at `A = 7 / 2`, `B = 3 / 2` (corresponding to `ω = a = 1`, `b = 3`):
verifies `0 < B < A - 1`, ground-state energy `49 / 4`, ground-state normalization
`4 / (3 √π)`, exact Schrödinger eigenvalue equations for all `n : ℕ`, and unit `L²` norms for
all `n : ℕ`. -/
theorem scarfI_benchmark_witness :
    (0 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < (7 / 2 : ℝ) - 1 ∧
      scarfIEnergy (7 / 2) 0 = 49 / 4 ∧
      scarfINorm (7 / 2) (3 / 2) 0 = 4 / (3 * Real.sqrt Real.pi) ∧
      (∀ n : ℕ, ∀ u ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
        schrodingerOp (scarfIPotential (7 / 2) (3 / 2)) (scarfIWave (7 / 2) (3 / 2) n) u =
          scarfIEnergy (7 / 2) n * scarfIWave (7 / 2) (3 / 2) n u) ∧
      (∀ n : ℕ, ∫ u in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        scarfIWave (7 / 2) (3 / 2) n u * scarfIWave (7 / 2) (3 / 2) n u = 1) := by
  have hnorm0 : scarfINorm (7 / 2) (3 / 2) 0 = 4 / (3 * Real.sqrt Real.pi) := by
    have hΓ7 : Real.Gamma (2 * (7 / 2 : ℝ) + (0 : ℕ)) = 720 := by
      rw [show 2 * (7 / 2 : ℝ) + ((0 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hΓ52 : Real.Gamma ((7 / 2 : ℝ) - 3 / 2 + (0 : ℕ) + 1 / 2) = 3 / 4 * Real.sqrt Real.pi := by
      rw [show (7 / 2 : ℝ) - 3 / 2 + ((0 : ℕ) : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have hΓ112 : Real.Gamma ((7 / 2 : ℝ) + 3 / 2 + (0 : ℕ) + 1 / 2) =
        945 / 32 * Real.sqrt Real.pi := by
      rw [show (7 / 2 : ℝ) + 3 / 2 + ((0 : ℕ) : ℝ) + 1 / 2 = (9 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num),
        show (9 / 2 : ℝ) = (7 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have h27 : (2 : ℝ) ^ (2 * (7 / 2 : ℝ)) = 128 := by norm_num
    rw [scarfINorm_def, hΓ7, hΓ52, hΓ112, h27]
    have hrad : (2 * (7 / 2 : ℝ) + 2 * ((0 : ℕ) : ℝ)) * ((0 ! : ℕ) : ℝ) * 720 /
        (128 * (3 / 4 * Real.sqrt Real.pi) * (945 / 32 * Real.sqrt Real.pi)) =
        (4 / (3 * Real.sqrt Real.pi)) ^ 2 := by
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, mul_zero, add_zero, mul_one]
      field_simp [hsqrt_ne]
      norm_num
    rw [hrad, Real.sqrt_sq (by positivity)]
  refine ⟨by norm_num, by norm_num, by rw [scarfIEnergy_zero]; norm_num, hnorm0,
    fun n u hu ↦ schrodingerOp_scarfIWave (7 / 2) (3 / 2) n hu, fun n ↦ ?_⟩
  simpa using integral_scarfIWave_mul_Ioo (A := 7 / 2) (B := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) n n

end Papers.arxiv_2309_11364
