module

public import PaperLib.NumericalAnalysis.Approximation.ModifiedBernstein.Galerkin
public import Papers.arxiv_2307_04581.Model

/-!
# Semi-Discrete Galerkin ODE System and Initial Projection for Coupled Reaction-Diffusion PDEs

Formalizes the spatial modified Bernstein Galerkin discretization of the coupled one-dimensional
reaction-diffusion system from Section 2 of Hazrat Ali, Nilormy Gupta Trisha, and Md. Shafiqul
Islam, *Galerkin-Bernstein Approximations of the System of Time Dependent Nonlinear Parabolic
PDEs* (`arXiv:2307.04581`).

Constructs the Galerkin mass matrices, raw and boundary-reduced stiffness matrices (with positive
definiteness under positive diffusivity and nonnegative reaction parameters), nonlinear reaction
matrices, and load vectors; proves the equivalence between the weak residual equations and the
semi-discrete ODE system for general decomposable reaction terms and for the Gray-Scott
nonlinearity; characterizes the class of nonlinearities admitting the second-equation splitting;
proves unique existence of the Galerkin $L^2$ initial-condition projection; and records formal
counterexamples for the paper's second-equation splitting and index-1 summation slips.

## Main declarations

- Matrices and load vectors: `Papers.arxiv_2307_04581.massMatrix`,
  `Papers.arxiv_2307_04581.stiffnessOneRaw`, `Papers.arxiv_2307_04581.stiffnessOne`,
  `Papers.arxiv_2307_04581.stiffnessOneRaw_eq_stiffnessOne`,
  `Papers.arxiv_2307_04581.stiffnessTwoRaw`, `Papers.arxiv_2307_04581.stiffnessTwo`,
  `Papers.arxiv_2307_04581.stiffnessTwoRaw_eq_stiffnessTwo`,
  `Papers.arxiv_2307_04581.posDef_stiffnessOne`,
  `Papers.arxiv_2307_04581.posDef_stiffnessTwo`,
  `Papers.arxiv_2307_04581.nonlinearMatOne`, `Papers.arxiv_2307_04581.loadVecOne`,
  `Papers.arxiv_2307_04581.nonlinearMatTwo`, `Papers.arxiv_2307_04581.loadVecTwo`.
- Gray-Scott splitting and semi-discrete ODE equivalence:
  `Papers.arxiv_2307_04581.grayScottGamma`, `Papers.arxiv_2307_04581.grayScottOmega`,
  `Papers.arxiv_2307_04581.grayScottPi`, `Papers.arxiv_2307_04581.grayScottPhi`,
  `Papers.arxiv_2307_04581.grayScott_decomp_one`,
  `Papers.arxiv_2307_04581.grayScott_decomp_two`,
  `Papers.arxiv_2307_04581.integral_residualOne_trialApprox_eq_iff_ode`,
  `Papers.arxiv_2307_04581.integral_residualTwo_trialApprox_eq_iff_ode`,
  `Papers.arxiv_2307_04581.integral_residuals_grayScott_iff_ode`.
- Splitting characterization and counterexamples:
  `Papers.arxiv_2307_04581.exists_pi_phi_iff_affine_fst`,
  `Papers.arxiv_2307_04581.not_exists_pi_phi_sq_mul`,
  `Papers.arxiv_2307_04581.not_exists_pi_phi_sq`.
- Initial projection and index-1 counterexample:
  `Papers.arxiv_2307_04581.initLoadVec`,
  `Papers.arxiv_2307_04581.initProjection_iff_integral`,
  `Papers.arxiv_2307_04581.existsUnique_initProjection`,
  `Papers.arxiv_2307_04581.exists_initData_not_span_from_one`.

## Source correspondence

From `main.tex` (Section 2, lines 165-264):
- `eq:31.7`, `eq:61.1`, `eq:3.9`: `massMatrix`, `stiffnessOneRaw`, `stiffnessOne`,
  `stiffnessOneRaw_eq_stiffnessOne`, `posDef_stiffnessOne`, `nonlinearMatOne`, `loadVecOne`, and
  `integral_residualOne_trialApprox_eq_iff_ode`.
- `eq:3.12`, `eq:3.13`, `eq:3.14`: `stiffnessTwoRaw`, `stiffnessTwo`,
  `stiffnessTwoRaw_eq_stiffnessTwo`, `posDef_stiffnessTwo`, `nonlinearMatTwo`, `loadVecTwo`, and
  `integral_residualTwo_trialApprox_eq_iff_ode`.
- Gray-Scott specialization (`eq:4.5`): `grayScottGamma`, `grayScottOmega`, `grayScottPi`,
  `grayScottPhi`, `grayScott_decomp_one`, `grayScott_decomp_two`, and
  `integral_residuals_grayScott_iff_ode`.
- `eq:3.17`, `eq:3.18`: `initLoadVec`, `initProjection_iff_integral`,
  `existsUnique_initProjection`, and `exists_initData_not_span_from_one`.

## Formalization Notes

- Line 211 (`eq:3.12`) assumes a decomposition
  $f(\theta_0 + u, \gamma_0 + v) = \Pi(\theta_0, \gamma_0, v) + u\,\Phi(\gamma_0, v)$, which
  holds identically iff $f(M, N) = a(N) + M\,b(N)$ is affine in $M$
  (`exists_pi_phi_iff_affine_fst`). It fails for $f(M, N) = M^2 N$ in Test Problem 1
  (`not_exists_pi_phi_sq_mul`) and $f(M, N) = M^2$ (`not_exists_pi_phi_sq`).
- Line 205 (`eq:3.12`) and line 253 (`eq:3.17`) start a trial sum at $j = 1$ instead of $j = 0$;
  dropping $j = 0$ leaves $n$ coefficients for $n + 1$ projection equations and fails to match
  valid boundary-satisfying initial data (`exists_initData_not_span_from_one`).
- Lines 191 and 233 state that the mass and stiffness matrices are $n \times n$ and the load
  vectors are $n \times 1$, whereas indexing over $0 \le i, j \le n$ gives dimensions
  $(n + 1) \times (n + 1)$ and $(n + 1) \times 1$ (`Fin (m + 1)`).
-/

@[expose] public section

namespace Papers.arxiv_2307_04581

open PaperLib.NumericalAnalysis
open scoped Matrix

section MatricesAndVectors

/-- Galerkin $L^2([a, b])$ mass matrix with $(i, j)$ entry
$\int_a^b B_{j, m}(x)\,B_{i, m}(x)\,\mathrm{d}x$. -/
noncomputable def massMatrix (a b : ℝ) (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  modifiedBernsteinGram a b m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.massMatrix`. -/
lemma massMatrix_def (a b : ℝ) (m : ℕ) :
    massMatrix a b m = modifiedBernsteinGram a b m := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.massMatrix`. -/
@[simp, grind =]
theorem massMatrix_apply (a b : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    massMatrix a b m i j =
      ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
  rw [massMatrix_def, modifiedBernsteinGram_apply]
  simp_rw [mul_comm]

/-- Raw first-equation Galerkin stiffness matrix before cancelling the boundary bracket
$\varepsilon_1 [B'_{j, m} B_{i, m}]_a^b$. -/
noncomputable def stiffnessOneRaw (a b ε₁ p : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    (∫ x in a..b,
        ε₁ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
      (∫ x in a..b, p * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
      ε₁ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
        deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stiffnessOneRaw`. -/
lemma stiffnessOneRaw_def (a b ε₁ p : ℝ) (m : ℕ) :
    stiffnessOneRaw a b ε₁ p m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        (∫ x in a..b,
            ε₁ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
          (∫ x in a..b, p * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
          ε₁ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
            deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a) := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.stiffnessOneRaw`. -/
theorem stiffnessOneRaw_apply (a b ε₁ p : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stiffnessOneRaw a b ε₁ p m i j =
      (∫ x in a..b,
          ε₁ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
        (∫ x in a..b, p * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
        ε₁ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
          deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a) := rfl

/-- Reduced first-equation Galerkin stiffness matrix $\varepsilon_1 S + p C$. -/
noncomputable def stiffnessOne (a b ε₁ p : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  ε₁ • modifiedBernsteinStiffness a b m + p • modifiedBernsteinGram a b m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stiffnessOne`. -/
lemma stiffnessOne_def (a b ε₁ p : ℝ) (m : ℕ) :
    stiffnessOne a b ε₁ p m =
      ε₁ • modifiedBernsteinStiffness a b m + p • modifiedBernsteinGram a b m := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.stiffnessOne`. -/
theorem stiffnessOne_apply (a b ε₁ p : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stiffnessOne a b ε₁ p m i j =
      ε₁ * modifiedBernsteinStiffness a b m i j + p * modifiedBernsteinGram a b m i j := rfl

private lemma stiffness_raw_entry_eq_reduced (a b ε r : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    (∫ x in a..b,
        ε * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
      (∫ x in a..b, r * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
      ε * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
        deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a) =
      ε * modifiedBernsteinStiffness a b m i j + r * modifiedBernsteinGram a b m i j := by
  simp only [modifiedBernstein_left, modifiedBernstein_right, mul_zero, sub_self, sub_zero,
    modifiedBernsteinStiffness_apply, modifiedBernsteinGram_apply]
  have h1 :
      (fun x ↦ ε * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) =
        fun x ↦ ε * (deriv (modifiedBernstein a b m i) x *
          deriv (modifiedBernstein a b m j) x) := by ext x; ring
  have h2 :
      (fun x ↦ r * modifiedBernstein a b m j x * modifiedBernstein a b m i x) =
        fun x ↦ r * (modifiedBernstein a b m i x * modifiedBernstein a b m j x) := by ext x; ring
  rw [h1, h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Cancellation of the boundary term in `stiffnessOneRaw` gives `stiffnessOne`. -/
theorem stiffnessOneRaw_eq_stiffnessOne (a b ε₁ p : ℝ) (m : ℕ) :
    stiffnessOneRaw a b ε₁ p m = stiffnessOne a b ε₁ p m := by
  ext i j
  rw [stiffnessOneRaw_apply, stiffnessOne_apply]
  exact stiffness_raw_entry_eq_reduced a b ε₁ p m i j

/-- Raw second-equation Galerkin stiffness matrix before cancelling the boundary bracket
$\varepsilon_2 [B'_{j, m} B_{i, m}]_a^b$. -/
noncomputable def stiffnessTwoRaw (a b ε₂ p q : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    (∫ x in a..b,
        ε₂ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
      (∫ x in a..b, (p + q) * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
      ε₂ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
        deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stiffnessTwoRaw`. -/
lemma stiffnessTwoRaw_def (a b ε₂ p q : ℝ) (m : ℕ) :
    stiffnessTwoRaw a b ε₂ p q m =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        (∫ x in a..b,
            ε₂ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
          (∫ x in a..b, (p + q) * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
          ε₂ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
            deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a) := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.stiffnessTwoRaw`. -/
theorem stiffnessTwoRaw_apply (a b ε₂ p q : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stiffnessTwoRaw a b ε₂ p q m i j =
      (∫ x in a..b,
          ε₂ * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
        (∫ x in a..b, (p + q) * modifiedBernstein a b m j x * modifiedBernstein a b m i x) -
        ε₂ * (deriv (modifiedBernstein a b m j) b * modifiedBernstein a b m i b -
          deriv (modifiedBernstein a b m j) a * modifiedBernstein a b m i a) := rfl

/-- Reduced second-equation Galerkin stiffness matrix $\varepsilon_2 S + (p + q) C$. -/
noncomputable def stiffnessTwo (a b ε₂ p q : ℝ) (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  ε₂ • modifiedBernsteinStiffness a b m + (p + q) • modifiedBernsteinGram a b m

/-- Definitional unfolding of `Papers.arxiv_2307_04581.stiffnessTwo`. -/
lemma stiffnessTwo_def (a b ε₂ p q : ℝ) (m : ℕ) :
    stiffnessTwo a b ε₂ p q m =
      ε₂ • modifiedBernsteinStiffness a b m + (p + q) • modifiedBernsteinGram a b m := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.stiffnessTwo`. -/
theorem stiffnessTwo_apply (a b ε₂ p q : ℝ) (m : ℕ) (i j : Fin (m + 1)) :
    stiffnessTwo a b ε₂ p q m i j =
      ε₂ * modifiedBernsteinStiffness a b m i j + (p + q) * modifiedBernsteinGram a b m i j := rfl

/-- Cancellation of the boundary term in `stiffnessTwoRaw` gives `stiffnessTwo`. -/
theorem stiffnessTwoRaw_eq_stiffnessTwo (a b ε₂ p q : ℝ) (m : ℕ) :
    stiffnessTwoRaw a b ε₂ p q m = stiffnessTwo a b ε₂ p q m := by
  ext i j
  rw [stiffnessTwoRaw_apply, stiffnessTwo_apply]
  exact stiffness_raw_entry_eq_reduced a b ε₂ (p + q) m i j

/-- Positive definiteness of `stiffnessOne a b ε₁ p m` for $a < b$, $\varepsilon_1 > 0$, and
$p \ge 0$. -/
theorem posDef_stiffnessOne {a b ε₁ p : ℝ} (hab : a < b) (m : ℕ) (hε : 0 < ε₁) (hp : 0 ≤ p) :
    (stiffnessOne a b ε₁ p m).PosDef := by
  rw [stiffnessOne_def]
  exact posDef_smul_stiffness_add_smul_gram hab m hε hp

/-- Positive definiteness of `stiffnessTwo a b ε₂ p q m` for $a < b$, $\varepsilon_2 > 0$, and
$p + q \ge 0$. -/
theorem posDef_stiffnessTwo {a b ε₂ p q : ℝ} (hab : a < b) (m : ℕ) (hε : 0 < ε₂)
    (hpq : 0 ≤ p + q) : (stiffnessTwo a b ε₂ p q m).PosDef := by
  rw [stiffnessTwo_def]
  exact posDef_smul_stiffness_add_smul_gram hab m hε hpq

/-- First-equation nonlinear coupling matrix with $(i, j)$ entry
$\int_a^b \Omega(\theta_0, \gamma_0, \sum_k c_k B_{k, m}(x), \sum_l d_l B_{l, m}(x))\,
B_{j, m}(x)\,B_{i, m}(x)\,\mathrm{d}x$. -/
noncomputable def nonlinearMatOne (a b θ₀ γ₀ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    ∫ x in a..b,
      Ω θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
          (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
        modifiedBernstein a b m j x * modifiedBernstein a b m i x

/-- Definitional unfolding of `Papers.arxiv_2307_04581.nonlinearMatOne`. -/
lemma nonlinearMatOne_def (a b θ₀ γ₀ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) :
    nonlinearMatOne a b θ₀ γ₀ Ω m c d =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        ∫ x in a..b,
          Ω θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
              (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m j x * modifiedBernstein a b m i x := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.nonlinearMatOne`. -/
@[simp, grind =]
theorem nonlinearMatOne_apply (a b θ₀ γ₀ : ℝ) (Ω : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) (i j : Fin (m + 1)) :
    nonlinearMatOne a b θ₀ γ₀ Ω m c d i j =
      ∫ x in a..b,
        Ω θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
            (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
          modifiedBernstein a b m j x * modifiedBernstein a b m i x := rfl

/-- First-equation Galerkin load vector with $i$-th entry
$-\int_a^b \Gamma(\theta_0, \gamma_0, \sum_k c_k B_{k, m}, \sum_l d_l B_{l, m})\,B_{i, m}
+ \int_a^b p\,B_{i, m} - \int_a^b p\,\theta_0\,B_{i, m}$. -/
noncomputable def loadVecOne (a b p θ₀ γ₀ : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  -(∫ x in a..b,
      Γ θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
          (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
        modifiedBernstein a b m i x) +
    (∫ x in a..b, p * modifiedBernstein a b m i x) -
    (∫ x in a..b, p * θ₀ * modifiedBernstein a b m i x)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.loadVecOne`. -/
lemma loadVecOne_def (a b p θ₀ γ₀ : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) :
    loadVecOne a b p θ₀ γ₀ Γ m c d = fun i : Fin (m + 1) ↦
      -(∫ x in a..b,
          Γ θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
              (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m i x) +
        (∫ x in a..b, p * modifiedBernstein a b m i x) -
        (∫ x in a..b, p * θ₀ * modifiedBernstein a b m i x) := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.loadVecOne`. -/
@[simp, grind =]
theorem loadVecOne_apply (a b p θ₀ γ₀ : ℝ) (Γ : ℝ → ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (c d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    loadVecOne a b p θ₀ γ₀ Γ m c d i =
      -(∫ x in a..b,
          Γ θ₀ γ₀ (∑ k : Fin (m + 1), c k * modifiedBernstein a b m k x)
              (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m i x) +
        (∫ x in a..b, p * modifiedBernstein a b m i x) -
        (∫ x in a..b, p * θ₀ * modifiedBernstein a b m i x) := rfl

/-- Second-equation nonlinear coupling matrix with $(i, j)$ entry
$-\int_a^b \Phi(\gamma_0, \sum_l d_l B_{l, m}(x))\,B_{j, m}(x)\,B_{i, m}(x)\,\mathrm{d}x$. -/
noncomputable def nonlinearMatTwo (a b γ₀ : ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ)
    (d : Fin (m + 1) → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun (i j : Fin (m + 1)) ↦
    -(∫ x in a..b,
        Φ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
          modifiedBernstein a b m j x * modifiedBernstein a b m i x)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.nonlinearMatTwo`. -/
lemma nonlinearMatTwo_def (a b γ₀ : ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (d : Fin (m + 1) → ℝ) :
    nonlinearMatTwo a b γ₀ Φ m d =
      Matrix.of fun (i j : Fin (m + 1)) ↦
        -(∫ x in a..b,
            Φ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
              modifiedBernstein a b m j x * modifiedBernstein a b m i x) := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.nonlinearMatTwo`. -/
@[simp, grind =]
theorem nonlinearMatTwo_apply (a b γ₀ : ℝ) (Φ : ℝ → ℝ → ℝ) (m : ℕ) (d : Fin (m + 1) → ℝ)
    (i j : Fin (m + 1)) :
    nonlinearMatTwo a b γ₀ Φ m d i j =
      -(∫ x in a..b,
          Φ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m j x * modifiedBernstein a b m i x) := rfl

/-- Second-equation Galerkin load vector with $i$-th entry
$\int_a^b \Pi(\theta_0, \gamma_0, \sum_l d_l B_{l, m})\,B_{i, m}
- \int_a^b (p + q)\,\gamma_0\,B_{i, m}$. -/
noncomputable def loadVecTwo (a b p q θ₀ γ₀ : ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  (∫ x in a..b,
      «Π» θ₀ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
        modifiedBernstein a b m i x) -
    (∫ x in a..b, (p + q) * γ₀ * modifiedBernstein a b m i x)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.loadVecTwo`. -/
lemma loadVecTwo_def (a b p q θ₀ γ₀ : ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (d : Fin (m + 1) → ℝ) :
    loadVecTwo a b p q θ₀ γ₀ «Π» m d = fun i : Fin (m + 1) ↦
      (∫ x in a..b,
          «Π» θ₀ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m i x) -
        (∫ x in a..b, (p + q) * γ₀ * modifiedBernstein a b m i x) := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.loadVecTwo`. -/
@[simp, grind =]
theorem loadVecTwo_apply (a b p q θ₀ γ₀ : ℝ) («Π» : ℝ → ℝ → ℝ → ℝ) (m : ℕ)
    (d : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    loadVecTwo a b p q θ₀ γ₀ «Π» m d i =
      (∫ x in a..b,
          «Π» θ₀ γ₀ (∑ l : Fin (m + 1), d l * modifiedBernstein a b m l x) *
            modifiedBernstein a b m i x) -
        (∫ x in a..b, (p + q) * γ₀ * modifiedBernstein a b m i x) := rfl

end MatricesAndVectors

section GrayScottAndODE

/-- First-equation forcing part $(\theta_0 + u)\,\gamma_0^2$ in the Gray-Scott reaction splitting.
-/
def grayScottGamma (θ₀ γ₀ u _v : ℝ) : ℝ := (θ₀ + u) * γ₀ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2307_04581.grayScottGamma`. -/
lemma grayScottGamma_def : grayScottGamma = fun θ₀ γ₀ u _v ↦ (θ₀ + u) * γ₀ ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_2307_04581.grayScottGamma`. -/
@[simp, grind =]
theorem grayScottGamma_apply (θ₀ γ₀ u v : ℝ) :
    grayScottGamma θ₀ γ₀ u v = (θ₀ + u) * γ₀ ^ 2 := rfl

/-- First-equation linear-in-$v$ multiplier $(\theta_0 + u)\,(2\gamma_0 + v)$ in the Gray-Scott
reaction splitting. -/
def grayScottOmega (θ₀ γ₀ u v : ℝ) : ℝ := (θ₀ + u) * (2 * γ₀ + v)

/-- Definitional unfolding of `Papers.arxiv_2307_04581.grayScottOmega`. -/
lemma grayScottOmega_def : grayScottOmega = fun θ₀ γ₀ u v ↦ (θ₀ + u) * (2 * γ₀ + v) := rfl

/-- Evaluation formula for `Papers.arxiv_2307_04581.grayScottOmega`. -/
@[simp, grind =]
theorem grayScottOmega_apply (θ₀ γ₀ u v : ℝ) :
    grayScottOmega θ₀ γ₀ u v = (θ₀ + u) * (2 * γ₀ + v) := rfl

/-- Second-equation forcing part $\theta_0\,(\gamma_0 + v)^2$ in the Gray-Scott reaction
splitting. -/
def grayScottPi (θ₀ γ₀ v : ℝ) : ℝ := θ₀ * (γ₀ + v) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2307_04581.grayScottPi`. -/
lemma grayScottPi_def : grayScottPi = fun θ₀ γ₀ v ↦ θ₀ * (γ₀ + v) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_2307_04581.grayScottPi`. -/
@[simp, grind =]
theorem grayScottPi_apply (θ₀ γ₀ v : ℝ) : grayScottPi θ₀ γ₀ v = θ₀ * (γ₀ + v) ^ 2 := rfl

/-- Second-equation linear-in-$u$ multiplier $(\gamma_0 + v)^2$ in the Gray-Scott reaction
splitting. -/
def grayScottPhi (γ₀ v : ℝ) : ℝ := (γ₀ + v) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2307_04581.grayScottPhi`. -/
lemma grayScottPhi_def : grayScottPhi = fun γ₀ v ↦ (γ₀ + v) ^ 2 := rfl

/-- Evaluation formula for `Papers.arxiv_2307_04581.grayScottPhi`. -/
@[simp, grind =]
theorem grayScottPhi_apply (γ₀ v : ℝ) : grayScottPhi γ₀ v = (γ₀ + v) ^ 2 := rfl

/-- Exact Gray-Scott nonlinear decomposition along $v$ for the first reaction-diffusion equation.
-/
theorem grayScott_decomp_one (θ₀ γ₀ u v : ℝ) :
    (θ₀ + u) * (γ₀ + v) ^ 2 = grayScottGamma θ₀ γ₀ u v + v * grayScottOmega θ₀ γ₀ u v := by
  simp only [grayScottGamma_apply, grayScottOmega_apply]
  ring

/-- Exact Gray-Scott nonlinear decomposition along $u$ for the second reaction-diffusion equation.
-/
theorem grayScott_decomp_two (θ₀ γ₀ u v : ℝ) :
    (θ₀ + u) * (γ₀ + v) ^ 2 = grayScottPi θ₀ γ₀ v + u * grayScottPhi γ₀ v := by
  simp only [grayScottPi_apply, grayScottPhi_apply]
  ring

private lemma sum_stiffness_mul_eq (a b ε r : ℝ) (m : ℕ) (w : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    (∑ j : Fin (m + 1),
        (ε * modifiedBernsteinStiffness a b m i j + r * modifiedBernsteinGram a b m i j) *
          w j) =
      (∑ j : Fin (m + 1),
          w j * ∫ x in a..b,
            ε * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) +
        ∑ j : Fin (m + 1),
          w j * ∫ x in a..b,
            r * modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
  simp only [modifiedBernsteinStiffness_apply, modifiedBernsteinGram_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he1 :
      (fun x ↦ ε * deriv (modifiedBernstein a b m j) x * deriv (modifiedBernstein a b m i) x) =
        fun x ↦ ε * (deriv (modifiedBernstein a b m i) x *
          deriv (modifiedBernstein a b m j) x) := by ext x; ring
  have he2 :
      (fun x ↦ r * modifiedBernstein a b m j x * modifiedBernstein a b m i x) =
        fun x ↦ r * (modifiedBernstein a b m i x * modifiedBernstein a b m j x) := by ext x; ring
  rw [he1, he2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma integral_trialApprox_nonlinear_split {θ₀ γ₀ a b : ℝ} {f : ℝ → ℝ → ℝ}
    {g₁ g₂ : ℝ → ℝ} {m : ℕ} {c d : Fin (m + 1) → ℝ → ℝ} {w : Fin (m + 1) → ℝ}
    {t : ℝ} (hab : a ≤ b) (i : Fin (m + 1))
    (hdecomp : ∀ x ∈ Set.Icc a b,
      f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t) =
        g₁ x + (∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x) * g₂ x)
    (hg₁ : ContinuousOn g₁ (Set.Icc a b)) (hg₂ : ContinuousOn g₂ (Set.Icc a b)) :
    (∫ x in a..b,
        f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t) *
          modifiedBernstein a b m i x) =
      (∫ x in a..b, g₁ x * modifiedBernstein a b m i x) +
        ∑ j : Fin (m + 1), w j *
          ∫ x in a..b, g₂ x * modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
  have hBi_cont : ContinuousOn (modifiedBernstein a b m i) (Set.Icc a b) :=
    continuousOn_modifiedBernstein a b m i (Set.Icc a b)
  have hw_cont : ContinuousOn (fun x ↦ ∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x)
      (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_const.mul (continuousOn_modifiedBernstein a b m j (Set.Icc a b))
  have hg₁_int : IntervalIntegrable (fun x ↦ g₁ x * modifiedBernstein a b m i x)
      MeasureTheory.volume a b :=
    (hg₁.mul hBi_cont).intervalIntegrable_of_Icc hab
  have hg₂_int : IntervalIntegrable
      (fun x ↦ (∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x) * g₂ x *
        modifiedBernstein a b m i x) MeasureTheory.volume a b :=
    ((hw_cont.mul hg₂).mul hBi_cont).intervalIntegrable_of_Icc hab
  have hcongr :
      (∫ x in a..b,
          f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t) *
            modifiedBernstein a b m i x) =
        ∫ x in a..b,
          (g₁ x * modifiedBernstein a b m i x +
            (∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x) * g₂ x *
              modifiedBernstein a b m i x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hdecomp x (Set.uIcc_of_le hab ▸ hx)]
    ring
  have hsum_int :
      (∫ x in a..b,
          (∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x) * g₂ x *
            modifiedBernstein a b m i x) =
        ∑ j : Fin (m + 1), w j *
          ∫ x in a..b, g₂ x * modifiedBernstein a b m j x * modifiedBernstein a b m i x := by
    have hint_j : ∀ j : Fin (m + 1), IntervalIntegrable
        (fun x ↦ w j * (g₂ x * modifiedBernstein a b m j x * modifiedBernstein a b m i x))
        MeasureTheory.volume a b := fun j ↦
      (continuousOn_const.mul ((hg₂.mul
        (continuousOn_modifiedBernstein a b m j (Set.Icc a b))).mul
          hBi_cont)).intervalIntegrable_of_Icc hab
    have heq_sum :
        (fun x ↦ (∑ j : Fin (m + 1), w j * modifiedBernstein a b m j x) * g₂ x *
            modifiedBernstein a b m i x) =
          fun x ↦ ∑ j : Fin (m + 1),
            w j * (g₂ x * modifiedBernstein a b m j x * modifiedBernstein a b m i x) := by
      ext x
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq_sum, intervalIntegral.integral_finsetSum fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact intervalIntegral.integral_const_mul (w j) _
  rw [hcongr, intervalIntegral.integral_add hg₁_int hg₂_int, hsum_int]

/-- Equivalence between vanishing Galerkin weighted residuals for `residualOne` on `trialApprox`
and the semi-discrete matrix ODE `C₁ c' + K₁ c + K₂ d = F₁` under a decomposable nonlinearity
$f(\theta_0 + u, \gamma_0 + v) =
\Gamma(\theta_0, \gamma_0, u, v) + v\,\Omega(\theta_0, \gamma_0, u, v)$. -/
theorem integral_residualOne_trialApprox_eq_iff_ode {θ₀ γ₀ a b ε₁ p : ℝ} {f : ℝ → ℝ → ℝ}
    {Γ Ω : ℝ → ℝ → ℝ → ℝ → ℝ} {m : ℕ} {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hc : ∀ j, DifferentiableAt ℝ (c j) t)
    (hdecomp : ∀ x ∈ Set.Icc a b,
      f (θ₀ + ∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
          (γ₀ + ∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x) =
        Γ θ₀ γ₀ (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
            (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x) +
          (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x) *
            Ω θ₀ γ₀ (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
              (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x))
    (hΓ : ContinuousOn
      (fun x ↦ Γ θ₀ γ₀ (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
        (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b))
    (hΩ : ContinuousOn
      (fun x ↦ Ω θ₀ γ₀ (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
        (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b)) :
    (∀ i : Fin (m + 1),
        ∫ x in a..b,
          residualOne ε₁ p f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x = 0) ↔
      massMatrix a b m *ᵥ (fun j ↦ deriv (c j) t) +
        stiffnessOne a b ε₁ p m *ᵥ (fun j ↦ c j t) +
        nonlinearMatOne a b θ₀ γ₀ Ω m (fun j ↦ c j t) (fun j ↦ d j t) *ᵥ (fun j ↦ d j t) =
        loadVecOne a b p θ₀ γ₀ Γ m (fun j ↦ c j t) (fun j ↦ d j t) := by
  let uFn : ℝ → ℝ := fun x ↦ ∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x
  let vFn : ℝ → ℝ := fun x ↦ ∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x
  have hv_cont : ContinuousOn vFn (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun l _ ↦
      continuousOn_const.mul (continuousOn_modifiedBernstein a b m l (Set.Icc a b))
  have hf_cont : ContinuousOn
      (fun x ↦ f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t)) (Set.Icc a b) := by
    refine (hΓ.add (hv_cont.mul hΩ)).congr fun x hx ↦ ?_
    simp only [trialApprox_def]
    exact hdecomp x hx
  have hrow : ∀ i : Fin (m + 1),
      ∫ x in a..b,
          residualOne ε₁ p f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x =
        (massMatrix a b m *ᵥ (fun j ↦ deriv (c j) t) +
          stiffnessOne a b ε₁ p m *ᵥ (fun j ↦ c j t) +
          nonlinearMatOne a b θ₀ γ₀ Ω m (fun j ↦ c j t) (fun j ↦ d j t) *ᵥ
            (fun j ↦ d j t)) i -
          loadVecOne a b p θ₀ γ₀ Γ m (fun j ↦ c j t) (fun j ↦ d j t) i := by
    intro i
    rw [integral_residualOne_trialApprox_eq (i : ℕ) hab hc hf_cont]
    have hf_split := integral_trialApprox_nonlinear_split (θ₀ := θ₀) (γ₀ := γ₀) (c := c) (d := d)
      (g₁ := fun x ↦ Γ θ₀ γ₀ (uFn x) (vFn x)) (g₂ := fun x ↦ Ω θ₀ γ₀ (uFn x) (vFn x))
      (w := fun j ↦ d j t) (t := t) hab i
      (fun x hx ↦ by simp only [trialApprox_def]; exact hdecomp x hx) hΓ hΩ
    rw [hf_split]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, massMatrix_apply,
      stiffnessOne_apply, nonlinearMatOne_apply, loadVecOne_apply]
    have hmass :
        (∑ j : Fin (m + 1),
            (∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x) *
              deriv (c j) t) =
          ∑ j : Fin (m + 1),
            deriv (c j) t *
              ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hstiff := sum_stiffness_mul_eq a b ε₁ p m (fun j ↦ c j t) i
    have hnonlin :
        (∑ j : Fin (m + 1),
            (∫ x in a..b, Ω θ₀ γ₀ (uFn x) (vFn x) * modifiedBernstein a b m j x *
              modifiedBernstein a b m i x) * d j t) =
          ∑ j : Fin (m + 1),
            d j t * ∫ x in a..b, Ω θ₀ γ₀ (uFn x) (vFn x) * modifiedBernstein a b m j x *
              modifiedBernstein a b m i x :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    dsimp only [uFn, vFn] at hnonlin ⊢
    rw [hmass, hstiff, hnonlin]
    ring
  simp_rw [hrow, sub_eq_zero, funext_iff]

/-- Equivalence between vanishing Galerkin weighted residuals for `residualTwo` on `trialApprox`
and the semi-discrete matrix ODE `C₂ d' + K₃ c + K₄ d = F₂` under a decomposable nonlinearity
$f(\theta_0 + u, \gamma_0 + v) = \Pi(\theta_0, \gamma_0, v) + u\,\Phi(\gamma_0, v)$. -/
theorem integral_residualTwo_trialApprox_eq_iff_ode {θ₀ γ₀ a b ε₂ p q : ℝ} {f : ℝ → ℝ → ℝ}
    {«Π» : ℝ → ℝ → ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {m : ℕ} {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ}
    (hab : a ≤ b) (hd : ∀ j, DifferentiableAt ℝ (d j) t)
    (hdecomp : ∀ x ∈ Set.Icc a b,
      f (θ₀ + ∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
          (γ₀ + ∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x) =
        «Π» θ₀ γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x) +
          (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x) *
            Φ γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x))
    (hPi : ContinuousOn
      (fun x ↦ «Π» θ₀ γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b))
    (hΦ : ContinuousOn
      (fun x ↦ Φ γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b)) :
    (∀ i : Fin (m + 1),
        ∫ x in a..b,
          residualTwo ε₂ p q f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x = 0) ↔
      massMatrix a b m *ᵥ (fun j ↦ deriv (d j) t) +
        nonlinearMatTwo a b γ₀ Φ m (fun j ↦ d j t) *ᵥ (fun j ↦ c j t) +
        stiffnessTwo a b ε₂ p q m *ᵥ (fun j ↦ d j t) =
        loadVecTwo a b p q θ₀ γ₀ «Π» m (fun j ↦ d j t) := by
  let uFn : ℝ → ℝ := fun x ↦ ∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x
  let vFn : ℝ → ℝ := fun x ↦ ∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x
  have hu_cont : ContinuousOn uFn (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_modifiedBernstein a b m k (Set.Icc a b))
  have hf_cont : ContinuousOn
      (fun x ↦ f (trialApprox θ₀ a b m c x t) (trialApprox γ₀ a b m d x t)) (Set.Icc a b) := by
    refine (hPi.add (hu_cont.mul hΦ)).congr fun x hx ↦ ?_
    simp only [trialApprox_def]
    exact hdecomp x hx
  have hrow : ∀ i : Fin (m + 1),
      ∫ x in a..b,
          residualTwo ε₂ p q f (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x =
        (massMatrix a b m *ᵥ (fun j ↦ deriv (d j) t) +
          nonlinearMatTwo a b γ₀ Φ m (fun j ↦ d j t) *ᵥ (fun j ↦ c j t) +
          stiffnessTwo a b ε₂ p q m *ᵥ (fun j ↦ d j t)) i -
          loadVecTwo a b p q θ₀ γ₀ «Π» m (fun j ↦ d j t) i := by
    intro i
    rw [integral_residualTwo_trialApprox_eq (i : ℕ) hab hd hf_cont]
    have hf_split := integral_trialApprox_nonlinear_split (θ₀ := θ₀) (γ₀ := γ₀) (c := c) (d := d)
      (g₁ := fun x ↦ «Π» θ₀ γ₀ (vFn x)) (g₂ := fun x ↦ Φ γ₀ (vFn x))
      (w := fun j ↦ c j t) (t := t) hab i
      (fun x hx ↦ by simp only [trialApprox_def]; exact hdecomp x hx) hPi hΦ
    rw [hf_split]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, massMatrix_apply,
      nonlinearMatTwo_apply, stiffnessTwo_apply, loadVecTwo_apply]
    have hmass :
        (∑ j : Fin (m + 1),
            (∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x) *
              deriv (d j) t) =
          ∑ j : Fin (m + 1),
            deriv (d j) t *
              ∫ x in a..b, modifiedBernstein a b m j x * modifiedBernstein a b m i x :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hnonlin :
        (∑ j : Fin (m + 1),
            (-(∫ x in a..b, Φ γ₀ (vFn x) * modifiedBernstein a b m j x *
              modifiedBernstein a b m i x)) * c j t) =
          -(∑ j : Fin (m + 1),
            c j t * ∫ x in a..b, Φ γ₀ (vFn x) * modifiedBernstein a b m j x *
              modifiedBernstein a b m i x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hstiff := sum_stiffness_mul_eq a b ε₂ (p + q) m (fun j ↦ d j t) i
    dsimp only [vFn] at hnonlin ⊢
    rw [hmass, hnonlin, hstiff]
    ring
  simp_rw [hrow, sub_eq_zero, funext_iff]

/-- Equivalence between vanishing Galerkin weighted residuals for the Gray-Scott system
($f(M, N) = M N^2$) and the coupled semi-discrete ODE system. -/
theorem integral_residuals_grayScott_iff_ode {θ₀ γ₀ a b ε₁ ε₂ p q : ℝ} {m : ℕ}
    {c d : Fin (m + 1) → ℝ → ℝ} {t : ℝ} (hab : a ≤ b)
    (hc : ∀ j, DifferentiableAt ℝ (c j) t) (hd : ∀ j, DifferentiableAt ℝ (d j) t) :
    ((∀ i : Fin (m + 1),
        ∫ x in a..b,
          residualOne ε₁ p (fun M N ↦ M * N ^ 2)
              (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x = 0) ∧
      (∀ i : Fin (m + 1),
        ∫ x in a..b,
          residualTwo ε₂ p q (fun M N ↦ M * N ^ 2)
              (trialApprox θ₀ a b m c) (trialApprox γ₀ a b m d) x t *
            modifiedBernstein a b m i x = 0)) ↔
      (massMatrix a b m *ᵥ (fun j ↦ deriv (c j) t) +
          stiffnessOne a b ε₁ p m *ᵥ (fun j ↦ c j t) +
          nonlinearMatOne a b θ₀ γ₀ grayScottOmega m (fun j ↦ c j t) (fun j ↦ d j t) *ᵥ
            (fun j ↦ d j t) =
          loadVecOne a b p θ₀ γ₀ grayScottGamma m (fun j ↦ c j t) (fun j ↦ d j t) ∧
        massMatrix a b m *ᵥ (fun j ↦ deriv (d j) t) +
          nonlinearMatTwo a b γ₀ grayScottPhi m (fun j ↦ d j t) *ᵥ (fun j ↦ c j t) +
          stiffnessTwo a b ε₂ p q m *ᵥ (fun j ↦ d j t) =
          loadVecTwo a b p q θ₀ γ₀ grayScottPi m (fun j ↦ d j t)) := by
  have hu : ContinuousOn (fun x ↦ ∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
      (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun k _ ↦
      continuousOn_const.mul (continuousOn_modifiedBernstein a b m k (Set.Icc a b))
  have hv : ContinuousOn (fun x ↦ ∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)
      (Set.Icc a b) :=
    continuousOn_finsetSum Finset.univ fun l _ ↦
      continuousOn_const.mul (continuousOn_modifiedBernstein a b m l (Set.Icc a b))
  have hΓ : ContinuousOn
      (fun x ↦ grayScottGamma θ₀ γ₀
        (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
        (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b) := by
    simp only [grayScottGamma_apply]
    exact (continuousOn_const.add hu).mul continuousOn_const
  have hΩ : ContinuousOn
      (fun x ↦ grayScottOmega θ₀ γ₀
        (∑ k : Fin (m + 1), c k t * modifiedBernstein a b m k x)
        (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x)) (Set.Icc a b) := by
    simp only [grayScottOmega_apply]
    exact (continuousOn_const.add hu).mul (continuousOn_const.add hv)
  have hPi : ContinuousOn
      (fun x ↦ grayScottPi θ₀ γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x))
      (Set.Icc a b) := by
    simp only [grayScottPi_apply]
    exact continuousOn_const.mul ((continuousOn_const.add hv).pow 2)
  have hΦ : ContinuousOn
      (fun x ↦ grayScottPhi γ₀ (∑ l : Fin (m + 1), d l t * modifiedBernstein a b m l x))
      (Set.Icc a b) := by
    simp only [grayScottPhi_apply]
    exact (continuousOn_const.add hv).pow 2
  refine and_congr ?_ ?_
  · exact integral_residualOne_trialApprox_eq_iff_ode hab hc
      (fun x _ ↦ grayScott_decomp_one θ₀ γ₀ _ _) hΓ hΩ
  · exact integral_residualTwo_trialApprox_eq_iff_ode hab hd
      (fun x _ ↦ grayScott_decomp_two θ₀ γ₀ _ _) hPi hΦ

end GrayScottAndODE

section SplittingCharacterization

/-- Sharp characterization of the second-equation reaction splitting: a function $f(M, N)$
admits a decomposition
$f(\theta_0 + u, \gamma_0 + v) = \Pi(\theta_0, \gamma_0, v) + u\,\Phi(\gamma_0, v)$
for all $\theta_0, \gamma_0, u, v \in \mathbb{R}$ iff $f$ is affine in its first argument,
$f(M, N) = a(N) + M\,b(N)$. -/
theorem exists_pi_phi_iff_affine_fst (f : ℝ → ℝ → ℝ) :
    (∃ («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
        ∀ θ₀ γ₀ u v, f (θ₀ + u) (γ₀ + v) = «Π» θ₀ γ₀ v + u * Φ γ₀ v) ↔
      (∃ a b : ℝ → ℝ, ∀ M N, f M N = a N + M * b N) := by
  constructor
  · rintro ⟨«Π», Φ, h⟩
    refine ⟨fun N ↦ «Π» 0 0 N, fun N ↦ Φ 0 N, fun M N ↦ ?_⟩
    simpa only [zero_add] using h 0 0 M N
  · rintro ⟨a, b, h⟩
    refine ⟨fun θ₀ γ₀ v ↦ a (γ₀ + v) + θ₀ * b (γ₀ + v), fun γ₀ v ↦ b (γ₀ + v),
      fun θ₀ γ₀ u v ↦ ?_⟩
    rw [h]
    ring

/-- Counterexample showing that $f(M, N) = M^2 N$ does not admit the global splitting
$\Pi(\theta_0, \gamma_0, v) + u\,\Phi(\gamma_0, v)$. -/
theorem not_exists_pi_phi_sq_mul :
    ¬ ∃ («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
      ∀ θ₀ γ₀ u v, (θ₀ + u) ^ 2 * (γ₀ + v) = «Π» θ₀ γ₀ v + u * Φ γ₀ v := by
  rintro ⟨«Π», Φ, h⟩
  have h0 := h 0 1 0 0
  have h1 := h 0 1 1 0
  have h2 := h 0 1 2 0
  norm_num at h0 h1 h2
  linarith

/-- Counterexample showing that $f(M, N) = M^2$ does not admit the global splitting
$\Pi(\theta_0, \gamma_0, v) + u\,\Phi(\gamma_0, v)$. -/
theorem not_exists_pi_phi_sq :
    ¬ ∃ («Π» : ℝ → ℝ → ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
      ∀ θ₀ γ₀ u v, (θ₀ + u) ^ 2 = «Π» θ₀ γ₀ v + u * Φ γ₀ v := by
  rintro ⟨«Π», Φ, h⟩
  have h0 := h 0 0 0 0
  have h1 := h 0 0 1 0
  have h2 := h 0 0 2 0
  norm_num at h0 h1 h2
  linarith

end SplittingCharacterization

section InitialProjection

/-- Galerkin initial-condition right-hand side vector with $i$-th entry
$\int_a^b M_0(x)\,B_{i, m}(x)\,\mathrm{d}x - \int_a^b \theta_0\,B_{i, m}(x)\,\mathrm{d}x$. -/
noncomputable def initLoadVec (a b θ₀ : ℝ) (M₀ : ℝ → ℝ) (m : ℕ) : Fin (m + 1) → ℝ :=
  modifiedBernsteinInitRHS a b m θ₀ M₀

/-- Definitional unfolding of `Papers.arxiv_2307_04581.initLoadVec`. -/
lemma initLoadVec_def (a b θ₀ : ℝ) (M₀ : ℝ → ℝ) (m : ℕ) :
    initLoadVec a b θ₀ M₀ m = modifiedBernsteinInitRHS a b m θ₀ M₀ := rfl

/-- Entry formula for `Papers.arxiv_2307_04581.initLoadVec`. -/
@[simp, grind =]
theorem initLoadVec_apply (a b θ₀ : ℝ) (M₀ : ℝ → ℝ) (m : ℕ) (i : Fin (m + 1)) :
    initLoadVec a b θ₀ M₀ m i =
      (∫ x in a..b, M₀ x * modifiedBernstein a b m i x) -
        ∫ x in a..b, θ₀ * modifiedBernstein a b m i x := by
  rw [initLoadVec_def, modifiedBernsteinInitRHS_apply]

/-- Equivalence between the linear initial-projection equation
`massMatrix a b m *ᵥ c₀ = initLoadVec a b θ₀ M₀ m` and Galerkin orthogonality against every
modified Bernstein test function. -/
theorem initProjection_iff_integral (a b θ₀ : ℝ) (M₀ : ℝ → ℝ) (m : ℕ) (c₀ : Fin (m + 1) → ℝ) :
    massMatrix a b m *ᵥ c₀ = initLoadVec a b θ₀ M₀ m ↔
      ∀ i : Fin (m + 1),
        ∫ x in a..b,
            (θ₀ + ∑ j : Fin (m + 1), c₀ j * modifiedBernstein a b m j x) *
              modifiedBernstein a b m i x =
          ∫ x in a..b, M₀ x * modifiedBernstein a b m i x := by
  rw [massMatrix_def, initLoadVec_def]
  exact modifiedBernstein_galerkinProj_iff_integral a b m θ₀ M₀ c₀

/-- Unique existence of the Galerkin $L^2([a, b])$ initial-condition projection vector for $a < b$
and continuous initial data $M_0$ on $[a, b]$. -/
theorem existsUnique_initProjection {a b : ℝ} (hab : a < b) (θ₀ : ℝ) {M₀ : ℝ → ℝ}
    (hM₀ : ContinuousOn M₀ (Set.Icc a b)) (m : ℕ) :
    ∃! c₀ : Fin (m + 1) → ℝ,
      massMatrix a b m *ᵥ c₀ = initLoadVec a b θ₀ M₀ m ∧
        MeasureTheory.IsL2LeastSquaresCoeff a b (fun x ↦ M₀ x - θ₀)
          (fun j : Fin (m + 1) ↦ modifiedBernstein a b m j) c₀ := by
  rw [massMatrix_def, initLoadVec_def]
  exact existsUnique_modifiedBernstein_galerkinProj hab hM₀ θ₀ m

/-- Counterexample on $[-1, 1]$ with $m = 1$ showing that dropping the $j = 0$ basis function in
the initial trial expansion fails to capture valid smooth Dirichlet initial data $M_0$ satisfying
$M_0(-1) = M_0(1) = \theta_0$. -/
theorem exists_initData_not_span_from_one (θ₀ : ℝ) :
    ∃ M₀ : ℝ → ℝ,
      ContDiff ℝ ⊤ M₀ ∧
        M₀ (-1) = θ₀ ∧
        M₀ 1 = θ₀ ∧
        (¬ ∃ c₁ : ℝ, ∀ i : Fin 2,
          ∫ x in (-1 : ℝ)..1,
            (θ₀ + c₁ * modifiedBernstein (-1) 1 1 1 x) * modifiedBernstein (-1) 1 1 i x =
              ∫ x in (-1 : ℝ)..1, M₀ x * modifiedBernstein (-1) 1 1 i x) ∧
        (¬ ∃ c₁ : ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          θ₀ + c₁ * modifiedBernstein (-1) 1 1 1 x = M₀ x) := by
  let M₀ : ℝ → ℝ := fun x ↦
    θ₀ + modifiedBernstein (-1) 1 1 0 x + modifiedBernstein (-1) 1 1 1 x
  have hno_proj : ¬ ∃ c₁ : ℝ, ∀ i : Fin 2,
      ∫ x in (-1 : ℝ)..1,
        (θ₀ + c₁ * modifiedBernstein (-1) 1 1 1 x) * modifiedBernstein (-1) 1 1 i x =
          ∫ x in (-1 : ℝ)..1, M₀ x * modifiedBernstein (-1) 1 1 i x := by
    rintro ⟨c₁, hc₁⟩
    have hsol1 : massMatrix (-1) 1 1 *ᵥ ![1, 1] = initLoadVec (-1) 1 θ₀ M₀ 1 := by
      rw [initProjection_iff_integral]
      refine fun i ↦ intervalIntegral.integral_congr fun x _ ↦ ?_
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_one]
      simp only [M₀, Fin.isValue, Fin.val_zero, Fin.succ_zero_eq_one, Fin.val_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, add_assoc]
    have hsol2 : massMatrix (-1) 1 1 *ᵥ ![0, c₁] = initLoadVec (-1) 1 θ₀ M₀ 1 := by
      rw [initProjection_iff_integral]
      intro i
      simpa [Fin.sum_univ_two] using hc₁ i
    have heq : (![0, c₁] : Fin 2 → ℝ) = ![1, 1] :=
      (posDef_modifiedBernsteinGram (by norm_num : (-1 : ℝ) < 1) 1).mulVec_injective
        (by rw [← massMatrix_def, hsol2, hsol1])
    have h0 := congrFun heq 0
    norm_num at h0
  refine ⟨M₀, ?_, ?_, ?_, hno_proj, ?_⟩
  · exact (contDiff_const.add (contDiff_modifiedBernstein (-1) 1 1 0 ⊤)).add
      (contDiff_modifiedBernstein (-1) 1 1 1 ⊤)
  · simp [M₀, modifiedBernstein_left]
  · simp [M₀, modifiedBernstein_right]
  · rintro ⟨c₁, hc₁⟩
    refine hno_proj ⟨c₁, fun i ↦ intervalIntegral.integral_congr fun x hx ↦ ?_⟩
    rw [hc₁ x (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hx)]

end InitialProjection

end Papers.arxiv_2307_04581
