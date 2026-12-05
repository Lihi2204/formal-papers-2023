module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Garbaczewski, M. Żaba, "(Nonequilibrium)
   dynamics of diffusion processes with non-conservative drifts", arXiv:2302.10154 (v5),
   https://arxiv.org/abs/2302.10154, DOI: https://doi.org/10.1007/s10955-024-03276-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_10154.FokkerPlanck
public import Papers.arxiv_2302_10154.VectorCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Euclidean Magnetic Integral Kernel and Probabilistic Obstruction

Formalizes the Euclidean magnetic Hamiltonian, quadratic Lagrangian, Euler-Lagrange classical
trajectories, exact interval-integral action evaluation, Euclidean heat-type integral kernel,
analytic continuation from the quantum magnetic propagator, partial differential equation
verification, and obstruction to a Markovian transition probability density interpretation from
`arXiv:2302.10154v5`. All results are proved under standard Lean axioms.

## Main declarations

- `bareVecPot`, `bareEuclHamiltonian`, `bareEuclHamiltonianAdj`, `bareLagrangian`: uniform-field
  vector potential $\vec{A}(x,y,z) = (-y,x,0)$, bare Euclidean magnetic Hamiltonians
  $H_{\mathrm{Eucl}}$ and $H^*_{\mathrm{Eucl}}$, and quadratic Euclidean Lagrangian.
- `classicalTrajectory`, `classicalTrajectory_eulerLagrange`, `classicalTrajectory_zero`,
  `classicalTrajectory_at_end`: cycloidal classical trajectory solving the Euler-Lagrange
  equations with prescribed endpoints and repaired boundary constants.
- `errata_eq69_c4_sign`: demonstration that the printed formula for $c_4$ in Appendix A.2,
  Eq. (A.17), has a sign discrepancy violating the initial condition $y(0) = x_2$ whenever
  $(y_1 - x_1)\cot t \ne 0$.
- `classicalAction`, `classicalAction_eq_integral`: fundamental theorem of calculus evaluation
  of $\int_0^t \mathcal{L}(\gamma(s), \dot{\gamma}(s))\,ds$.
- `euclMagneticKernel`, `quantMagneticKernel`, `quantMagneticKernel_analytic_continuation`:
  Euclidean magnetic integral kernel and its relation to the quantum magnetic propagator under
  $B = -2i$.
- `euclMagneticKernel_solves_pde`, `errata_remark5_middle_sign`, `zambrini_kernel_fails_pde`:
  verification that $k_{\mathrm{Eucl}}$ satisfies $\partial_t k = -H_{\mathrm{Eucl}} k$,
  identification of the sign inversion in Section 6.3.2, Remark 6, and refutation of the
  phase-free Zambrini kernel.
- `euclMagneticKernel_not_transition_pdf`: proof that $k_{\mathrm{Eucl}}$ takes strictly
  negative values on $(\pi, 2\pi)$ and collapses to $0$ as $t \to \pi^+$ whenever
  $(y_1 - x_1)^2 + (y_2 - x_2)^2 > 0$.

## Source correspondence

- `main.tex` (`arXiv:2302.10154v5`), Section 6.3 (Eqs. (79)–(84), Remark 6) and Appendix A
  (Eqs. (A.6)–(A.21), including Eq. (A.17)).
-/

public section

namespace Papers.arxiv_2302_10154

/-! ### Coordinate Differential Helpers -/

private noncomputable def coordCLM (k : Fin 3) : Vec3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private lemma hasFDerivAt_coord (k : Fin 3) (x : Vec3) :
    HasFDerivAt (fun z : Vec3 ↦ z k) (coordCLM k) x :=
  (coordCLM k).hasFDerivAt

private lemma differentiableAt_coord (k : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun z : Vec3 ↦ z k) x :=
  (hasFDerivAt_coord k x).differentiableAt

private lemma partialDeriv_coord (i k : Fin 3) (x : Vec3) :
    partialDeriv i (fun z : Vec3 ↦ z k) x = if i = k then 1 else 0 := by
  rw [partialDeriv_def, (hasFDerivAt_coord k x).fderiv]
  change (stdBasis i) k = if i = k then 1 else 0
  fin_cases i <;> fin_cases k <;> simp

/-! ### Bare Euclidean Hamiltonians, Vector Potential, and Lagrangian -/

/-- Canonical vector potential $\vec{A}(x, y, z) = (-y, x, 0)$ for a uniform magnetic field along
the third coordinate axis. -/
noncomputable def bareVecPot (x : Vec3) : Vec3 :=
  vec3 (-x 1) (x 0) 0

@[simp]
theorem bareVecPot_apply_zero (x : Vec3) : bareVecPot x 0 = -x 1 := by simp [bareVecPot]

@[simp]
theorem bareVecPot_apply_one (x : Vec3) : bareVecPot x 1 = x 0 := by simp [bareVecPot]

@[simp]
theorem bareVecPot_apply_two (x : Vec3) : bareVecPot x 2 = 0 := by simp [bareVecPot]

private lemma partialDeriv_bareVecPot_zero (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ bareVecPot y 0) x = -(if i = 1 then 1 else 0) := by
  have heq : (fun y ↦ bareVecPot y 0) = (fun y ↦ -y 1) := by ext y; simp
  rw [heq, partialDeriv_neg, partialDeriv_coord]

private lemma partialDeriv_bareVecPot_one (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ bareVecPot y 1) x = if i = 0 then 1 else 0 := by
  have heq : (fun y ↦ bareVecPot y 1) = (fun y ↦ y 0) := by ext y; simp
  rw [heq, partialDeriv_coord]

private lemma partialDeriv_bareVecPot_two (i : Fin 3) (x : Vec3) :
    partialDeriv i (fun y ↦ bareVecPot y 2) x = 0 := by
  have heq : (fun y ↦ bareVecPot y 2) = (fun _ ↦ (0 : ℝ)) := by ext y; simp
  rw [heq, partialDeriv_const]

/-- Solenoidality $\vec{\nabla}\cdot\vec{A} = 0$ for the uniform-field vector potential. -/
theorem div_bareVecPot (x : Vec3) : div bareVecPot x = 0 := by
  rw [div_def, partialDeriv_bareVecPot_zero, partialDeriv_bareVecPot_one,
    partialDeriv_bareVecPot_two]
  simp

/-- Constant magnetic field $\vec{\nabla}\times\vec{A} = (0, 0, 2)$ for $\vec{A} = (-y, x, 0)$. -/
theorem curl_bareVecPot (x : Vec3) : curl bareVecPot x = vec3 0 0 2 := by
  apply vec3_ext
  · rw [curl_apply_zero, vec3_apply_zero, partialDeriv_bareVecPot_two, partialDeriv_bareVecPot_one]
    simp
  · rw [curl_apply_one, vec3_apply_one, partialDeriv_bareVecPot_zero, partialDeriv_bareVecPot_two]
    simp
  · rw [curl_apply_two, vec3_apply_two, partialDeriv_bareVecPot_one, partialDeriv_bareVecPot_zero]
    simp; norm_num

/-- Bare Euclidean magnetic Hamiltonian operator
$H_{\mathrm{Eucl}} f = -\frac{1}{2}(\vec{\nabla} - \vec{A})^2 f =
-\frac{1}{2}\Delta f + \vec{A}\cdot\vec{\nabla} f +
\frac{1}{2}(\vec{\nabla}\cdot\vec{A} - \|\vec{A}\|^2) f$. -/
noncomputable def bareEuclHamiltonian (A : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  -(1 / 2 : ℝ) * laplacian f x + inner ℝ (A x) (grad f x) +
    (1 / 2 : ℝ) * (div A x - ‖A x‖ ^ 2) * f x

/-- Adjoint bare Euclidean magnetic Hamiltonian operator
$H^*_{\mathrm{Eucl}} f = -\frac{1}{2}(\vec{\nabla} + \vec{A})^2 f$, obtained from
$H_{\mathrm{Eucl}}$ under $\vec{A} \mapsto -\vec{A}$. -/
noncomputable def bareEuclHamiltonianAdj (A : Vec3 → Vec3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  bareEuclHamiltonian (fun y ↦ -A y) f x

/-- Expanded action of $-H_{\mathrm{Eucl}}$ for the divergence-free potential `bareVecPot`. -/
theorem neg_bareEuclHamiltonian_bareVecPot (f : Vec3 → ℝ) (x : Vec3) :
    -bareEuclHamiltonian bareVecPot f x =
      (1 / 2 : ℝ) * laplacian f x - inner ℝ (bareVecPot x) (grad f x) +
        (1 / 2 : ℝ) * ‖bareVecPot x‖ ^ 2 * f x := by
  unfold bareEuclHamiltonian
  rw [div_bareVecPot]
  ring

/-- Expanded action of $-H^*_{\mathrm{Eucl}}$ for the divergence-free potential `bareVecPot`. -/
theorem neg_bareEuclHamiltonianAdj_bareVecPot (f : Vec3 → ℝ) (x : Vec3) :
    -bareEuclHamiltonianAdj bareVecPot f x =
      (1 / 2 : ℝ) * laplacian f x + inner ℝ (bareVecPot x) (grad f x) +
        (1 / 2 : ℝ) * ‖bareVecPot x‖ ^ 2 * f x := by
  unfold bareEuclHamiltonianAdj bareEuclHamiltonian
  have hdiv : div (fun y ↦ -bareVecPot y) x = 0 := by
    rw [div_def]
    have h0 : partialDeriv 0 (fun y ↦ (-bareVecPot y) 0) x = 0 := by
      have heq : (fun y ↦ (-bareVecPot y) 0) = (fun y ↦ -bareVecPot y 0) := by ext y; simp
      rw [heq, partialDeriv_neg, partialDeriv_bareVecPot_zero]; simp
    have h1 : partialDeriv 1 (fun y ↦ (-bareVecPot y) 1) x = 0 := by
      have heq : (fun y ↦ (-bareVecPot y) 1) = (fun y ↦ -bareVecPot y 1) := by ext y; simp
      rw [heq, partialDeriv_neg, partialDeriv_bareVecPot_one]; simp
    have h2 : partialDeriv 2 (fun y ↦ (-bareVecPot y) 2) x = 0 := by
      have heq : (fun y ↦ (-bareVecPot y) 2) = (fun y ↦ -bareVecPot y 2) := by ext y; simp
      rw [heq, partialDeriv_neg, partialDeriv_bareVecPot_two]; simp
    rw [h0, h1, h2]
    ring
  rw [hdiv, inner_neg_left, norm_neg]
  ring

/-- Planar magnetic Euclidean Lagrangian
$\mathcal{L}_1(x, y, \dot{x}, \dot{y}) = \frac{1}{2}(\dot{x}^2 + \dot{y}^2) -
(\dot{x} y - x \dot{y})$. -/
noncomputable def bareLagrangian₁ (x y vx vy : ℝ) : ℝ :=
  (1 / 2) * (vx ^ 2 + vy ^ 2) - (vx * y - x * vy)

/-- Free longitudinal Euclidean Lagrangian $\mathcal{L}_2(\dot{z}) = \frac{1}{2}\dot{z}^2$. -/
noncomputable def bareLagrangian₂ (vz : ℝ) : ℝ :=
  (1 / 2) * vz ^ 2

/-- Full three-dimensional Euclidean magnetic Lagrangian
$\mathcal{L} = \mathcal{L}_1 + \mathcal{L}_2$. -/
noncomputable def bareLagrangian (x v : Vec3) : ℝ :=
  bareLagrangian₁ (x 0) (x 1) (v 0) (v 1) + bareLagrangian₂ (v 2)

/-- Identification $\mathcal{L}(\vec{x}, \vec{v}) = \frac{1}{2}\|\vec{v}\|^2 +
\vec{v}\cdot\vec{A}(\vec{x})$. -/
theorem bareLagrangian_eq_kinetic_add_vecPot (x v : Vec3) :
    bareLagrangian x v = (1 / 2) * ‖v‖ ^ 2 + inner ℝ v (bareVecPot x) := by
  unfold bareLagrangian bareLagrangian₁ bareLagrangian₂
  rw [normSq_eq_coord, inner_eq_coord, bareVecPot_apply_zero, bareVecPot_apply_one,
    bareVecPot_apply_two]
  ring

/-! ### Euler-Lagrange ODEs, Classical Trajectory, and Boundary Constants -/

/-- Decoupling of the planar Euler-Lagrange system $\ddot{x} = 2\dot{y}$, $\ddot{y} = -2\dot{x}$
into the third-order linear differential equation $4\dot{x} + \dddot{x} = 0$. -/
theorem eulerLagrange_decoupled_third_order {x y : ℝ → ℝ}
    (hx : ∀ s, deriv (deriv x) s = 2 * deriv y s)
    (hy : ∀ s, deriv (deriv y) s = -2 * deriv x s)
    (hdy : Differentiable ℝ (deriv y)) (s : ℝ) :
    4 * deriv x s + deriv (deriv (deriv x)) s = 0 := by
  have heq : deriv (deriv x) = fun r ↦ 2 * deriv y r := funext hx
  rw [heq, deriv_const_mul _ (hdy s), hy s]
  ring

/-- First planar trajectory constant $c_1 = \frac{1}{2}(x_1 + y_1 + (y_2 - x_2)\cot t)$. -/
noncomputable def trajConst₁ (x y : Vec3) (t : ℝ) : ℝ :=
  (1 / 2) * (x 0 + y 0 + (y 1 - x 1) * Real.cot t)

/-- Second planar trajectory constant $c_2 = \frac{1}{2}(x_1 - y_1 - (y_2 - x_2)\cot t)$. -/
noncomputable def trajConst₂ (x y : Vec3) (t : ℝ) : ℝ :=
  (1 / 2) * (x 0 - y 0 - (y 1 - x 1) * Real.cot t)

/-- Third planar trajectory constant $c_3 = \frac{1}{2}(x_2 - y_2 + (y_1 - x_1)\cot t)$. -/
noncomputable def trajConst₃ (x y : Vec3) (t : ℝ) : ℝ :=
  (1 / 2) * (x 1 - y 1 + (y 0 - x 0) * Real.cot t)

/-- Repaired fourth planar trajectory constant
$c_4 = \frac{1}{2}(x_2 + y_2 - (y_1 - x_1)\cot t)$ matching $y(0) = c_4 + c_3 = x_2$. -/
noncomputable def trajConst₄ (x y : Vec3) (t : ℝ) : ℝ :=
  (1 / 2) * (x 1 + y 1 - (y 0 - x 0) * Real.cot t)

/-- Classical Euclidean magnetic trajectory $\gamma(s) = (x(s), y(s), z(s))$ connecting
$\vec{x}$ at $s = 0$ to $\vec{y}$ at $s = t$. -/
noncomputable def classicalTrajectory (x y : Vec3) (t s : ℝ) : Vec3 :=
  vec3
    (trajConst₁ x y t + trajConst₂ x y t * Real.cos (2 * s) +
      trajConst₃ x y t * Real.sin (2 * s))
    (trajConst₄ x y t - trajConst₂ x y t * Real.sin (2 * s) +
      trajConst₃ x y t * Real.cos (2 * s))
    (x 2 + ((y 2 - x 2) / t) * s)

private lemma hasDerivAt_cos_two_mul (s : ℝ) :
    HasDerivAt (fun r ↦ Real.cos (2 * r)) (-Real.sin (2 * s) * 2) s := by
  have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  exact (Real.hasDerivAt_cos (2 * s)).comp s h2

private lemma hasDerivAt_sin_two_mul (s : ℝ) :
    HasDerivAt (fun r ↦ Real.sin (2 * r)) (Real.cos (2 * s) * 2) s := by
  have h2 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  exact (Real.hasDerivAt_sin (2 * s)).comp s h2

private lemma hasDerivAt_classicalTrajectory_zero (x y : Vec3) (t s : ℝ) :
    HasDerivAt (fun r ↦ classicalTrajectory x y t r 0)
      (-2 * trajConst₂ x y t * Real.sin (2 * s) + 2 * trajConst₃ x y t * Real.cos (2 * s)) s := by
  have htot := ((hasDerivAt_const s (trajConst₁ x y t)).add
    ((hasDerivAt_cos_two_mul s).const_mul (trajConst₂ x y t))).add
    ((hasDerivAt_sin_two_mul s).const_mul (trajConst₃ x y t))
  convert htot using 1
  · ext r; simp [classicalTrajectory]
  · ring

private lemma hasDerivAt_classicalTrajectory_one (x y : Vec3) (t s : ℝ) :
    HasDerivAt (fun r ↦ classicalTrajectory x y t r 1)
      (-2 * trajConst₂ x y t * Real.cos (2 * s) - 2 * trajConst₃ x y t * Real.sin (2 * s)) s := by
  have htot := ((hasDerivAt_const s (trajConst₄ x y t)).sub
    ((hasDerivAt_sin_two_mul s).const_mul (trajConst₂ x y t))).add
    ((hasDerivAt_cos_two_mul s).const_mul (trajConst₃ x y t))
  convert htot using 1
  · ext r; simp [classicalTrajectory]
  · ring

private lemma hasDerivAt_classicalTrajectory_two (x y : Vec3) (t s : ℝ) :
    HasDerivAt (fun r ↦ classicalTrajectory x y t r 2) ((y 2 - x 2) / t) s := by
  have hlin : HasDerivAt (fun r : ℝ ↦ ((y 2 - x 2) / t) * r) ((y 2 - x 2) / t) s := by
    simpa using (hasDerivAt_id s).const_mul ((y 2 - x 2) / t)
  have htot := (hasDerivAt_const s (x 2)).add hlin
  convert htot using 1
  · ext r; simp [classicalTrajectory]
  · ring

private lemma hasDerivAt_classicalTrajectory (x y : Vec3) (t s : ℝ) :
    HasDerivAt (classicalTrajectory x y t)
      (vec3
        (-2 * trajConst₂ x y t * Real.sin (2 * s) + 2 * trajConst₃ x y t * Real.cos (2 * s))
        (-2 * trajConst₂ x y t * Real.cos (2 * s) - 2 * trajConst₃ x y t * Real.sin (2 * s))
        ((y 2 - x 2) / t)) s := by
  have h0 := (hasDerivAt_classicalTrajectory_zero x y t s).smul_const (stdBasis 0)
  have h1 := (hasDerivAt_classicalTrajectory_one x y t s).smul_const (stdBasis 1)
  have h2 := (hasDerivAt_classicalTrajectory_two x y t s).smul_const (stdBasis 2)
  convert (h0.fun_add h1).fun_add h2 using 1
  · funext r; exact vec3_eq_sum_stdBasis (classicalTrajectory x y t r)
  · apply vec3_ext <;> simp

private lemma hasDerivAt_deriv_classicalTrajectory_zero (x y : Vec3) (t s : ℝ) :
    HasDerivAt (deriv (fun r ↦ classicalTrajectory x y t r 0))
      (-4 * trajConst₂ x y t * Real.cos (2 * s) - 4 * trajConst₃ x y t * Real.sin (2 * s)) s := by
  have hfun : deriv (fun r ↦ classicalTrajectory x y t r 0) = fun r ↦
      -2 * trajConst₂ x y t * Real.sin (2 * r) + 2 * trajConst₃ x y t * Real.cos (2 * r) := by
    ext r; exact (hasDerivAt_classicalTrajectory_zero x y t r).deriv
  rw [hfun]
  convert ((hasDerivAt_sin_two_mul s).const_mul (-2 * trajConst₂ x y t)).add
    ((hasDerivAt_cos_two_mul s).const_mul (2 * trajConst₃ x y t)) using 1
  ring

private lemma hasDerivAt_deriv_classicalTrajectory_one (x y : Vec3) (t s : ℝ) :
    HasDerivAt (deriv (fun r ↦ classicalTrajectory x y t r 1))
      (4 * trajConst₂ x y t * Real.sin (2 * s) - 4 * trajConst₃ x y t * Real.cos (2 * s)) s := by
  have hfun : deriv (fun r ↦ classicalTrajectory x y t r 1) = fun r ↦
      -2 * trajConst₂ x y t * Real.cos (2 * r) - 2 * trajConst₃ x y t * Real.sin (2 * r) := by
    ext r; exact (hasDerivAt_classicalTrajectory_one x y t r).deriv
  rw [hfun]
  convert ((hasDerivAt_cos_two_mul s).const_mul (-2 * trajConst₂ x y t)).sub
    ((hasDerivAt_sin_two_mul s).const_mul (2 * trajConst₃ x y t)) using 1
  ring

/-- The classical trajectory satisfies all three Euler-Lagrange differential equations
$\ddot{x} = 2\dot{y}$, $\ddot{y} = -2\dot{x}$, and $\ddot{z} = 0$ for every $s \in \mathbb{R}$. -/
theorem classicalTrajectory_eulerLagrange (x y : Vec3) (t s : ℝ) :
    deriv (deriv (fun r ↦ classicalTrajectory x y t r 0)) s =
        2 * deriv (fun r ↦ classicalTrajectory x y t r 1) s ∧
      deriv (deriv (fun r ↦ classicalTrajectory x y t r 1)) s =
        -2 * deriv (fun r ↦ classicalTrajectory x y t r 0) s ∧
      deriv (deriv (fun r ↦ classicalTrajectory x y t r 2)) s = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(hasDerivAt_deriv_classicalTrajectory_zero x y t s).deriv,
      (hasDerivAt_classicalTrajectory_one x y t s).deriv]
    ring
  · rw [(hasDerivAt_deriv_classicalTrajectory_one x y t s).deriv,
      (hasDerivAt_classicalTrajectory_zero x y t s).deriv]
    ring
  · have hfun : deriv (fun r ↦ classicalTrajectory x y t r 2) = fun _ ↦ (y 2 - x 2) / t := by
      ext r; exact (hasDerivAt_classicalTrajectory_two x y t r).deriv
    rw [hfun, deriv_const]

/-- The first component of `classicalTrajectory` solves the decoupled third-order ODE
$4\dot{x} + \dddot{x} = 0$. -/
theorem classicalTrajectory_third_order (x y : Vec3) (t s : ℝ) :
    4 * deriv (fun r ↦ classicalTrajectory x y t r 0) s +
      deriv (deriv (deriv (fun r ↦ classicalTrajectory x y t r 0))) s = 0 :=
  eulerLagrange_decoupled_third_order
    (fun r ↦ (classicalTrajectory_eulerLagrange x y t r).1)
    (fun r ↦ (classicalTrajectory_eulerLagrange x y t r).2.1)
    (fun r ↦ (hasDerivAt_deriv_classicalTrajectory_one x y t r).differentiableAt) s

/-- Initial endpoint condition $\gamma(0) = \vec{x}$ for the classical trajectory. -/
theorem classicalTrajectory_zero (x y : Vec3) (t : ℝ) :
    classicalTrajectory x y t 0 = x := by
  apply vec3_ext
  · simp [classicalTrajectory, trajConst₁, trajConst₂]
    ring
  · simp [classicalTrajectory, trajConst₄, trajConst₃]
    ring
  · simp [classicalTrajectory]

/-- Terminal endpoint condition $\gamma(t) = \vec{y}$ for $t \ne 0$ and $\sin t \ne 0$. -/
theorem classicalTrajectory_at_end (x y : Vec3) {t : ℝ} (ht : t ≠ 0) (hsin : Real.sin t ≠ 0) :
    classicalTrajectory x y t t = y := by
  have hcos2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
  have hsin2 : Real.sin (2 * t) = 2 * Real.sin t * Real.cos t := Real.sin_two_mul t
  have hcot : Real.cot t = Real.cos t / Real.sin t := Real.cot_eq_cos_div_sin t
  have htrig : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  apply vec3_ext
  · simp only [classicalTrajectory, vec3_apply_zero, trajConst₁, trajConst₂, trajConst₃,
      hcos2, hsin2, hcot]
    field_simp [hsin]
    linear_combination -2 * (y 1 - x 1) * Real.cos t * htrig
  · simp only [classicalTrajectory, vec3_apply_one, trajConst₄, trajConst₂, trajConst₃,
      hcos2, hsin2, hcot]
    field_simp [hsin]
    linear_combination 2 * (y 0 - x 0) * Real.cos t * htrig
  · simp only [classicalTrajectory, vec3_apply_two]
    field_simp [ht]
    ring

/-- Unrepaired fourth trajectory constant as printed in the source paper:
$c_4^{\mathrm{paper}} = \frac{1}{2}(x_2 + y_2 + (y_1 - x_1)\cot t)$. -/
noncomputable def paperTrajConst₄ (x y : Vec3) (t : ℝ) : ℝ :=
  (1 / 2) * (x 1 + y 1 + (y 0 - x 0) * Real.cot t)

/-- Sign discrepancy in Appendix A.2, Eq. (A.17) of `arXiv:2302.10154v5`: using
`paperTrajConst₄` produces $y(0) = c_4^{\mathrm{paper}} + c_3 = x_2 + (y_1 - x_1)\cot t \ne x_2$
whenever $(y_1 - x_1)\cot t \ne 0$. -/
theorem errata_eq69_c4_sign (x y : Vec3) (t : ℝ) (hne : (y 0 - x 0) * Real.cot t ≠ 0) :
    paperTrajConst₄ x y t + trajConst₃ x y t ≠ x 1 := by
  have hid : paperTrajConst₄ x y t + trajConst₃ x y t = x 1 + (y 0 - x 0) * Real.cot t := by
    unfold paperTrajConst₄ trajConst₃
    ring
  rw [hid]
  intro h
  apply hne
  linarith

/-- Explicit counterexample at $t = \pi/4$, $\vec{x} = (0,0,0)$, $\vec{y} = (1,0,0)$ showing that
the source constant $c_4^{\mathrm{paper}}$ violates $y(0) = x_2 = 0$. -/
theorem errata_eq69_c4_sign_witness :
    paperTrajConst₄ (vec3 0 0 0) (vec3 1 0 0) (Real.pi / 4) +
      trajConst₃ (vec3 0 0 0) (vec3 1 0 0) (Real.pi / 4) ≠ (vec3 0 0 0) 1 := by
  apply errata_eq69_c4_sign
  simp only [vec3_apply_zero, sub_zero, one_mul, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  norm_num

/-! ### Exact Classical Action Evaluation via Interval Integral -/

/-- Planar classical magnetic action $S_1(\vec{x}, \vec{y}, t)$. -/
noncomputable def classicalAction₁ (x y : Vec3) (t : ℝ) : ℝ :=
  x 0 * y 1 - x 1 * y 0 + (1 / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * Real.cot t

/-- Longitudinal free classical action $S_2(\vec{x}, \vec{y}, t) = \frac{(y_3 - x_3)^2}{2t}$. -/
noncomputable def classicalAction₂ (x y : Vec3) (t : ℝ) : ℝ :=
  (y 2 - x 2) ^ 2 / (2 * t)

/-- Total classical Euclidean magnetic action $S = S_1 + S_2$. -/
noncomputable def classicalAction (x y : Vec3) (t : ℝ) : ℝ :=
  classicalAction₁ x y t + classicalAction₂ x y t

private lemma bareLagrangian_along_classicalTrajectory (x y : Vec3) (t s : ℝ) :
    bareLagrangian (classicalTrajectory x y t s) (deriv (classicalTrajectory x y t) s) =
      trajConst₁ x y t * deriv (fun r ↦ classicalTrajectory x y t r 1) s -
        trajConst₄ x y t * deriv (fun r ↦ classicalTrajectory x y t r 0) s +
        (1 / 2) * ((y 2 - x 2) / t) ^ 2 := by
  rw [(hasDerivAt_classicalTrajectory x y t s).deriv,
    (hasDerivAt_classicalTrajectory_zero x y t s).deriv,
    (hasDerivAt_classicalTrajectory_one x y t s).deriv]
  simp only [bareLagrangian, bareLagrangian₁, bareLagrangian₂, classicalTrajectory,
    vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  ring

/-- Exact evaluation of the classical action integral
$\int_0^t \mathcal{L}(\gamma(s), \dot{\gamma}(s))\,ds = S(\vec{x}, \vec{y}, t)$ via the
fundamental theorem of calculus. -/
theorem classicalAction_eq_integral (x y : Vec3) {t : ℝ} (ht : t ≠ 0) (hsin : Real.sin t ≠ 0) :
    ∫ s in (0 : ℝ)..t,
      bareLagrangian (classicalTrajectory x y t s) (deriv (classicalTrajectory x y t) s) =
      classicalAction x y t := by
  let F : ℝ → ℝ := fun s ↦
    trajConst₁ x y t * classicalTrajectory x y t s 1 -
      trajConst₄ x y t * classicalTrajectory x y t s 0 +
      ((1 / 2) * ((y 2 - x 2) / t) ^ 2) * s
  have hF : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F
      (bareLagrangian (classicalTrajectory x y t s) (deriv (classicalTrajectory x y t) s)) s := by
    intro s _
    rw [bareLagrangian_along_classicalTrajectory]
    have h0 := (hasDerivAt_classicalTrajectory_zero x y t s).const_mul (trajConst₄ x y t)
    have h1 := (hasDerivAt_classicalTrajectory_one x y t s).const_mul (trajConst₁ x y t)
    have h2 : HasDerivAt (fun r : ℝ ↦ ((1 / 2) * ((y 2 - x 2) / t) ^ 2) * r)
        ((1 / 2) * ((y 2 - x 2) / t) ^ 2) s := by
      simpa using (hasDerivAt_id s).const_mul ((1 / 2) * ((y 2 - x 2) / t) ^ 2)
    have htot := (h1.fun_sub h0).fun_add h2
    convert htot using 1
    rw [(hasDerivAt_classicalTrajectory_zero x y t s).deriv,
      (hasDerivAt_classicalTrajectory_one x y t s).deriv]
  have hint : IntervalIntegrable
      (fun s ↦ bareLagrangian (classicalTrajectory x y t s) (deriv (classicalTrajectory x y t) s))
      MeasureTheory.volume 0 t := by
    have hcont : Continuous
        (fun s ↦ bareLagrangian (classicalTrajectory x y t s)
          (deriv (classicalTrajectory x y t) s)) := by
      have heq :
          (fun s ↦ bareLagrangian (classicalTrajectory x y t s)
            (deriv (classicalTrajectory x y t) s)) =
            fun s ↦ trajConst₁ x y t *
              (-2 * trajConst₂ x y t * Real.cos (2 * s) -
                2 * trajConst₃ x y t * Real.sin (2 * s)) -
              trajConst₄ x y t *
                (-2 * trajConst₂ x y t * Real.sin (2 * s) +
                  2 * trajConst₃ x y t * Real.cos (2 * s)) +
              (1 / 2) * ((y 2 - x 2) / t) ^ 2 := by
        ext s
        rw [bareLagrangian_along_classicalTrajectory,
          (hasDerivAt_classicalTrajectory_zero x y t s).deriv,
          (hasDerivAt_classicalTrajectory_one x y t s).deriv]
      rw [heq]
      fun_prop
    exact hcont.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [classicalTrajectory_zero, classicalTrajectory_at_end x y ht hsin]
  unfold classicalAction classicalAction₁ classicalAction₂ trajConst₁ trajConst₄
  field_simp [ht, hsin]
  ring

/-! ### Euclidean Integral Kernel and Quantum Propagator Analytic Continuation -/

/-- Euclidean magnetic integral kernel $k_{\mathrm{Eucl}}(\vec{y}, \vec{x}, t)$ associated with
$\exp(-t H_{\mathrm{Eucl}})(\vec{x}, \vec{y})$. -/
noncomputable def euclMagneticKernel (y x : Vec3) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sin t)) * (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) *
    Real.exp (-classicalAction x y t)

/-- Complex-field quantum magnetic propagator kernel $\exp(-t H_{\mathrm{quant}})(\vec{y}, \vec{x})$
for $B \in \mathbb{C}$. -/
noncomputable def quantMagneticKernelComplex (B : ℂ) (y x : Vec3) (t : ℝ) : ℂ :=
  (B / (4 * (Real.pi : ℂ) * Complex.sinh (B * (t : ℂ) / 2))) *
    ((1 / (2 * (Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) *
    Complex.exp
      ((Complex.I * B / 2) * (-(x 0 : ℂ) * (y 1 : ℂ) + (x 1 : ℂ) * (y 0 : ℂ)) -
        (B / 4) * (((y 0 : ℂ) - (x 0 : ℂ)) ^ 2 + ((y 1 : ℂ) - (x 1 : ℂ)) ^ 2) *
          Complex.coth (B * (t : ℂ) / 2) -
        (((y 2 : ℂ) - (x 2 : ℂ)) ^ 2 / (2 * (t : ℂ))))

/-- Real-field quantum magnetic propagator kernel $\exp(-t H_{\mathrm{quant}})(\vec{y}, \vec{x})$
for $B \in \mathbb{R}$. -/
noncomputable def quantMagneticKernel (B : ℝ) (y x : Vec3) (t : ℝ) : ℂ :=
  quantMagneticKernelComplex (B : ℂ) y x t

private lemma complex_sinh_neg_mul_I (t : ℝ) :
    Complex.sinh (-(t : ℂ) * Complex.I) = -Complex.I * Complex.sin (t : ℂ) := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [Complex.sinh, Complex.sin, neg_mul, neg_neg]
  linear_combination
    ((Complex.exp (-((t : ℂ) * Complex.I)) - Complex.exp ((t : ℂ) * Complex.I)) / 2) * hI2

private lemma complex_cosh_neg_mul_I (t : ℝ) :
    Complex.cosh (-(t : ℂ) * Complex.I) = Complex.cos (t : ℂ) := by
  simp only [Complex.cosh, Complex.cos, neg_mul, neg_neg]
  ring

private lemma complex_coth_neg_mul_I {t : ℝ} (hsin : Real.sin t ≠ 0) :
    Complex.coth (-(t : ℂ) * Complex.I) = Complex.I * (Real.cot t : ℂ) := by
  rw [Complex.coth_def, complex_cosh_neg_mul_I, complex_sinh_neg_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  have hsinC : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  field_simp [hsinC, hI]
  linear_combination -(Real.cos t : ℂ) * hI2

/-- Analytic continuation from the quantum magnetic propagator to the Euclidean magnetic kernel
under $B \mapsto -2i$ (matching $B \mapsto -iB$ followed by $B = 2$). -/
theorem quantMagneticKernel_analytic_continuation (y x : Vec3) {t : ℝ}
    (ht : 0 < t) (hsin : Real.sin t ≠ 0) :
    quantMagneticKernelComplex (-2 * Complex.I) y x t = (euclMagneticKernel y x t : ℂ) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have harg : (-2 * Complex.I) * (t : ℂ) / 2 = -(t : ℂ) * Complex.I := by ring
  have hsinC : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpre : (-2 * Complex.I) / (4 * (Real.pi : ℂ) * Complex.sinh (-(t : ℂ) * Complex.I)) =
      ((1 / (2 * Real.pi * Real.sin t) : ℝ) : ℂ) := by
    rw [complex_sinh_neg_mul_I, ← Complex.ofReal_sin]
    push_cast
    field_simp [hsinC, hpiC, hI]
    ring
  have hnonneg : 0 ≤ 1 / (2 * Real.pi * t) := by positivity
  have hpow : ((1 / (2 * (Real.pi : ℂ) * (t : ℂ))) ^ ((1 : ℂ) / 2)) =
      (((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
    have h1 : (((1 / (2 * Real.pi * t) : ℝ) : ℂ)) = 1 / (2 * (Real.pi : ℂ) * (t : ℂ)) := by
      push_cast; rfl
    have h2 : (((1 / 2 : ℝ) : ℂ)) = (1 : ℂ) / 2 := by push_cast; rfl
    rw [← h1, ← h2, Complex.ofReal_cpow hnonneg]
  have hexp_arg :
      (Complex.I * (-2 * Complex.I) / 2) * (-(x 0 : ℂ) * (y 1 : ℂ) + (x 1 : ℂ) * (y 0 : ℂ)) -
        ((-2 * Complex.I) / 4) * (((y 0 : ℂ) - (x 0 : ℂ)) ^ 2 + ((y 1 : ℂ) - (x 1 : ℂ)) ^ 2) *
          Complex.coth (-(t : ℂ) * Complex.I) -
        (((y 2 : ℂ) - (x 2 : ℂ)) ^ 2 / (2 * (t : ℂ))) =
        ((-classicalAction x y t : ℝ) : ℂ) := by
    unfold classicalAction classicalAction₁ classicalAction₂
    rw [complex_coth_neg_mul_I hsin]
    simp only [Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      (Complex.I * (-2 * Complex.I) / 2) * (-(x 0 : ℂ) * (y 1 : ℂ) + (x 1 : ℂ) * (y 0 : ℂ)) -
          ((-2 * Complex.I) / 4) * (((y 0 : ℂ) - (x 0 : ℂ)) ^ 2 + ((y 1 : ℂ) - (x 1 : ℂ)) ^ 2) *
            (Complex.I * (Real.cot t : ℂ)) -
          (((y 2 : ℂ) - (x 2 : ℂ)) ^ 2 / (2 * (t : ℂ)))
        = (-(Complex.I * Complex.I)) * (-(x 0 : ℂ) * (y 1 : ℂ) + (x 1 : ℂ) * (y 0 : ℂ)) +
            (Complex.I * Complex.I) * (1 / 2 : ℂ) *
              (((y 0 : ℂ) - (x 0 : ℂ)) ^ 2 + ((y 1 : ℂ) - (x 1 : ℂ)) ^ 2) * (Real.cot t : ℂ) -
            (((y 2 : ℂ) - (x 2 : ℂ)) ^ 2 / (2 * (t : ℂ))) := by ring
      _ = -((x 0 : ℂ) * (y 1 : ℂ) - (x 1 : ℂ) * (y 0 : ℂ) +
            1 / 2 * (((y 0 : ℂ) - (x 0 : ℂ)) ^ 2 + ((y 1 : ℂ) - (x 1 : ℂ)) ^ 2) *
              (Real.cot t : ℂ) +
            ((y 2 : ℂ) - (x 2 : ℂ)) ^ 2 / (2 * (t : ℂ))) := by rw [hII]; ring
  unfold quantMagneticKernelComplex euclMagneticKernel
  rw [harg, hpre, hpow, hexp_arg, ← Complex.ofReal_exp]
  push_cast
  ring

/-! ### Euclidean Heat-Type PDE, Remark 6 Sign Check, and Zambrini Kernel Obstruction -/

private lemma hasDerivAt_euclMagneticKernel_time (y x : Vec3) {t : ℝ}
    (ht : 0 < t) (hsin : Real.sin t ≠ 0) :
    HasDerivAt (euclMagneticKernel y x)
      ((-(Real.cot t) - 1 / (2 * t) +
        ((1 + Real.cot t ^ 2) / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) +
        (y 2 - x 2) ^ 2 / (2 * t ^ 2)) * euclMagneticKernel y x t) t := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : HasDerivAt (fun s ↦ 1 / (2 * Real.pi * Real.sin s))
      (-(Real.cot t) * (1 / (2 * Real.pi * Real.sin t))) t := by
    have hs : HasDerivAt (fun s ↦ 2 * Real.pi * Real.sin s) (2 * Real.pi * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul (2 * Real.pi)
    have hinv := hs.inv (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hsin)
    convert hinv using 1
    · ext s; simp [one_div]
    · rw [Real.cot_eq_cos_div_sin]
      field_simp [hpi_ne, hsin]
  have h2 : HasDerivAt (fun s ↦ (1 / (2 * Real.pi * s)) ^ ((1 : ℝ) / 2))
      (-(1 / (2 * t)) * (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) t := by
    have hb : HasDerivAt (fun s ↦ 1 / (2 * Real.pi * s)) (-(1 / (2 * Real.pi * t ^ 2))) t := by
      have hm : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hinv := hm.inv (mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) ht_ne)
      convert hinv using 1
      · ext s; simp [one_div]
      · field_simp [hpi_ne, ht_ne]
    have hpos : 0 < 1 / (2 * Real.pi * t) := by positivity
    have hr := (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hpos)) (p := (1 : ℝ) / 2)).comp t hb
    have hsplit : (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) =
        (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2 - 1) * (1 / (2 * Real.pi * t)) := by
      rw [← Real.rpow_add_one (ne_of_gt hpos)]
      ring_nf
    convert hr using 1
    · rfl
    · rw [hsplit]
      field_simp [hpi_ne, ht_ne]
  have hcot : HasDerivAt Real.cot (-(1 + Real.cot t ^ 2)) t := by
    have hc : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
        ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2) t :=
      (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) hsin
    have heq : (fun s ↦ Real.cos s / Real.sin s) = Real.cot := by
      ext s; exact (Real.cot_eq_cos_div_sin s).symm
    rw [heq] at hc
    convert hc using 1
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hsin]
    ring
  have hact : HasDerivAt (fun s ↦ -classicalAction x y s)
      (((1 + Real.cot t ^ 2) / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) +
        (y 2 - x 2) ^ 2 / (2 * t ^ 2)) t := by
    have hlin : HasDerivAt (fun s ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hinv2 : HasDerivAt (fun s ↦ (y 2 - x 2) ^ 2 / (2 * s))
        (-((y 2 - x 2) ^ 2 * 2 / (2 * t) ^ 2)) t := by
      have hi := (hlin.inv (mul_ne_zero two_ne_zero ht_ne)).const_mul ((y 2 - x 2) ^ 2)
      convert hi using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have h1' := (hcot.const_mul
      ((1 / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2))).const_add (x 0 * y 1 - x 1 * y 0)
    have htot := (h1'.add hinv2).neg
    convert htot using 1
    · ext s; simp [classicalAction, classicalAction₁, classicalAction₂]
    · field_simp [ht_ne]
      ring
  have h3 : HasDerivAt (fun s ↦ Real.exp (-classicalAction x y s))
      ((((1 + Real.cot t ^ 2) / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) +
        (y 2 - x 2) ^ 2 / (2 * t ^ 2)) * Real.exp (-classicalAction x y t)) t := by
    simpa [mul_comm] using hact.exp
  have hprod := (h1.fun_mul h2).fun_mul h3
  unfold euclMagneticKernel
  convert hprod using 1
  ring

private lemma spatial_derivatives_exp_quad (x : Vec3) (N a b0 b1 b2 c0 c2 : ℝ) :
    let f : Vec3 → ℝ := fun z ↦
      N * Real.exp (a + b0 * z 0 + b1 * z 1 + b2 * z 2 -
        (c0 / 2) * (z 0 ^ 2 + z 1 ^ 2) - (c2 / 2) * z 2 ^ 2)
    grad f x = vec3
        ((b0 - c0 * x 0) * f x)
        ((b1 - c0 * x 1) * f x)
        ((b2 - c2 * x 2) * f x) ∧
      laplacian f x =
        (-2 * c0 - c2 + (b0 - c0 * x 0) ^ 2 + (b1 - c0 * x 1) ^ 2 +
          (b2 - c2 * x 2) ^ 2) * f x := by
  intro f
  let φ : Vec3 → ℝ := fun z ↦
    a + b0 * z 0 + b1 * z 1 + b2 * z 2 -
      (c0 / 2) * (z 0 ^ 2 + z 1 ^ 2) - (c2 / 2) * z 2 ^ 2
  have hf_eq : f = fun z ↦ N * Real.exp (φ z) := rfl
  have hφ_diff : ∀ z, DifferentiableAt ℝ φ z := by
    intro z
    have z0 := differentiableAt_coord 0 z
    have z1 := differentiableAt_coord 1 z
    have z2 := differentiableAt_coord 2 z
    exact ((((((differentiableAt_const a).add (z0.const_mul b0)).add (z1.const_mul b1)).add
      (z2.const_mul b2)).sub (((z0.fun_pow 2).fun_add (z1.fun_pow 2)).const_mul (c0 / 2))).sub
      ((z2.fun_pow 2).const_mul (c2 / 2)))
  have hpd (i : Fin 3) (z : Vec3) :
      partialDeriv i φ z =
        b0 * (if i = 0 then 1 else 0) + b1 * (if i = 1 then 1 else 0) +
          b2 * (if i = 2 then 1 else 0) -
          (c0 / 2) * (2 * z 0 * (if i = 0 then 1 else 0) +
            2 * z 1 * (if i = 1 then 1 else 0)) -
          (c2 / 2) * (2 * z 2 * (if i = 2 then 1 else 0)) := by
    have z0 := differentiableAt_coord 0 z
    have z1 := differentiableAt_coord 1 z
    have z2 := differentiableAt_coord 2 z
    have hL1 : DifferentiableAt ℝ (fun w : Vec3 ↦ a + b0 * w 0) z :=
      (differentiableAt_const a).add (z0.const_mul b0)
    have hL2 : DifferentiableAt ℝ (fun w : Vec3 ↦ a + b0 * w 0 + b1 * w 1) z :=
      hL1.add (z1.const_mul b1)
    have hL3 : DifferentiableAt ℝ (fun w : Vec3 ↦ a + b0 * w 0 + b1 * w 1 + b2 * w 2) z :=
      hL2.add (z2.const_mul b2)
    have hQ1 : DifferentiableAt ℝ (fun w : Vec3 ↦ (c0 / 2) * (w 0 ^ 2 + w 1 ^ 2)) z :=
      ((z0.fun_pow 2).fun_add (z1.fun_pow 2)).const_mul (c0 / 2)
    have hQ2 : DifferentiableAt ℝ (fun w : Vec3 ↦ (c2 / 2) * w 2 ^ 2) z :=
      (z2.fun_pow 2).const_mul (c2 / 2)
    dsimp only [φ]
    rw [partialDeriv_sub (f := fun w : Vec3 ↦ a + b0 * w 0 + b1 * w 1 + b2 * w 2 -
          (c0 / 2) * (w 0 ^ 2 + w 1 ^ 2)) (g := fun w : Vec3 ↦ (c2 / 2) * w 2 ^ 2)
          (hL3.sub hQ1) hQ2,
      partialDeriv_sub (f := fun w : Vec3 ↦ a + b0 * w 0 + b1 * w 1 + b2 * w 2)
          (g := fun w : Vec3 ↦ (c0 / 2) * (w 0 ^ 2 + w 1 ^ 2)) hL3 hQ1,
      partialDeriv_add (f := fun w : Vec3 ↦ a + b0 * w 0 + b1 * w 1)
          (g := fun w : Vec3 ↦ b2 * w 2) hL2 (z2.const_mul b2),
      partialDeriv_add (f := fun w : Vec3 ↦ a + b0 * w 0)
          (g := fun w : Vec3 ↦ b1 * w 1) hL1 (z1.const_mul b1),
      partialDeriv_add (f := fun _ : Vec3 ↦ a) (g := fun w : Vec3 ↦ b0 * w 0)
          (differentiableAt_const a) (z0.const_mul b0),
      partialDeriv_const, partialDeriv_const_mul b0 z0, partialDeriv_const_mul b1 z1,
      partialDeriv_const_mul b2 z2,
      partialDeriv_const_mul (c0 / 2) ((z0.fun_pow 2).fun_add (z1.fun_pow 2)),
      partialDeriv_add (z0.fun_pow 2) (z1.fun_pow 2),
      partialDeriv_sq z0, partialDeriv_sq z1,
      partialDeriv_const_mul (c2 / 2) (z2.fun_pow 2), partialDeriv_sq z2,
      partialDeriv_coord, partialDeriv_coord, partialDeriv_coord]
    ring
  have hp0 : ∀ z, partialDeriv 0 φ z = b0 - c0 * z 0 := fun z ↦ by simp [hpd 0 z]; ring
  have hp1 : ∀ z, partialDeriv 1 φ z = b1 - c0 * z 1 := fun z ↦ by simp [hpd 1 z]; ring
  have hp2 : ∀ z, partialDeriv 2 φ z = b2 - c2 * z 2 := fun z ↦ by simp [hpd 2 z]; ring
  have hpf (i : Fin 3) (z : Vec3) : partialDeriv i f z = partialDeriv i φ z * f z := by
    have hcomp : HasFDerivAt (fun w ↦ Real.exp (φ w))
        (Real.exp (φ z) • fderiv ℝ φ z) z :=
      (Real.hasDerivAt_exp (φ z)).comp_hasFDerivAt z (hφ_diff z).hasFDerivAt
    have hmul : HasFDerivAt f (N • (Real.exp (φ z) • fderiv ℝ φ z)) z := hcomp.const_smul N
    rw [partialDeriv_def, hmul.fderiv, partialDeriv_def]
    simp only [smul_apply, smul_eq_mul, hf_eq]
    ring
  have hf_diff : DifferentiableAt ℝ f x := (hφ_diff x).exp.const_mul N
  have hl (i : Fin 3) (bi ci : ℝ) (hpi : ∀ z, partialDeriv i φ z = bi - ci * z i) :
      partialDeriv i (partialDeriv i f) x = (-ci + (bi - ci * x i) ^ 2) * f x := by
    have hdi := differentiableAt_coord i x
    have heq : partialDeriv i f = fun z ↦ (bi - ci * z i) * f z := by
      ext z; rw [hpf i z, hpi z]
    have hlin : DifferentiableAt ℝ (fun z : Vec3 ↦ bi - ci * z i) x :=
      (differentiableAt_const bi).sub (hdi.const_mul ci)
    rw [heq, partialDeriv_mul hlin hf_diff,
      partialDeriv_sub (differentiableAt_const bi) (hdi.const_mul ci),
      partialDeriv_const, partialDeriv_const_mul ci hdi, partialDeriv_coord, hpf i x, hpi x]
    simp; ring
  refine ⟨?_, ?_⟩
  · apply vec3_ext
    · rw [grad_apply_zero, vec3_apply_zero, hpf 0 x, hp0 x]
    · rw [grad_apply_one, vec3_apply_one, hpf 1 x, hp1 x]
    · rw [grad_apply_two, vec3_apply_two, hpf 2 x, hp2 x]
  · rw [laplacian_def, hl 0 b0 c0 hp0, hl 1 b1 c0 hp1, hl 2 b2 c2 hp2]
    ring

/-- The Euclidean magnetic kernel $k_{\mathrm{Eucl}}(\vec{y}, \vec{x}, t)$ solves the Euclidean
magnetic heat-type partial differential equation
$\partial_t k = \frac{1}{2}\Delta_{\vec{x}} k - \vec{A}(\vec{x})\cdot\vec{\nabla}_{\vec{x}} k +
\frac{1}{2}\|\vec{A}(\vec{x})\|^2 k = -H_{\mathrm{Eucl}} k$. -/
theorem euclMagneticKernel_solves_pde (y x : Vec3) {t : ℝ} (ht : 0 < t) (hsin : Real.sin t ≠ 0) :
    deriv (euclMagneticKernel y x) t =
        (1 / 2 : ℝ) * laplacian (fun z ↦ euclMagneticKernel y z t) x -
          inner ℝ (bareVecPot x) (grad (fun z ↦ euclMagneticKernel y z t) x) +
          (1 / 2 : ℝ) * ‖bareVecPot x‖ ^ 2 * euclMagneticKernel y x t ∧
      deriv (euclMagneticKernel y x) t =
        -bareEuclHamiltonian bareVecPot (fun z ↦ euclMagneticKernel y z t) x := by
  let N := (1 / (2 * Real.pi * Real.sin t)) * (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)
  let a := -(1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) * Real.cot t - y 2 ^ 2 / (2 * t)
  let b0 := -y 1 + y 0 * Real.cot t
  let b1 := y 0 + y 1 * Real.cot t
  let b2 := y 2 / t
  let c0 := Real.cot t
  let c2 := 1 / t
  have hfn : (fun z ↦ euclMagneticKernel y z t) = fun z ↦
      N * Real.exp (a + b0 * z 0 + b1 * z 1 + b2 * z 2 -
        (c0 / 2) * (z 0 ^ 2 + z 1 ^ 2) - (c2 / 2) * z 2 ^ 2) := by
    ext z
    dsimp only [N, a, b0, b1, b2, c0, c2]
    unfold euclMagneticKernel classicalAction classicalAction₁ classicalAction₂
    congr 2
    ring
  have hsp := spatial_derivatives_exp_quad x N a b0 b1 b2 c0 c2
  rw [← hfn] at hsp
  have hpde1 : deriv (euclMagneticKernel y x) t =
      (1 / 2 : ℝ) * laplacian (fun z ↦ euclMagneticKernel y z t) x -
        inner ℝ (bareVecPot x) (grad (fun z ↦ euclMagneticKernel y z t) x) +
        (1 / 2 : ℝ) * ‖bareVecPot x‖ ^ 2 * euclMagneticKernel y x t := by
    rw [(hasDerivAt_euclMagneticKernel_time y x ht hsin).deriv, hsp.2, inner_eq_coord, hsp.1,
      bareVecPot_apply_zero, bareVecPot_apply_one, bareVecPot_apply_two,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, normSq_eq_coord,
      bareVecPot_apply_zero, bareVecPot_apply_one, bareVecPot_apply_two]
    dsimp only [b0, b1, b2, c0, c2]
    ring
  exact ⟨hpde1, hpde1.trans (neg_bareEuclHamiltonian_bareVecPot _ x).symm⟩

private lemma cot_pi_div_two_eq_zero : Real.cot (Real.pi / 2) = 0 := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num

/-- Sign check for Section 6.3.2, Remark 6 of `arXiv:2302.10154v5`: the printed middle expression
$-\frac{1}{2}\Delta k + \vec{A}\cdot\vec{\nabla}k - \frac{1}{2}\|\vec{A}\|^2 k$ has the
opposite sign to $-H_{\mathrm{Eucl}} k$ and does not equal $\partial_t k$. -/
theorem errata_remark5_middle_sign :
    deriv (euclMagneticKernel 0 0) (Real.pi / 2) ≠
      -(1 / 2 : ℝ) * laplacian (fun z ↦ euclMagneticKernel 0 z (Real.pi / 2)) 0 +
        inner ℝ (bareVecPot 0) (grad (fun z ↦ euclMagneticKernel 0 z (Real.pi / 2)) 0) -
        (1 / 2 : ℝ) * ‖bareVecPot 0‖ ^ 2 * euclMagneticKernel 0 0 (Real.pi / 2) := by
  have hpi2 : 0 < Real.pi / 2 := Real.pi_div_two_pos
  have hsin : Real.sin (Real.pi / 2) ≠ 0 := by simp
  have hpde := (euclMagneticKernel_solves_pde 0 0 hpi2 hsin).1
  have hdt : deriv (euclMagneticKernel 0 0) (Real.pi / 2) =
      -(1 / Real.pi) * euclMagneticKernel 0 0 (Real.pi / 2) := by
    rw [(hasDerivAt_euclMagneticKernel_time 0 0 hpi2 hsin).deriv]
    simp only [cot_pi_div_two_eq_zero]
    ring
  have hk_pos : 0 < euclMagneticKernel 0 0 (Real.pi / 2) := by
    unfold euclMagneticKernel classicalAction classicalAction₁ classicalAction₂
    simp only [Real.sin_pi_div_two, cot_pi_div_two_eq_zero]
    positivity
  intro h
  linarith [show -(1 / Real.pi) * euclMagneticKernel 0 0 (Real.pi / 2) < 0 by
    have : 0 < 1 / Real.pi := by positivity
    nlinarith]

/-- Phase-free Euclidean magnetic kernel omitting the magnetic area phase term
$-x_1 y_2 + x_2 y_1$. -/
noncomputable def zambriniKernel (y x : Vec3) (t : ℝ) : ℝ :=
  (1 / (2 * Real.pi * Real.sin t)) * (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) *
    Real.exp (-(1 / 2) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) * Real.cot t -
      (y 2 - x 2) ^ 2 / (2 * t))

/-- Zambrini's phase-free kernel fails both $\partial_t k = \frac{1}{2}(\vec{\nabla} - \vec{A})^2 k$
and $\partial_t k = \frac{1}{2}(\vec{\nabla} + \vec{A})^2 k$. -/
theorem zambrini_kernel_fails_pde :
    deriv (zambriniKernel (vec3 1 0 0) (vec3 1 0 0)) (Real.pi / 2) ≠
        -bareEuclHamiltonian bareVecPot
          (fun z ↦ zambriniKernel (vec3 1 0 0) z (Real.pi / 2)) (vec3 1 0 0) ∧
      deriv (zambriniKernel (vec3 1 0 0) (vec3 1 0 0)) (Real.pi / 2) ≠
        -bareEuclHamiltonianAdj bareVecPot
          (fun z ↦ zambriniKernel (vec3 1 0 0) z (Real.pi / 2)) (vec3 1 0 0) := by
  let x₀ := vec3 1 0 0
  let t₀ := Real.pi / 2
  have hpi2 : 0 < t₀ := Real.pi_div_two_pos
  have hsin : Real.sin t₀ ≠ 0 := by simp [t₀]
  have hsame : ∀ s, zambriniKernel x₀ x₀ s = euclMagneticKernel 0 0 s := by
    intro s
    unfold zambriniKernel euclMagneticKernel classicalAction classicalAction₁ classicalAction₂
    simp [x₀]
  have hdt : deriv (zambriniKernel x₀ x₀) t₀ = -(1 / Real.pi) * zambriniKernel x₀ x₀ t₀ := by
    have heq : zambriniKernel x₀ x₀ = euclMagneticKernel 0 0 := funext hsame
    rw [heq, (hasDerivAt_euclMagneticKernel_time 0 0 hpi2 hsin).deriv, ← hsame t₀]
    simp only [t₀, cot_pi_div_two_eq_zero]
    ring
  let N := (1 / (2 * Real.pi * Real.sin t₀)) * (1 / (2 * Real.pi * t₀)) ^ ((1 : ℝ) / 2)
  have hfn : (fun z ↦ zambriniKernel x₀ z t₀) = fun z ↦
      N * Real.exp (0 + 0 * z 0 + 0 * z 1 + 0 * z 2 -
        (0 / 2) * (z 0 ^ 2 + z 1 ^ 2) - ((1 / t₀) / 2) * z 2 ^ 2) := by
    ext z
    dsimp only [N, t₀, x₀]
    unfold zambriniKernel
    simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two, cot_pi_div_two_eq_zero]
    congr 2
    ring
  have hsp := spatial_derivatives_exp_quad x₀ N 0 0 0 0 0 (1 / t₀)
  rw [← hfn] at hsp
  have hk_pos : 0 < zambriniKernel x₀ x₀ t₀ := by
    rw [hsame]
    unfold euclMagneticKernel classicalAction classicalAction₁ classicalAction₂
    simp only [t₀, Real.sin_pi_div_two, cot_pi_div_two_eq_zero]
    positivity
  have hham1 : -bareEuclHamiltonian bareVecPot (fun z ↦ zambriniKernel x₀ z t₀) x₀ =
      (-(1 / Real.pi) + 1 / 2) * zambriniKernel x₀ x₀ t₀ := by
    rw [neg_bareEuclHamiltonian_bareVecPot, hsp.2, inner_eq_coord, hsp.1, normSq_eq_coord]
    simp [x₀, t₀]
    ring
  have hham2 : -bareEuclHamiltonianAdj bareVecPot (fun z ↦ zambriniKernel x₀ z t₀) x₀ =
      (-(1 / Real.pi) + 1 / 2) * zambriniKernel x₀ x₀ t₀ := by
    rw [neg_bareEuclHamiltonianAdj_bareVecPot, hsp.2, inner_eq_coord, hsp.1, normSq_eq_coord]
    simp [x₀, t₀]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdt, hham1]
    intro h
    linarith
  · rw [hdt, hham2]
    intro h
    linarith

/-! ### Main Section 6 Probabilistic Obstruction Theorem -/

private lemma sin_neg_of_pi_lt_lt_two_pi {t : ℝ} (ht1 : Real.pi < t) (ht2 : t < 2 * Real.pi) :
    Real.sin t < 0 := by
  have hpos : 0 < Real.sin (t - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at hpos
  linarith

private lemma half_sq_le_exp_of_pos {u : ℝ} (hu : 0 < u) : u ^ 2 / 2 ≤ Real.exp u := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma exp_neg_classicalAction_split (x y : Vec3) (t : ℝ) :
    Real.exp (-classicalAction x y t) =
      Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
        Real.exp (-((1 / 2 : ℝ) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)) * Real.cot t) *
        Real.exp (-((y 2 - x 2) ^ 2 / (2 * t))) := by
  rw [← Real.exp_add, ← Real.exp_add]
  unfold classicalAction classicalAction₁ classicalAction₂
  congr 1
  ring

/-- For every $t \in (\pi, 2\pi)$, the Euclidean magnetic kernel at coinciding endpoints is
strictly negative, violating non-negativity of a transition probability density. -/
theorem euclMagneticKernel_neg_on_interval {t : ℝ} (ht1 : Real.pi < t) (ht2 : t < 2 * Real.pi) :
    euclMagneticKernel 0 0 t < 0 := by
  have hsin : Real.sin t < 0 := sin_neg_of_pi_lt_lt_two_pi ht1 ht2
  have hpre : 1 / (2 * Real.pi * Real.sin t) < 0 :=
    div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg Real.two_pi_pos hsin)
  have ht_pos : 0 < t := lt_trans Real.pi_pos ht1
  have hpow : 0 < (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  unfold euclMagneticKernel
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpre hpow) (Real.exp_pos _)

/-- Concrete evaluation at $t = 3\pi/2$: $k_{\mathrm{Eucl}}(0, 0, 3\pi/2) < 0$. -/
theorem euclMagneticKernel_neg_three_pi_div_two :
    euclMagneticKernel 0 0 (3 * Real.pi / 2) < 0 :=
  euclMagneticKernel_neg_on_interval (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma sin_neg_and_cos_le_neg_half_right {t : ℝ}
    (ht1 : Real.pi < t) (ht2 : t < Real.pi + Real.pi / 4) :
    Real.sin t < 0 ∧ Real.cos t ≤ -(1 / 2) := by
  refine ⟨sin_neg_of_pi_lt_lt_two_pi ht1 (by linarith [Real.pi_pos]), ?_⟩
  rw [show Real.cos t = -Real.cos (t - Real.pi) by rw [Real.cos_sub_pi]; ring]
  have hle : Real.cos (Real.pi / 3) ≤ Real.cos (t - Real.pi) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_three] at hle
  linarith

private lemma sin_pos_and_cos_le_neg_half_left {t : ℝ}
    (ht1 : Real.pi - Real.pi / 4 < t) (ht2 : t < Real.pi) :
    0 < Real.sin t ∧ Real.cos t ≤ -(1 / 2) := by
  refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) ht2, ?_⟩
  rw [show Real.cos t = -Real.cos (Real.pi - t) by rw [Real.cos_pi_sub]; ring]
  have hle : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi - t) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  rw [Real.cos_pi_div_three] at hle
  linarith

/-- Collapse of the Euclidean magnetic kernel to zero as $t \to \pi^+$ whenever
$(y_1 - x_1)^2 + (y_2 - x_2)^2 > 0$, showing that the singular exponent $-\frac{1}{2}r^2\cot t$
overwhelms the $(2\pi \sin t)^{-1}$ prefactor. -/
theorem euclMagneticKernel_tendsto_zero_pi_right (y x : Vec3)
    (hxy : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) :
    Filter.Tendsto (fun t ↦ euclMagneticKernel y x t)
      (nhdsWithin Real.pi (Set.Ioi Real.pi)) (nhds 0) := by
  let c := (1 / 2 : ℝ) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
  have hc : 0 < c := by dsimp [c]; linarith
  let M := Real.exp (-(x 0 * y 1 - x 1 * y 0)) * (1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ᶠ t in nhdsWithin Real.pi (Set.Ioi Real.pi),
      ‖euclMagneticKernel y x t‖ ≤ (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin t) := by
    have hIoo : Set.Ioo Real.pi (Real.pi + Real.pi / 4) ∈
        nhdsWithin Real.pi (Set.Ioi Real.pi) :=
      Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
    filter_upwards [hIoo] with t ht
    obtain ⟨hsin, hcos⟩ := sin_neg_and_cos_le_neg_half_right ht.1 ht.2
    have hnsin : 0 < -Real.sin t := neg_pos.mpr hsin
    have ht_pi : Real.pi < t := ht.1
    have ht_pos : 0 < t := lt_trans Real.pi_pos ht_pi
    have hpow_le : (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) ≤
        (1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])) (by norm_num)
    have hdz : Real.exp (-((y 2 - x 2) ^ 2 / (2 * t))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (y 2 - x 2) ^ 2 / (2 * t) := by positivity
      linarith
    let u := c / (2 * (-Real.sin t))
    have hu : 0 < u := by positivity
    have hcot_le : -c * Real.cot t ≤ -u := by
      rw [Real.cot_eq_cos_div_sin,
        show -c * (Real.cos t / Real.sin t) = -(c * ((-Real.cos t) / (-Real.sin t))) by ring]
      have h2 : 1 / (2 * (-Real.sin t)) ≤ (-Real.cos t) / (-Real.sin t) := by
        rw [div_le_div_iff₀ (by positivity) hnsin]
        nlinarith
      have h3 : u ≤ c * ((-Real.cos t) / (-Real.sin t)) := by
        calc
          u = c * (1 / (2 * (-Real.sin t))) := by dsimp only [u]; ring
          _ ≤ c * ((-Real.cos t) / (-Real.sin t)) :=
            mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
      linarith
    have hexp_cot : Real.exp (-c * Real.cot t) ≤ 8 * (-Real.sin t) ^ 2 / c ^ 2 := by
      have h1 : Real.exp (-c * Real.cot t) ≤ Real.exp (-u) := Real.exp_le_exp.mpr hcot_le
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ :=
        inv_anti₀ (by positivity) (half_sq_le_exp_of_pos hu)
      have h3 : (u ^ 2 / 2)⁻¹ = 8 * (-Real.sin t) ^ 2 / c ^ 2 := by
        dsimp only [u]; field_simp [ne_of_gt hc, ne_of_gt hnsin]; ring
      linarith
    rw [Real.norm_eq_abs, abs_of_nonpos]
    · unfold euclMagneticKernel
      rw [exp_neg_classicalAction_split,
        show 1 / (2 * Real.pi * Real.sin t) = -(1 / (2 * Real.pi * (-Real.sin t))) by ring]
      have hterm1 : (1 / (2 * Real.pi * (-Real.sin t))) * Real.exp (-c * Real.cot t) ≤
          (4 / (Real.pi * c ^ 2)) * (-Real.sin t) := by
        calc
          (1 / (2 * Real.pi * (-Real.sin t))) * Real.exp (-c * Real.cot t)
              ≤ (1 / (2 * Real.pi * (-Real.sin t))) * (8 * (-Real.sin t) ^ 2 / c ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_cot (by positivity)
          _ = (4 / (Real.pi * c ^ 2)) * (-Real.sin t) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hnsin, ne_of_gt hc]; ring
      have h_all :
          (1 / (2 * Real.pi * (-Real.sin t))) *
            ((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) *
            (Real.exp (-(x 0 * y 1 - x 1 * y 0)) * Real.exp (-c * Real.cot t) *
              Real.exp (-((y 2 - x 2) ^ 2 / (2 * t)))) ≤
          (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin t) := by
        calc
          (1 / (2 * Real.pi * (-Real.sin t))) *
              ((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) *
              (Real.exp (-(x 0 * y 1 - x 1 * y 0)) * Real.exp (-c * Real.cot t) *
                Real.exp (-((y 2 - x 2) ^ 2 / (2 * t))))
              ≤ (1 / (2 * Real.pi * (-Real.sin t))) *
                  ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
                  (Real.exp (-(x 0 * y 1 - x 1 * y 0)) * Real.exp (-c * Real.cot t) * 1) := by
                gcongr
          _ = M * ((1 / (2 * Real.pi * (-Real.sin t))) * Real.exp (-c * Real.cot t)) := by
                dsimp only [M]; ring
          _ ≤ M * ((4 / (Real.pi * c ^ 2)) * (-Real.sin t)) :=
                mul_le_mul_of_nonneg_left hterm1 hM
          _ = (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin t) := by ring
      dsimp only [c] at h_all
      linarith
    · unfold euclMagneticKernel
      have hpre : 1 / (2 * Real.pi * Real.sin t) < 0 :=
        div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg Real.two_pi_pos hsin)
      have hp : 0 < (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      exact le_of_lt (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpre hp) (Real.exp_pos _))
  have hlim : Filter.Tendsto (fun t ↦ (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin t))
      (nhdsWithin Real.pi (Set.Ioi Real.pi)) (nhds 0) := by
    have hcont : Continuous (fun t ↦ (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin t)) := by fun_prop
    have h0 : (M * (4 / (Real.pi * c ^ 2))) * (-Real.sin Real.pi) = 0 := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbound hlim

/-- Left-hand blowup $\lim_{t \to \pi^-} k_{\mathrm{Eucl}}(\vec{y}, \vec{x}, t) = +\infty$
whenever $(y_1 - x_1)^2 + (y_2 - x_2)^2 > 0$. -/
theorem euclMagneticKernel_tendsto_atTop_pi_left (y x : Vec3)
    (hxy : 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) :
    Filter.Tendsto (fun t ↦ euclMagneticKernel y x t)
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop := by
  let c := (1 / 2 : ℝ) * ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2)
  have hc : 0 < c := by dsimp [c]; linarith
  let m := Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
    (1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2) *
    Real.exp (-((y 2 - x 2) ^ 2 / Real.pi))
  have hm : 0 < m := by positivity
  have hlow : ∀ᶠ t in nhdsWithin Real.pi (Set.Iio Real.pi),
      (m * (c ^ 2 / (16 * Real.pi))) * ((Real.sin t)⁻¹ ^ 3) ≤ euclMagneticKernel y x t := by
    have hIoo : Set.Ioo (Real.pi - Real.pi / 4) Real.pi ∈
        nhdsWithin Real.pi (Set.Iio Real.pi) :=
      Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
    filter_upwards [hIoo] with t ht
    obtain ⟨hsin, hcos⟩ := sin_pos_and_cos_le_neg_half_left ht.1 ht.2
    have ht_gt : Real.pi / 2 < t := by linarith [ht.1, Real.pi_pos]
    have ht_lt : t < Real.pi := ht.2
    have ht_pos : 0 < t := by linarith [ht.1, Real.pi_pos]
    have hpow_ge : (1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2) ≤
        (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity)
        (one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])) (by norm_num)
    have hdz_ge : Real.exp (-((y 2 - x 2) ^ 2 / Real.pi)) ≤
        Real.exp (-((y 2 - x 2) ^ 2 / (2 * t))) := by
      rw [Real.exp_le_exp]
      have hdiv : (y 2 - x 2) ^ 2 / (2 * t) ≤ (y 2 - x 2) ^ 2 / Real.pi :=
        div_le_div_of_nonneg_left (sq_nonneg _) Real.pi_pos (by linarith [ht.1, Real.pi_pos])
      linarith
    let u := c / (2 * Real.sin t)
    have hu : 0 < u := by positivity
    have hcot_ge : u ≤ -c * Real.cot t := by
      rw [Real.cot_eq_cos_div_sin,
        show -c * (Real.cos t / Real.sin t) = c * ((-Real.cos t) / Real.sin t) by ring]
      have h2 : 1 / (2 * Real.sin t) ≤ (-Real.cos t) / Real.sin t := by
        rw [div_le_div_iff₀ (by positivity) hsin]
        nlinarith
      calc
        u = c * (1 / (2 * Real.sin t)) := by dsimp only [u]; ring
        _ ≤ c * ((-Real.cos t) / Real.sin t) :=
          mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
    have hexp_cot : c ^ 2 / (8 * Real.sin t ^ 2) ≤ Real.exp (-c * Real.cot t) := by
      have h1 : Real.exp u ≤ Real.exp (-c * Real.cot t) := Real.exp_le_exp.mpr hcot_ge
      have h2 : u ^ 2 / 2 = c ^ 2 / (8 * Real.sin t ^ 2) := by dsimp only [u]; ring
      linarith [half_sq_le_exp_of_pos hu]
    unfold euclMagneticKernel
    rw [exp_neg_classicalAction_split]
    have hterm1 : (c ^ 2 / (16 * Real.pi)) * ((Real.sin t)⁻¹ ^ 3) ≤
        (1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t) := by
      calc
        (c ^ 2 / (16 * Real.pi)) * ((Real.sin t)⁻¹ ^ 3)
            = (1 / (2 * Real.pi * Real.sin t)) * (c ^ 2 / (8 * Real.sin t ^ 2)) := by
              field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsin]; ring
        _ ≤ (1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t) :=
              mul_le_mul_of_nonneg_left hexp_cot (by positivity)
    have hstep1 :
        (m * (c ^ 2 / (16 * Real.pi))) * ((Real.sin t)⁻¹ ^ 3) ≤
          (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
              ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
              Real.exp (-((y 2 - x 2) ^ 2 / Real.pi))) *
            ((1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t)) := by
      dsimp only [m]
      calc
        (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
              ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
              Real.exp (-((y 2 - x 2) ^ 2 / Real.pi)) * (c ^ 2 / (16 * Real.pi))) *
            ((Real.sin t)⁻¹ ^ 3)
            = (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
                ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
                Real.exp (-((y 2 - x 2) ^ 2 / Real.pi))) *
              ((c ^ 2 / (16 * Real.pi)) * ((Real.sin t)⁻¹ ^ 3)) := by ring
        _ ≤ (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
                ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
                Real.exp (-((y 2 - x 2) ^ 2 / Real.pi))) *
              ((1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t)) :=
              mul_le_mul_of_nonneg_left hterm1 (by positivity)
    have hstep2 :
        (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
              ((1 / (2 * Real.pi * Real.pi)) ^ ((1 : ℝ) / 2)) *
              Real.exp (-((y 2 - x 2) ^ 2 / Real.pi))) *
            ((1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t)) ≤
          (1 / (2 * Real.pi * Real.sin t)) * ((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) *
            (Real.exp (-(x 0 * y 1 - x 1 * y 0)) * Real.exp (-c * Real.cot t) *
              Real.exp (-((y 2 - x 2) ^ 2 / (2 * t)))) := by
      have hcomm :
          (1 / (2 * Real.pi * Real.sin t)) * ((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) *
              (Real.exp (-(x 0 * y 1 - x 1 * y 0)) * Real.exp (-c * Real.cot t) *
                Real.exp (-((y 2 - x 2) ^ 2 / (2 * t)))) =
            (Real.exp (-(x 0 * y 1 - x 1 * y 0)) *
                ((1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2)) *
                Real.exp (-((y 2 - x 2) ^ 2 / (2 * t)))) *
              ((1 / (2 * Real.pi * Real.sin t)) * Real.exp (-c * Real.cot t)) := by ring
      rw [hcomm]
      gcongr
    dsimp only [c] at hstep1 hstep2
    exact le_trans hstep1 hstep2
  have hsin_gt0 : Filter.Tendsto Real.sin
      (nhdsWithin Real.pi (Set.Iio Real.pi)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h0 : Real.sin Real.pi = 0 := Real.sin_pi
      rw [← h0]
      exact Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : Real.pi - Real.pi / 4 < Real.pi)]
        with t ht
      exact (sin_pos_and_cos_le_neg_half_left ht.1 ht.2).1
  have hinv_atTop : Filter.Tendsto (fun t ↦ (Real.sin t)⁻¹)
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_gt0
  have hinv3_atTop : Filter.Tendsto (fun t ↦ (Real.sin t)⁻¹ ^ 3)
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hinv_atTop
  have hscaled : Filter.Tendsto (fun t ↦ (m * (c ^ 2 / (16 * Real.pi))) * ((Real.sin t)⁻¹ ^ 3))
      (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop :=
    hinv3_atTop.const_mul_atTop (by positivity)
  exact Filter.tendsto_atTop_mono' _ hlow hscaled

/-- Main obstruction theorem: the Euclidean magnetic kernel $k_{\mathrm{Eucl}}(\vec{y}, \vec{x}, t)$
cannot be interpreted as the transition probability density of a Markovian diffusion process, as it
takes strictly negative values on $(\pi, 2\pi)$ and exhibits singular collapse/blowup across
$t = \pi$ for all distinct planar positions. -/
theorem euclMagneticKernel_not_transition_pdf :
    (∀ t ∈ Set.Ioo Real.pi (2 * Real.pi), euclMagneticKernel 0 0 t < 0) ∧
      (∀ x y : Vec3, 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 →
        Filter.Tendsto (fun t ↦ euclMagneticKernel y x t)
          (nhdsWithin Real.pi (Set.Ioi Real.pi)) (nhds 0)) ∧
      (∀ x y : Vec3, 0 < (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 →
        Filter.Tendsto (fun t ↦ euclMagneticKernel y x t)
          (nhdsWithin Real.pi (Set.Iio Real.pi)) Filter.atTop) :=
  ⟨fun _ ht ↦ euclMagneticKernel_neg_on_interval ht.1 ht.2,
    fun x y hxy ↦ euclMagneticKernel_tendsto_zero_pi_right y x hxy,
    fun x y hxy ↦ euclMagneticKernel_tendsto_atTop_pi_left y x hxy⟩

/-- Bridge theorem identifying `bareEuclHamiltonian A f x` with `euclHamMinus A f x`
from `FokkerPlanck.lean` for any $C^2$ function `f` and differentiable `A`. -/
theorem bareEuclHamiltonian_eq_euclHamMinus {A : Vec3 → Vec3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x) :
    bareEuclHamiltonian A f x = euclHamMinus A f x := by
  rw [bareEuclHamiltonian, euclHamMinus_def, euclMagSqMinus_eq hf hA0 hA1 hA2]
  ring

/-- Bridge theorem identifying `bareEuclHamiltonianAdj A f x` with `euclHamPlus A f x`
from `FokkerPlanck.lean` for any $C^2$ function `f` and differentiable `A`. -/
theorem bareEuclHamiltonianAdj_eq_euclHamPlus {A : Vec3 → Vec3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x)
    (hA0 : DifferentiableAt ℝ (fun y ↦ A y 0) x)
    (hA1 : DifferentiableAt ℝ (fun y ↦ A y 1) x)
    (hA2 : DifferentiableAt ℝ (fun y ↦ A y 2) x) :
    bareEuclHamiltonianAdj A f x = euclHamPlus A f x := by
  rw [bareEuclHamiltonianAdj, bareEuclHamiltonian_eq_euclHamMinus hf hA0.fun_neg hA1.fun_neg
    hA2.fun_neg, euclHamMinus_def, euclHamPlus_def, euclMagSqPlus_eq_euclMagSqMinus_neg]

/-- Periodic sign negativity: for every integer period $k \in \mathbb{N}$ and every
$t \in ((2k + 1)\pi, (2k + 2)\pi)$, $k_{\mathrm{Eucl}}(0, 0, t) < 0$. -/
theorem euclMagneticKernel_neg_periodic (k : ℕ) {t : ℝ}
    (ht1 : ((2 * k + 1 : ℕ) : ℝ) * Real.pi < t)
    (ht2 : t < ((2 * k + 2 : ℕ) : ℝ) * Real.pi) :
    euclMagneticKernel 0 0 t < 0 := by
  have hshift : Real.sin t = Real.sin (t - (k : ℝ) * (2 * Real.pi)) :=
    (Real.sin_sub_nat_mul_two_pi t k).symm
  have hlow : Real.pi < t - (k : ℝ) * (2 * Real.pi) := by
    push_cast at ht1; linarith
  have hhigh : t - (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by
    push_cast at ht2; linarith
  have hsin : Real.sin t < 0 := by
    rw [hshift]; exact sin_neg_of_pi_lt_lt_two_pi hlow hhigh
  have hpre : 1 / (2 * Real.pi * Real.sin t) < 0 :=
    div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg Real.two_pi_pos hsin)
  have ht_pos : 0 < t := by
    have hk0 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by positivity
    linarith
  have hpow : 0 < (1 / (2 * Real.pi * t)) ^ ((1 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [euclMagneticKernel]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hpre hpow) (Real.exp_pos _)

end Papers.arxiv_2302_10154
