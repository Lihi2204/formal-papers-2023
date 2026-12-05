module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2310_08969.InvariancePrinciple
public import Papers.arxiv_2310_08969.IteratedCommutators
public import Papers.arxiv_2310_08969.ModifiedSplitting
public import Papers.arxiv_2310_08969.SplittingMethods

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Spectral Discretisation, Exact Gaussian and Bernoulli Flows, and Parabolic Sub-Splitting

This module formalizes the remaining analytical results in Sections 5 and 6 of Blanes, Casas,
González, and Thalhammer (`arXiv:2310.08969`) on `EuclideanSpace ℝ (Fin d)` under standard Lean
axioms:

## Main declarations

* `gpe_modified_rhs_eq_modPotF`: algebraic equivalence
  $\beta_1 F_2(v) + \beta_2 \tau^2 G_2(v) = -\mathrm{i} f(v) v$ connecting Section 4's iterated
  commutator `iteratedCommutatorGPE` to Section 5's modified potential `modPotF`.
* `fourierEigenvalFirst`, `fourierEigenvalLaplacian`, `fourierBasisFun`,
  `fourierBasisFun_periodic`, `lineDeriv_fourierBasisFun`, `laplacian_fourierBasisFun`,
  `fourierLinearMode`, `hasDerivAt_fourierLinearMode`, and
  `hasDerivAt_fourierLinearSuperposition`: Fourier spectral eigenfunctions $\mathcal{F}_m$ on
  $[-a, a]^d$, eigenvalue equations $\nabla \mathcal{F}_m = \mu_m \mathcal{F}_m$ and
  $\Delta \mathcal{F}_m = \lambda_m \mathcal{F}_m$, and exact spectral flow for the linear
  subproblem $\partial_t u_1 = c \alpha \Delta u_1$ (Section 6, Implementation (i)–(iii)).
* `gaussianInitialState`, `polyPotential2`, `polyPotential4`, `laplacian_gaussianInitialState`,
  `laplacian_polyPotential2`, `gradPair_polyPotential2`, `laplacian_polyPotential4`,
  `gaussian_harmonic_exact_solution`, `gaussian_harmonic_gpe_exact`, and
  `parabolic_gaussian_formula_counterexample`: Gaussian initial state and polynomial test
  potentials ($q \in \{2, 4\}$), exact harmonic-trap evolution
  $u(x, t) = \mathrm{e}^{-d c t} u_0(x)$, and a genuine counterexample documenting the sign error
  in line 818 for the parabolic case ($c = 1, C_0 = -1$).
* `gpeEnergyIntegrand`, `gpeEnergy`, and `gpeEnergyDeviation`: the Gross--Pitaevskii energy
  functional $E(t_n)$ and minimal-energy deviation from `\eqref{eq:Energy}` (lines 830–839).
* `parabolicStrangSubStep`, `parabolic_strang_substep_fourth_order_poly`,
  `parabolic_strang_substep_fourth_order`, `parabolicNonlinearExactFlow`,
  `parabolicNonlinearExactFlow_zero`, `hasDerivAt_parabolicNonlinearExactFlow_ne`,
  `hasDerivAt_parabolicNonlinearExactFlow_eq_zero`, `parabolicEulerDoubleCommutatorStep`, and
  `parabolicModifiedAdaptedStep`: fourth-order polynomial Strang sub-splitting
  $\mathrm{e}^{\tau(B + \tau^2 C)} = \mathrm{e}^{\frac{1}{2}\tau B} \mathrm{e}^{\tau^3 C}
  \mathrm{e}^{\frac{1}{2}\tau B} + \mathcal{O}(\tau^5)$, exact piecewise Bernoulli ODE flow for
  $\partial_t u = (V + \vartheta |u|^2) u$, and Euler/Strang adapted parabolic integrator
  (Section 6, Computational cost (ii), lines 852–881).

## Source correspondence

* Section 5, lines 600–602 & 721–725: `gpe_modified_rhs_eq_modPotF`.
* Section 6, Implementation (i)–(iii) (lines 742–790): `fourierBasisFun`,
  `lineDeriv_fourierBasisFun`, `laplacian_fourierBasisFun`, `hasDerivAt_fourierLinearMode`.
* Section 6, Numerical results (lines 803–820): `gaussianInitialState`, `polyPotential2`,
  `polyPotential4`, `gaussian_harmonic_exact_solution`,
  `parabolic_gaussian_formula_counterexample`.
* Section 6, Energy conservation `\eqref{eq:Energy}` (lines 830–840): `gpeEnergy`,
  `gpeEnergyDeviation`.
* Section 6, Computational cost (ii) (lines 852–881): `parabolic_strang_substep_fourth_order_poly`,
  `parabolic_strang_substep_fourth_order`, `parabolicNonlinearExactFlow`,
  `parabolicModifiedAdaptedStep`.

## Formalization Notes

* Line 818 of `DoubleCommmutator_GPE_Parabolic_October2023.tex` states that for the Gaussian initial
  state $u_0(x) = \mathrm{e}^{-\frac{1}{2}\|x\|^2}$ and quadratic potential $V(x) = C_0 \|x\|^2$
  with $\vartheta = 0$, the exact solution is $u(x, t) = \mathrm{e}^{d \bar{c} t} u_0(x)$. This
  holds for the Schrödinger case ($c = \mathrm{i}, \bar{c} = -\mathrm{i}, C_0 = 1$, where
  $d \bar{c} = -\mathrm{i} d = -d c$), but fails for the parabolic case ($c = 1, \bar{c} = 1,
  C_0 = -1$), where $\Delta u_0 + V u_0 = -d u_0$ gives exact solution $\mathrm{e}^{-d t} u_0(x)
  = \mathrm{e}^{-d c t} u_0(x)$ rather than $\mathrm{e}^{+d t} u_0(x)$. Formalized in
  `parabolic_gaussian_formula_counterexample` and `gaussian_harmonic_exact_solution` (see
  `Papers/arxiv_2310_08969/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian LineDeriv MeasureTheory

section ModifiedPotentialBridge

/-- Equivalence of the modified nonlinear vector field
$\beta_1 F_2(v)(x) + \beta_2 \tau^2 G_2(v)(x) = -\mathrm{i} f(v)(x) v(x)$ for the
Gross--Pitaevskii equation (`c = Complex.I`, lines 600–602 & 721–725). -/
theorem gpe_modified_rhs_eq_modPotF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ β₁ β₂ τ : ℝ) (v : E → ℂ) (x : E) :
    (β₁ : ℂ) * gpeParabolicOpF₂ Complex.I V ϑ v x +
      (β₂ : ℂ) * ((τ ^ 2 : ℝ) : ℂ) * iteratedCommutatorGPE V ϑ v x =
      -Complex.I * (modPotF V ϑ β₁ β₂ τ v x : ℂ) * v x := by
  have hstarI : star Complex.I = -Complex.I := by
    simp
  rw [gpeParabolicOpF₂_eq_normSq, iteratedCommutatorGPE_def, tildeG₂₁_def, tildeG₂₂_def,
    modPotF_def, invF₁_def, invF₂_def, invG₆_def, invG₅_def, invG₁_def, invG₂_def, invG₃_def,
    invG₄_def, hstarI]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

end ModifiedPotentialBridge

section FourierSpectralDiscretisation

/-- Purely imaginary first-derivative Fourier eigenvalue
$\mu_{m, j} = \frac{\mathrm{i} \pi m_j}{a}$ from line 761 of `arXiv:2310.08969`. -/
noncomputable def fourierEigenvalFirst {d : ℕ} (a : ℝ) (m : Fin d → ℤ) (j : Fin d) : ℂ :=
  Complex.I * (Real.pi : ℂ) * (m j : ℂ) / (a : ℂ)

/-- Definitional unfolding of `fourierEigenvalFirst`. -/
theorem fourierEigenvalFirst_def {d : ℕ} (a : ℝ) (m : Fin d → ℤ) (j : Fin d) :
    fourierEigenvalFirst a m j = Complex.I * (Real.pi : ℂ) * (m j : ℂ) / (a : ℂ) := by
  unfold fourierEigenvalFirst
  rfl

/-- Real Laplacian Fourier eigenvalue
$\lambda_m = -\frac{\pi^2 |m|^2}{a^2} = -\frac{\pi^2}{a^2} \sum_{j=1}^d m_j^2$ from line 762. -/
noncomputable def fourierEigenvalLaplacian {d : ℕ} (a : ℝ) (m : Fin d → ℤ) : ℝ :=
  -(Real.pi ^ 2 * ∑ j : Fin d, ((m j : ℝ) ^ 2)) / a ^ 2

/-- Definitional unfolding of `fourierEigenvalLaplacian`. -/
theorem fourierEigenvalLaplacian_def {d : ℕ} (a : ℝ) (m : Fin d → ℤ) :
    fourierEigenvalLaplacian a m = -(Real.pi ^ 2 * ∑ j : Fin d, ((m j : ℝ) ^ 2)) / a ^ 2 := by
  unfold fourierEigenvalLaplacian
  rfl

/-- $d$-dimensional Fourier basis function on $[-a, a]^d$ (line 760):
$$\mathcal{F}_m(x) = (2 a)^{-d/2} \prod_{j=1}^d
  \exp\!\left(\mathrm{i} \pi m_j \left(\frac{x_j}{a} + 1\right)\right).$$ -/
noncomputable def fourierBasisFun {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∏ j : Fin d, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) * ((x j : ℂ) / (a : ℂ) + 1))

/-- Definitional unfolding of `fourierBasisFun`. -/
theorem fourierBasisFun_def {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fourierBasisFun a m x =
      (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∏ j : Fin d, Complex.exp
          (Complex.I * (Real.pi : ℂ) * (m j : ℂ) * ((x j : ℂ) / (a : ℂ) + 1)) := by
  unfold fourierBasisFun
  rfl

private lemma hasDerivAt_ofReal_comp_id (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  have h : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  simpa using h

private lemma contDiff_finset_prod {E 𝕜 ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {n : WithTop ℕ∞}
    {s : Finset ι} {f : ι → E → 𝕜} (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert k s hk ih =>
    have heq : (fun x ↦ ∏ i ∈ insert k s, f i x) = fun x ↦ f k x * ∏ i ∈ s, f i x := by
      ext x
      exact Finset.prod_insert hk
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_fourierFactor {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x w : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
        ((((x + s • w) j : ℝ) : ℂ) / (a : ℂ) + 1)))
      (fourierEigenvalFirst a m j * (w j : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
          ((((x + t • w) j : ℝ) : ℂ) / (a : ℂ) + 1))) t := by
  have hcoord : HasDerivAt (fun s : ℝ ↦ (((x + s • w) j : ℝ) : ℂ)) (w j : ℂ) t := by
    have heq : (fun s : ℝ ↦ (((x + s • w) j : ℝ) : ℂ)) =
        fun s : ℝ ↦ (x j : ℂ) + (s : ℂ) * (w j : ℂ) := by
      ext s
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [heq]
    convert ((hasDerivAt_ofReal_comp_id t).mul_const (w j : ℂ)).const_add (x j : ℂ) using 1
    ring
  have harg : HasDerivAt
      (fun s : ℝ ↦ Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
        ((((x + s • w) j : ℝ) : ℂ) / (a : ℂ) + 1))
      (fourierEigenvalFirst a m j * (w j : ℂ)) t := by
    have h1 : HasDerivAt
        (fun s : ℝ ↦ (((x + s • w) j : ℝ) : ℂ) / (a : ℂ) + 1) ((w j : ℂ) / (a : ℂ)) t :=
      (hcoord.div_const (a : ℂ)).add_const 1
    convert h1.const_mul (Complex.I * (Real.pi : ℂ) * (m j : ℂ)) using 1
    rw [fourierEigenvalFirst_def]
    ring
  convert harg.cexp using 1
  ring

private lemma hasDerivAt_fourierProd {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x w : EuclideanSpace ℝ (Fin d)) (s : Finset (Fin d)) (t : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ ∏ j ∈ s, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
        ((((x + r • w) j : ℝ) : ℂ) / (a : ℂ) + 1)))
      ((∑ j ∈ s, fourierEigenvalFirst a m j * (w j : ℂ)) *
        ∏ j ∈ s, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
          ((((x + t • w) j : ℝ) : ℂ) / (a : ℂ) + 1))) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp [hasDerivAt_const]
  | @insert k s hk ih =>
    have heq :
        (fun r : ℝ ↦ ∏ j ∈ insert k s, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
          ((((x + r • w) j : ℝ) : ℂ) / (a : ℂ) + 1))) =
        fun r : ℝ ↦
          Complex.exp (Complex.I * (Real.pi : ℂ) * (m k : ℂ) *
            ((((x + r • w) k : ℝ) : ℂ) / (a : ℂ) + 1)) *
          ∏ j ∈ s, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
            ((((x + r • w) j : ℝ) : ℂ) / (a : ℂ) + 1)) := by
      ext r
      exact Finset.prod_insert hk
    rw [heq]
    convert (hasDerivAt_fourierFactor a m x w k t).mul ih using 1
    rw [Finset.sum_insert hk, Finset.prod_insert hk]
    ring

/-- Directional derivative of `fourierBasisFun` along any vector `w`. -/
theorem hasDerivAt_fourierBasisFun {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x w : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ fourierBasisFun a m (x + r • w))
      ((∑ j : Fin d, fourierEigenvalFirst a m j * (w j : ℂ)) *
        fourierBasisFun a m (x + t • w)) t := by
  have h := (hasDerivAt_fourierProd a m x w Finset.univ t).const_mul
    (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  rw [show (fun r : ℝ ↦ fourierBasisFun a m (x + r • w)) = fun r : ℝ ↦
      (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∏ j : Fin d, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
          ((((x + r • w) j : ℝ) : ℂ) / (a : ℂ) + 1)) from
    funext fun r ↦ fourierBasisFun_def a m _]
  refine h.congr_deriv ?_
  rw [fourierBasisFun_def]
  ring

/-- Periodicity of `fourierBasisFun` with period $2 a$ in every coordinate direction. -/
theorem fourierBasisFun_periodic {d : ℕ} {a : ℝ} (ha : a ≠ 0) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fourierBasisFun a m (x + (2 * a) • EuclideanSpace.single k 1) = fourierBasisFun a m x := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  rw [fourierBasisFun_def, fourierBasisFun_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    have hcoord :
        (((x + (2 * a) • EuclideanSpace.single j (1 : ℝ)) j : ℝ) : ℂ) / (a : ℂ) + 1 =
        ((x j : ℂ) / (a : ℂ) + 1) + 2 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [haC]
      ring
    rw [hcoord, mul_add, Complex.exp_add]
    have h2pi :
        Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) * 2) = 1 := by
      have harg : Complex.I * (Real.pi : ℂ) * (m j : ℂ) * 2 =
          (m j : ℤ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi, mul_one]
  · have hcoord : (x + (2 * a) • EuclideanSpace.single k (1 : ℝ)) j = x j := by
      simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hjk]
    rw [hcoord]

/-- Coordinate derivative eigenvalue equation $\partial_{x_k} \mathcal{F}_m(x) = \mu_{m, k}
\mathcal{F}_m(x)$ from line 761 of `arXiv:2310.08969`. -/
theorem lineDeriv_fourierBasisFun {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    lineDeriv ℝ (fourierBasisFun a m) x (EuclideanSpace.single k 1) =
      fourierEigenvalFirst a m k * fourierBasisFun a m x := by
  have hd := hasDerivAt_fourierBasisFun a m x (EuclideanSpace.single k 1) 0
  have hsum :
      (∑ j : Fin d, fourierEigenvalFirst a m j *
        ((EuclideanSpace.single k (1 : ℝ) j : ℝ) : ℂ)) =
      fourierEigenvalFirst a m k := by
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk
      simp [EuclideanSpace.single, hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, zero_smul, add_zero] at hd
  exact hd.deriv

/-- Differentiability of `fourierBasisFun` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_fourierBasisFun {d : ℕ} (a : ℝ) (m : Fin d → ℤ) :
    ContDiff ℝ ⊤ (fourierBasisFun a m) := by
  rw [show fourierBasisFun a m = fun x ↦ (((2 * a) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∏ j : Fin d, Complex.exp (Complex.I * (Real.pi : ℂ) * (m j : ℂ) *
        ((x j : ℂ) / (a : ℂ) + 1)) from funext fun _ ↦ fourierBasisFun_def _ _ _]
  refine contDiff_const.mul (contDiff_finset_prod fun j _ ↦ ?_)
  have hcoord : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ (x j : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact ((contDiff_const.mul ((hcoord.div_const (a : ℂ)).add contDiff_const))).cexp

/-- Laplacian eigenvalue equation
$\Delta \mathcal{F}_m(x) = \lambda_m \mathcal{F}_m(x)$ with $\lambda_m = -\frac{\pi^2 |m|^2}{a^2}$
from line 762 of `arXiv:2310.08969`. -/
theorem laplacian_fourierBasisFun {d : ℕ} (a : ℝ) (m : Fin d → ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fourierBasisFun a m) x =
      (fourierEigenvalLaplacian a m : ℂ) * fourierBasisFun a m x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h2 : ContDiff ℝ 2 (fourierBasisFun a m) := (contDiff_fourierBasisFun a m).of_le le_top
  rw [laplacian_eq_sum_lineDeriv b h2 x]
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j 1 := fun j ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hterm : ∀ j : Fin d,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (fourierBasisFun a m) y (b j)) x (b j) =
        (fourierEigenvalFirst a m j) ^ 2 * fourierBasisFun a m x := by
    intro j
    rw [hb_apply j]
    have hinner : (fun y ↦ lineDeriv ℝ (fourierBasisFun a m) y (EuclideanSpace.single j 1)) =
        fun y ↦ fourierEigenvalFirst a m j * fourierBasisFun a m y := by
      ext y
      exact lineDeriv_fourierBasisFun a m y j
    rw [hinner]
    have hd := (hasDerivAt_fourierBasisFun a m x (EuclideanSpace.single j 1) 0).const_mul
      (fourierEigenvalFirst a m j)
    have hsum :
        (∑ i : Fin d, fourierEigenvalFirst a m i *
          ((EuclideanSpace.single j (1 : ℝ) i : ℝ) : ℂ)) =
        fourierEigenvalFirst a m j := by
      rw [Finset.sum_eq_single j]
      · simp [EuclideanSpace.single]
      · intro i _ hij
        simp [EuclideanSpace.single, hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum, zero_smul, add_zero] at hd
    have hd' :
        lineDeriv ℝ (fun y ↦ fourierEigenvalFirst a m j * fourierBasisFun a m y) x
          (EuclideanSpace.single j 1) =
        fourierEigenvalFirst a m j * (fourierEigenvalFirst a m j * fourierBasisFun a m x) :=
      hd.deriv
    rw [hd']
    ring
  simp only [hterm, ← Finset.sum_mul, fourierEigenvalFirst_def, fourierEigenvalLaplacian_def]
  congr 1
  have hsq : ∀ j : Fin d,
      (Complex.I * (Real.pi : ℂ) * (m j : ℂ) / (a : ℂ)) ^ 2 =
      -(((Real.pi : ℂ) ^ 2 * (m j : ℂ) ^ 2) / (a : ℂ) ^ 2) := by
    intro j
    calc
      (Complex.I * (Real.pi : ℂ) * (m j : ℂ) / (a : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.pi : ℂ) ^ 2 * (m j : ℂ) ^ 2) / (a : ℂ) ^ 2 := by ring
      _ = (-1) * ((Real.pi : ℂ) ^ 2 * (m j : ℂ) ^ 2) / (a : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = -(((Real.pi : ℂ) ^ 2 * (m j : ℂ) ^ 2) / (a : ℂ) ^ 2) := by ring
  simp only [hsq, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sum, Complex.ofReal_intCast, neg_div]

/-- Exact spectral evolution of a single Fourier mode under the linear subproblem
$\partial_t u_1 = c \alpha \Delta u_1$ (lines 779–781 of `arXiv:2310.08969`). -/
noncomputable def fourierLinearMode {d : ℕ} (c α : ℂ) (a : ℝ) (m : Fin d → ℤ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (c * α * (t : ℂ) * (fourierEigenvalLaplacian a m : ℂ)) * fourierBasisFun a m x

/-- Definitional unfolding of `fourierLinearMode`. -/
theorem fourierLinearMode_def {d : ℕ} (c α : ℂ) (a : ℝ) (m : Fin d → ℤ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierLinearMode c α a m t x =
      Complex.exp (c * α * (t : ℂ) * (fourierEigenvalLaplacian a m : ℂ)) *
        fourierBasisFun a m x := by
  unfold fourierLinearMode
  rfl

/-- A single Fourier mode satisfies $\partial_t u_1(t, x) = c \alpha \Delta u_1(t, x)$ and
$u_1(0, x) = \mathcal{F}_m(x)$ (lines 779–781). -/
theorem hasDerivAt_fourierLinearMode {d : ℕ} (c α : ℂ) (a : ℝ) (m : Fin d → ℤ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ fourierLinearMode c α a m s x)
      (c * α * Δ (fourierLinearMode c α a m t) x) t ∧
    fourierLinearMode c α a m 0 x = fourierBasisFun a m x := by
  constructor
  · have harg : HasDerivAt
        (fun s : ℝ ↦ c * α * (s : ℂ) * (fourierEigenvalLaplacian a m : ℂ))
        (c * α * (fourierEigenvalLaplacian a m : ℂ)) t := by
      convert (((hasDerivAt_ofReal_comp_id t).const_mul (c * α)).mul_const
        (fourierEigenvalLaplacian a m : ℂ)) using 1
      ring
    have hd := (harg.cexp).mul_const (fourierBasisFun a m x)
    have hfun : fourierLinearMode c α a m t =
        (Complex.exp (c * α * (t : ℂ) * (fourierEigenvalLaplacian a m : ℂ))) •
          fourierBasisFun a m := by
      ext y
      simp [fourierLinearMode_def, smul_eq_mul]
    have h2 : ContDiffAt ℝ 2 (fourierBasisFun a m) x :=
      ((contDiff_fourierBasisFun a m).of_le le_top).contDiffAt
    have hlap : Δ (fourierLinearMode c α a m t) x =
        Complex.exp (c * α * (t : ℂ) * (fourierEigenvalLaplacian a m : ℂ)) *
          ((fourierEigenvalLaplacian a m : ℂ) * fourierBasisFun a m x) := by
      rw [hfun, InnerProductSpace.laplacian_smul _ h2, smul_eq_mul,
        laplacian_fourierBasisFun a m x]
    rw [show (fun s : ℝ ↦ fourierLinearMode c α a m s x) = fun s : ℝ ↦
        Complex.exp (c * α * (s : ℂ) * (fourierEigenvalLaplacian a m : ℂ)) *
          fourierBasisFun a m x from funext fun s ↦ fourierLinearMode_def c α a m s x]
    convert hd using 1
    rw [hlap]
    ring
  · simp [fourierLinearMode_def]

/-- Truncated finite Fourier superposition
$\sum_{m \in \mathcal{M}} \mathrm{e}^{c \alpha t \lambda_m} \tilde{u}_m \mathcal{F}_m(x)$
solving the linear subproblem (lines 787–788). -/
theorem hasDerivAt_fourierLinearSuperposition {d : ℕ} (c α : ℂ) (a : ℝ)
    (M : Finset (Fin d → ℤ)) (coeff : (Fin d → ℤ) → ℂ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun s : ℝ ↦ ∑ m ∈ M, coeff m * fourierLinearMode c α a m s x)
      (c * α * ∑ m ∈ M, coeff m * Δ (fourierLinearMode c α a m t) x) t := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ m ∈ M, coeff m * fourierLinearMode c α a m s x)
      (∑ m ∈ M, coeff m * (c * α * Δ (fourierLinearMode c α a m t) x)) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    exact (hasDerivAt_fourierLinearMode c α a m t x).1.const_mul (coeff m)
  convert hsum using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

end FourierSpectralDiscretisation

section GaussianAndPolynomialTests

/-- Gaussian initial state $u_0(x) = \exp(-\frac{1}{2}(x_1^2 + \dots + x_d^2))$
(line 806 of `arXiv:2310.08969`). -/
noncomputable def gaussianInitialState {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j) ^ 2)

/-- Definitional unfolding of `gaussianInitialState`. -/
theorem gaussianInitialState_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gaussianInitialState x = Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j) ^ 2) := by
  unfold gaussianInitialState
  rfl

/-- Quadratic polynomial test potential $V_2(x) = C_0 C_2 \sum_{j=1}^d x_j^2$ with $C_2 = 1$
(lines 811–812 of `arXiv:2310.08969`). -/
def polyPotential2 {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₀ * ∑ j : Fin d, (x j) ^ 2

/-- Definitional unfolding of `polyPotential2`. -/
theorem polyPotential2_def {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyPotential2 C₀ x = C₀ * ∑ j : Fin d, (x j) ^ 2 := by
  unfold polyPotential2
  rfl

/-- Quartic polynomial test potential $V_4(x) = C_0 C_4 \sum_{j=1}^d x_j^4$ with
$C_4 = \frac{1}{24}$ (lines 811–812 of `arXiv:2310.08969`). -/
noncomputable def polyPotential4 {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  C₀ * (1 / 24 : ℝ) * ∑ j : Fin d, (x j) ^ 4

/-- Definitional unfolding of `polyPotential4`. -/
theorem polyPotential4_def {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyPotential4 C₀ x = C₀ * (1 / 24 : ℝ) * ∑ j : Fin d, (x j) ^ 4 := by
  unfold polyPotential4
  rfl

private lemma single_coord_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    (x + s • EuclideanSpace.single k (1 : ℝ)) k = x k + s := by
  simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

private lemma sum_pow_add_single {d : ℕ} (q : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (k : Fin d) (s : ℝ) :
    ∑ j : Fin d, ((y + s • EuclideanSpace.single k (1 : ℝ)) j) ^ q =
      (y k + s) ^ q + ∑ j ∈ Finset.univ.erase k, (y j) ^ q := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), single_coord_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  simp [PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, hjk]

private lemma contDiff_gaussianInitialState {d : ℕ} :
    ContDiff ℝ ⊤ (gaussianInitialState (d := d)) := by
  rw [show gaussianInitialState (d := d) = fun x ↦
      Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin d, (x j) ^ 2) from
    funext fun _ ↦ gaussianInitialState_def _]
  refine (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)).exp
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow 2

private lemma hasDerivAt_gaussian_dir {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ gaussianInitialState (x + s • EuclideanSpace.single k (1 : ℝ)))
      (-((x + t • EuclideanSpace.single k (1 : ℝ)) k) *
        gaussianInitialState (x + t • EuclideanSpace.single k (1 : ℝ))) t := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j : Fin d, ((x + s • EuclideanSpace.single k (1 : ℝ)) j) ^ 2)
      (2 * (x + t • EuclideanSpace.single k (1 : ℝ)) k) t := by
    have hsplit :
        (fun s : ℝ ↦ ∑ j : Fin d, ((x + s • EuclideanSpace.single k (1 : ℝ)) j) ^ 2) =
        fun s : ℝ ↦ (x k + s) ^ 2 + ∑ j ∈ Finset.univ.erase k, (x j) ^ 2 := by
      ext s
      exact sum_pow_add_single 2 x k s
    rw [hsplit]
    have hlin : HasDerivAt (fun s : ℝ ↦ x k + s) 1 t := (hasDerivAt_id t).const_add (x k)
    convert (hlin.pow 2).add_const (∑ j ∈ Finset.univ.erase k, (x j) ^ 2) using 1
    rw [single_coord_self]
    ring
  have hexp := (hsum.const_mul (-(1 / 2 : ℝ))).exp
  rw [show (fun s : ℝ ↦ gaussianInitialState (x + s • EuclideanSpace.single k (1 : ℝ))) =
      fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) *
        ∑ j : Fin d, ((x + s • EuclideanSpace.single k (1 : ℝ)) j) ^ 2) from
    funext fun s ↦ gaussianInitialState_def _]
  convert hexp using 1
  rw [gaussianInitialState_def]
  ring

/-- Laplacian of the Gaussian initial state:
$\Delta u_0(x) = \big(\sum_{j=1}^d x_j^2 - d\big) u_0(x)$. -/
theorem laplacian_gaussianInitialState {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Δ (gaussianInitialState (d := d)) x =
      ((∑ j : Fin d, (x j) ^ 2) - (d : ℝ)) * gaussianInitialState x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h2 : ContDiff ℝ 2 (gaussianInitialState (d := d)) :=
    contDiff_gaussianInitialState.of_le le_top
  rw [laplacian_eq_sum_lineDeriv b h2 x]
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hterm : ∀ k : Fin d,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (gaussianInitialState (d := d)) y (b k)) x (b k) =
        ((x k) ^ 2 - 1) * gaussianInitialState x := by
    intro k
    rw [hb_apply k]
    have hinner :
        (fun y ↦ lineDeriv ℝ (gaussianInitialState (d := d)) y
          (EuclideanSpace.single k (1 : ℝ))) =
        fun y ↦ -(y k) * gaussianInitialState y := by
      ext y
      have hd := hasDerivAt_gaussian_dir y k 0
      rw [zero_smul, add_zero] at hd
      exact hd.deriv
    rw [hinner]
    have hcoord : HasDerivAt
        (fun s : ℝ ↦ -((x + s • EuclideanSpace.single k (1 : ℝ)) k)) (-1) 0 := by
      have heq : (fun s : ℝ ↦ -((x + s • EuclideanSpace.single k (1 : ℝ)) k)) =
          fun s : ℝ ↦ -x k - s := by
        ext s
        rw [single_coord_self]
        ring
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ -x k - s) (-1) 0 :=
        ((hasDerivAt_const (0 : ℝ) (-x k)).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
      exact hlin
    have hg0 := hasDerivAt_gaussian_dir x k 0
    rw [zero_smul, add_zero] at hg0
    have hprod : HasDerivAt
        (fun s : ℝ ↦ -((x + s • EuclideanSpace.single k (1 : ℝ)) k) *
          gaussianInitialState (x + s • EuclideanSpace.single k (1 : ℝ)))
        (((x k) ^ 2 - 1) * gaussianInitialState x) 0 := by
      refine (hcoord.fun_mul hg0).congr_deriv ?_
      rw [zero_smul, add_zero]
      ring
    exact hprod.deriv
  simp only [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Laplacian of the quadratic potential: $\Delta V_2(x) = 2 d C_0$. -/
theorem laplacian_polyPotential2 {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (polyPotential2 C₀) x = 2 * (d : ℝ) * C₀ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hV2 : ContDiff ℝ 2 (polyPotential2 (d := d) C₀) := by
    rw [show polyPotential2 (d := d) C₀ = fun y ↦ C₀ * ∑ j : Fin d, (y j) ^ 2 from
      funext fun y ↦ polyPotential2_def C₀ y]
    exact (contDiff_const.mul (ContDiff.sum fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow 2)).of_le le_top
  rw [laplacian_eq_sum_lineDeriv b hV2 x]
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hterm : ∀ k : Fin d,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (polyPotential2 C₀) y (b k)) x (b k) = 2 * C₀ := by
    intro k
    rw [hb_apply k]
    have hinner :
        (fun y ↦ lineDeriv ℝ (polyPotential2 C₀) y (EuclideanSpace.single k (1 : ℝ))) =
        fun y ↦ 2 * C₀ * y k := by
      ext y
      have hsplit :
          (fun s : ℝ ↦ polyPotential2 C₀ (y + s • EuclideanSpace.single k (1 : ℝ))) =
          fun s : ℝ ↦ C₀ * (((y k + s) ^ 2) + ∑ j ∈ Finset.univ.erase k, (y j) ^ 2) := by
        ext s
        rw [polyPotential2_def, sum_pow_add_single 2 y k s]
      have hd : HasDerivAt
          (fun s : ℝ ↦ polyPotential2 C₀ (y + s • EuclideanSpace.single k (1 : ℝ)))
          (2 * C₀ * y k) 0 := by
        rw [hsplit]
        have hlin : HasDerivAt (fun s : ℝ ↦ y k + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (y k)
        convert (((hlin.pow 2).add_const (∑ j ∈ Finset.univ.erase k, (y j) ^ 2)).const_mul C₀)
          using 1
        ring
      exact hd.deriv
    rw [hinner]
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ 2 * C₀ * (x + s • EuclideanSpace.single k (1 : ℝ)) k) (2 * C₀) 0 := by
      have heq : (fun s : ℝ ↦ 2 * C₀ * (x + s • EuclideanSpace.single k (1 : ℝ)) k) =
          fun s : ℝ ↦ 2 * C₀ * (x k + s) := by
        ext s
        rw [single_coord_self]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ x k + s) 1 0 :=
        (hasDerivAt_id (0 : ℝ)).const_add (x k)
      exact (hlin.const_mul (2 * C₀)).congr_deriv (by ring)
    exact hd2.deriv
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Squared gradient norm of the quadratic potential:
$(\nabla V_2(x))^{\mathsf{T}} \nabla V_2(x) = 4 C_0^2 \sum_{j=1}^d x_j^2$. -/
theorem gradPair_polyPotential2 {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradPair (polyPotential2 C₀) (polyPotential2 C₀) x = 4 * C₀ ^ 2 * ∑ j : Fin d, (x j) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hV1 : DifferentiableAt ℝ (polyPotential2 (d := d) C₀) x := by
    rw [show polyPotential2 (d := d) C₀ = fun y ↦ C₀ * ∑ j : Fin d, (y j) ^ 2 from
      funext fun y ↦ polyPotential2_def C₀ y]
    exact (((contDiff_const (n := 1)).mul (ContDiff.sum fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow 2)).differentiable one_ne_zero) x
  rw [gradPair_eq_sum_orthonormalBasis b hV1 hV1]
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hterm : ∀ k : Fin d,
      lineDeriv ℝ (polyPotential2 C₀) x (b k) = 2 * C₀ * x k := by
    intro k
    rw [hb_apply k]
    have hsplit :
        (fun s : ℝ ↦ polyPotential2 C₀ (x + s • EuclideanSpace.single k (1 : ℝ))) =
        fun s : ℝ ↦ C₀ * (((x k + s) ^ 2) + ∑ j ∈ Finset.univ.erase k, (x j) ^ 2) := by
      ext s
      rw [polyPotential2_def, sum_pow_add_single 2 x k s]
    have hd : HasDerivAt
        (fun s : ℝ ↦ polyPotential2 C₀ (x + s • EuclideanSpace.single k (1 : ℝ)))
        (2 * C₀ * x k) 0 := by
      rw [hsplit]
      have hlin : HasDerivAt (fun s : ℝ ↦ x k + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x k)
      convert (((hlin.pow 2).add_const (∑ j ∈ Finset.univ.erase k, (x j) ^ 2)).const_mul C₀)
        using 1
      ring
    exact hd.deriv
  simp only [hterm]
  rw [Finset.sum_congr rfl (fun k _ ↦ show (2 * C₀ * x k) * (2 * C₀ * x k) =
    (4 * C₀ ^ 2) * (x k) ^ 2 by ring), ← Finset.mul_sum]

/-- Laplacian of the quartic potential $V_4(x) = \frac{C_0}{24} \sum_{j=1}^d x_j^4$:
$\Delta V_4(x) = \frac{1}{2} C_0 \sum_{j=1}^d x_j^2$. -/
theorem laplacian_polyPotential4 {d : ℕ} (C₀ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (polyPotential4 C₀) x = (1 / 2 : ℝ) * C₀ * ∑ j : Fin d, (x j) ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hV4 : ContDiff ℝ 2 (polyPotential4 (d := d) C₀) := by
    rw [show polyPotential4 (d := d) C₀ = fun y ↦ C₀ * (1 / 24 : ℝ) * ∑ j : Fin d, (y j) ^ 4 from
      funext fun y ↦ polyPotential4_def C₀ y]
    exact (contDiff_const.mul (ContDiff.sum fun j _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.pow 4)).of_le le_top
  rw [laplacian_eq_sum_lineDeriv b hV4 x]
  have hb_apply : ∀ j : Fin d, b j = EuclideanSpace.single j (1 : ℝ) := fun j ↦
    EuclideanSpace.basisFun_apply (Fin d) ℝ j
  have hterm : ∀ k : Fin d,
      lineDeriv ℝ (fun y ↦ lineDeriv ℝ (polyPotential4 C₀) y (b k)) x (b k) =
        (1 / 2 : ℝ) * C₀ * (x k) ^ 2 := by
    intro k
    rw [hb_apply k]
    have hinner :
        (fun y ↦ lineDeriv ℝ (polyPotential4 C₀) y (EuclideanSpace.single k (1 : ℝ))) =
        fun y ↦ (1 / 6 : ℝ) * C₀ * (y k) ^ 3 := by
      ext y
      have hsplit :
          (fun s : ℝ ↦ polyPotential4 C₀ (y + s • EuclideanSpace.single k (1 : ℝ))) =
          fun s : ℝ ↦ C₀ * (1 / 24 : ℝ) *
            (((y k + s) ^ 4) + ∑ j ∈ Finset.univ.erase k, (y j) ^ 4) := by
        ext s
        rw [polyPotential4_def, sum_pow_add_single 4 y k s]
      have hd : HasDerivAt
          (fun s : ℝ ↦ polyPotential4 C₀ (y + s • EuclideanSpace.single k (1 : ℝ)))
          ((1 / 6 : ℝ) * C₀ * (y k) ^ 3) 0 := by
        rw [hsplit]
        have hlin : HasDerivAt (fun s : ℝ ↦ y k + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (y k)
        convert (((hlin.pow 4).add_const
          (∑ j ∈ Finset.univ.erase k, (y j) ^ 4)).const_mul (C₀ * (1 / 24 : ℝ))) using 1
        ring
      exact hd.deriv
    rw [hinner]
    have hd2 : HasDerivAt
        (fun s : ℝ ↦ (1 / 6 : ℝ) * C₀ * ((x + s • EuclideanSpace.single k (1 : ℝ)) k) ^ 3)
        ((1 / 2 : ℝ) * C₀ * (x k) ^ 2) 0 := by
      have heq :
          (fun s : ℝ ↦ (1 / 6 : ℝ) * C₀ * ((x + s • EuclideanSpace.single k (1 : ℝ)) k) ^ 3) =
          fun s : ℝ ↦ (1 / 6 : ℝ) * C₀ * (x k + s) ^ 3 := by
        ext s
        rw [single_coord_self]
      rw [heq]
      have hlin : HasDerivAt (fun s : ℝ ↦ x k + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x k)
      convert ((hlin.pow 3).const_mul ((1 / 6 : ℝ) * C₀)) using 1
      ring
    exact hd2.deriv
  simp only [hterm, ← Finset.mul_sum]

/-- **Exact harmonic-trap Gaussian solution (repaired sign for line 818)**: for $\vartheta = 0$,
quadratic potential $V_2(x) = C_0 \|x\|^2$, and any $c \in \mathbb{C}, C_0 \in \mathbb{R}$
satisfying $c + \bar{c} C_0 = 0$, the exact solution of
$\partial_t u = c \Delta u + \bar{c} V_2 u$ with initial state $u_0(x) = \mathrm{e}^{-\|x\|^2/2}$
is $u(x, t) = \mathrm{e}^{-d c t} u_0(x)$. -/
theorem gaussian_harmonic_exact_solution {d : ℕ} (c : ℂ) (C₀ : ℝ)
    (hbal : c + star c * (C₀ : ℂ) = 0) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun s y ↦
      Complex.exp (-(d : ℂ) * c * (s : ℂ)) * (gaussianInitialState y : ℂ)
    HasDerivAt (fun s : ℝ ↦ u s x)
      (gpeParabolicOpF₁ c (u t) x + gpeParabolicOpF₂ c (polyPotential2 C₀) 0 (u t) x) t ∧
    u 0 x = (gaussianInitialState x : ℂ) := by
  intro u
  constructor
  · have harg : HasDerivAt (fun s : ℝ ↦ -(d : ℂ) * c * (s : ℂ)) (-(d : ℂ) * c) t := by
      convert ((hasDerivAt_ofReal_comp_id t).const_mul (-(d : ℂ) * c)) using 1
      ring
    have hd := (harg.cexp).mul_const (gaussianInitialState x : ℂ)
    have hu_fun : u t = (Complex.exp (-(d : ℂ) * c * (t : ℂ))) •
        (fun y ↦ (gaussianInitialState y : ℂ)) := by
      ext y
      simp [u, smul_eq_mul]
    have h2 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ (gaussianInitialState y : ℂ)) x :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_gaussianInitialState).of_le le_top).contDiffAt
    have hlap : Δ (u t) x =
        Complex.exp (-(d : ℂ) * c * (t : ℂ)) *
          ((((∑ j : Fin d, (x j) ^ 2) - (d : ℝ)) * gaussianInitialState x : ℝ) : ℂ) := by
      rw [hu_fun, InnerProductSpace.laplacian_smul _ h2, smul_eq_mul,
        laplacian_ofReal (contDiff_gaussianInitialState.of_le le_top) x,
        laplacian_gaussianInitialState x]
    simp only [gpeParabolicOpF₁_def, gpeParabolicOpF₂_def, polyPotential2_def, Complex.ofReal_zero,
      zero_mul, add_zero, hlap]
    convert hd using 1
    dsimp only [u]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    linear_combination
      (Complex.exp (-(d : ℂ) * c * (t : ℂ)) * (gaussianInitialState x : ℂ) *
        ∑ j : Fin d, ((x j : ℂ)) ^ 2) * hbal
  · simp [u]

/-- Specialization of `gaussian_harmonic_exact_solution` to the Schrödinger case
$c = \mathrm{i}$, $\bar{c} = -\mathrm{i}$, $C_0 = 1$, where $-d c = d \bar{c} = -\mathrm{i} d$. -/
theorem gaussian_harmonic_gpe_exact {d : ℕ} (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ := fun s y ↦
      Complex.exp ((d : ℂ) * star Complex.I * (s : ℂ)) * (gaussianInitialState y : ℂ)
    HasDerivAt (fun s : ℝ ↦ u s x)
      (gpeParabolicOpF₁ Complex.I (u t) x +
        gpeParabolicOpF₂ Complex.I (polyPotential2 1) 0 (u t) x) t := by
  have hbal : Complex.I + star Complex.I * ((1 : ℝ) : ℂ) = 0 := by
    simp
  have h := (gaussian_harmonic_exact_solution Complex.I 1 hbal t x).1
  have hpt : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin d)),
      Complex.exp (-(d : ℂ) * Complex.I * (s : ℂ)) * (gaussianInitialState y : ℂ) =
        Complex.exp ((d : ℂ) * star Complex.I * (s : ℂ)) * (gaussianInitialState y : ℂ) := by
    intro s y
    simp
  simpa only [hpt] using h

/-- **Source erratum counterexample (line 818)**: for the 1D parabolic equation ($d = 1, c = 1,
\bar{c} = 1, \vartheta = 0$) with $C_0 = -1$ and $V(x) = -x_0^2$, the candidate formula
$u_{\mathrm{paper}}(x, t) = \mathrm{e}^{d \bar{c} t} u_0(x) = \mathrm{e}^t u_0(x)$ from line 818
has $\partial_t u_{\mathrm{paper}}(0, 0) = 1 \neq -1 = (\Delta u_{\mathrm{paper}} + V
u_{\mathrm{paper}})(0, 0)$, disproving line 818 for the parabolic case. -/
theorem parabolic_gaussian_formula_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let c : ℂ := 1
    let C₀ : ℝ := -1
    let uPaper : ℝ → E → ℂ := fun t x ↦
      Complex.exp ((1 : ℂ) * star c * (t : ℂ)) * (gaussianInitialState x : ℂ)
    HasDerivAt (fun t : ℝ ↦ uPaper t 0) 1 0 ∧
      gpeParabolicOpF₁ c (uPaper 0) 0 +
        gpeParabolicOpF₂ c (polyPotential2 C₀) 0 (uPaper 0) 0 = -1 := by
  intro E c C₀ uPaper
  constructor
  · have heq : (fun t : ℝ ↦ uPaper t 0) = fun t : ℝ ↦ Complex.exp (t : ℂ) := by
      ext t
      simp [uPaper, c, gaussianInitialState_def]
    rw [heq]
    simpa using (hasDerivAt_ofReal_comp_id 0).cexp
  · have hu0 : uPaper 0 = fun x : E ↦ (gaussianInitialState x : ℂ) := by
      ext x
      simp [uPaper]
    rw [hu0, gpeParabolicOpF₁_def, gpeParabolicOpF₂_def,
      laplacian_ofReal (contDiff_gaussianInitialState.of_le le_top) (0 : E),
      laplacian_gaussianInitialState (0 : E)]
    simp [c, C₀, polyPotential2_def, gaussianInitialState_def]

end GaussianAndPolynomialTests

section EnergyFunctional

/-- Pointwise integrand $(-\Delta \Psi(x) + V(x)\Psi(x) + \vartheta |\Psi(x)|^2 \Psi(x))
\overline{\Psi(x)}$ of the Gross--Pitaevskii energy functional `\eqref{eq:Energy}` (line 832). -/
noncomputable def gpeEnergyIntegrand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (ψ : E → ℂ) (x : E) : ℂ :=
  (-Δ ψ x + (V x : ℂ) * ψ x +
    (ϑ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x) * star (ψ x)

/-- Definitional unfolding of `gpeEnergyIntegrand`. -/
theorem gpeEnergyIntegrand_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : E → ℝ) (ϑ : ℝ) (ψ : E → ℂ) (x : E) :
    gpeEnergyIntegrand V ϑ ψ x =
      (-Δ ψ x + (V x : ℂ) * ψ x +
        (ϑ : ℂ) * (Complex.normSq (ψ x) : ℂ) * ψ x) * star (ψ x) := by
  unfold gpeEnergyIntegrand
  rfl

/-- Integrated Gross--Pitaevskii energy $E(\Psi)$ over a spatial domain $s \subseteq E$
(`\eqref{eq:Energy}`, lines 832–833). -/
noncomputable def gpeEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (V : E → ℝ) (ϑ : ℝ) (s : Set E)
    (ψ : E → ℂ) : ℂ :=
  ∫ x in s, gpeEnergyIntegrand V ϑ ψ x

/-- Definitional unfolding of `gpeEnergy`. -/
theorem gpeEnergy_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] (V : E → ℝ) (ϑ : ℝ) (s : Set E)
    (ψ : E → ℂ) :
    gpeEnergy V ϑ s ψ = ∫ x in s, gpeEnergyIntegrand V ϑ ψ x := by
  unfold gpeEnergy
  rfl

/-- Deviation $E(t_n) - \min_{0 \le \ell \le N} E(t_\ell)$ from `\eqref{eq:Energy}` (line 838). -/
def gpeEnergyDeviation {N : ℕ} (energyVals : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  energyVals n - Finset.univ.inf' Finset.univ_nonempty energyVals

/-- Definitional unfolding of `gpeEnergyDeviation`. -/
theorem gpeEnergyDeviation_def {N : ℕ} (energyVals : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    gpeEnergyDeviation energyVals n =
      energyVals n - Finset.univ.inf' Finset.univ_nonempty energyVals := by
  unfold gpeEnergyDeviation
  rfl

/-- Non-negativity of the energy deviation from its discrete minimum on $\{0, \dots, N\}$. -/
theorem gpeEnergyDeviation_nonneg {N : ℕ} (energyVals : Fin (N + 1) → ℝ) (n : Fin (N + 1)) :
    0 ≤ gpeEnergyDeviation energyVals n :=
  sub_nonneg.mpr (Finset.inf'_le energyVals (Finset.mem_univ n))

end EnergyFunctional

section ParabolicSubSplittingAndExactFlow

/-- Strang sub-splitting step $\mathcal{E}(\frac{1}{2}\tau B) \, \mathcal{E}(\tau^3 C) \,
\mathcal{E}(\frac{1}{2}\tau B)$ approximating $\mathcal{E}(\tau (B + \tau^2 C))$
(lines 855 & 863 of `arXiv:2310.08969`). -/
def parabolicStrangSubStep {R : Type*} [Ring R] [Module ℚ R]
    (expOp : R → R) (B C : R) (τ : ℚ) : R :=
  expOp ((1 / 2 : ℚ) • (τ • B)) * expOp (τ ^ 3 • C) * expOp ((1 / 2 : ℚ) • (τ • B))

/-- Definitional unfolding of `parabolicStrangSubStep`. -/
theorem parabolicStrangSubStep_def {R : Type*} [Ring R] [Module ℚ R]
    (expOp : R → R) (B C : R) (τ : ℚ) :
    parabolicStrangSubStep expOp B C τ =
      expOp ((1 / 2 : ℚ) • (τ • B)) * expOp (τ ^ 3 • C) * expOp ((1 / 2 : ℚ) • (τ • B)) := by
  unfold parabolicStrangSubStep
  rfl

private noncomputable def polyTrunc4 {R : Type*} [Ring R] (c0 c1 c2 c3 c4 : R) : Polynomial R :=
  Polynomial.C c0 + Polynomial.X * Polynomial.C c1 + Polynomial.X ^ 2 * Polynomial.C c2 +
    Polynomial.X ^ 3 * Polynomial.C c3 + Polynomial.X ^ 4 * Polynomial.C c4

private lemma polyTrunc4_mul {R : Type*} [Ring R] (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : R) :
    ∃ rem : Polynomial R,
      polyTrunc4 a0 a1 a2 a3 a4 * polyTrunc4 b0 b1 b2 b3 b4 =
        polyTrunc4
          (a0 * b0)
          (a0 * b1 + a1 * b0)
          (a0 * b2 + a1 * b1 + a2 * b0)
          (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
          (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
        Polynomial.X ^ 5 * rem := by
  set X : Polynomial R := Polynomial.X
  have hX : ∀ p : Polynomial R, p * X = X * p := fun p ↦ (Polynomial.commute_X p).symm
  have hXr : ∀ p q : Polynomial R, p * (X * q) = X * (p * q) :=
    fun p q ↦ by rw [← mul_assoc, hX, mul_assoc]
  have hp2 : X ^ 2 = X * X := pow_two X
  have hp3 : X ^ 3 = X * (X * X) := pow_three X
  have hp4 : X ^ 4 = X * (X * (X * X)) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', hp3]
  have hp5 : X ^ 5 = X * (X * (X * (X * X))) := by
    rw [show (5 : ℕ) = 4 + 1 from rfl, pow_succ', hp4]
  refine ⟨Polynomial.C (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) +
    X * Polynomial.C (a2 * b4 + a3 * b3 + a4 * b2) +
    X ^ 2 * Polynomial.C (a3 * b4 + a4 * b3) +
    X ^ 3 * Polynomial.C (a4 * b4), ?_⟩
  simp only [polyTrunc4]
  change (Polynomial.C a0 + X * Polynomial.C a1 + X ^ 2 * Polynomial.C a2 +
        X ^ 3 * Polynomial.C a3 + X ^ 4 * Polynomial.C a4) *
      (Polynomial.C b0 + X * Polynomial.C b1 + X ^ 2 * Polynomial.C b2 +
        X ^ 3 * Polynomial.C b3 + X ^ 4 * Polynomial.C b4) =
    Polynomial.C (a0 * b0) + X * Polynomial.C (a0 * b1 + a1 * b0) +
      X ^ 2 * Polynomial.C (a0 * b2 + a1 * b1 + a2 * b0) +
      X ^ 3 * Polynomial.C (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) +
      X ^ 4 * Polynomial.C (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      X ^ 5 * (Polynomial.C (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) +
        X * Polynomial.C (a2 * b4 + a3 * b3 + a4 * b2) +
        X ^ 2 * Polynomial.C (a3 * b4 + a4 * b3) +
        X ^ 3 * Polynomial.C (a4 * b4))
  simp only [map_add, map_mul, hp2, hp3, hp4, hp5, mul_add, add_mul, mul_assoc, hXr]
  abel

private lemma poly_add_X_sq_pow {R : Type*} [Ring R] (a b : Polynomial R) :
    ∀ k : ℕ, ∃ r : Polynomial R, (a + Polynomial.X ^ 2 * b) ^ k = a ^ k + Polynomial.X ^ 2 * r
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := poly_add_X_sq_pow a b k
    have hX2 : ∀ p : Polynomial R, p * Polynomial.X ^ 2 = Polynomial.X ^ 2 * p :=
      fun p ↦ (Polynomial.commute_X_pow p 2).symm
    refine ⟨a ^ k * b + r * a + r * (Polynomial.X ^ 2 * b), ?_⟩
    rw [pow_succ, hr, mul_add, add_mul, add_mul, ← pow_succ, mul_add, mul_add]
    have h1 : a ^ k * (Polynomial.X ^ 2 * b) = Polynomial.X ^ 2 * (a ^ k * b) := by
      rw [← mul_assoc, hX2, mul_assoc]
    rw [h1, mul_assoc, mul_assoc]
    abel

private lemma poly_X_pow_mul_C_pow {R : Type*} [Ring R] (n k : ℕ) (a : R) :
    (Polynomial.X ^ n * Polynomial.C a) ^ k = Polynomial.X ^ (n * k) * Polynomial.C (a ^ k) := by
  rw [(Polynomial.commute_X_pow (Polynomial.C a) n).mul_pow, ← pow_mul, ← map_pow]

private lemma smul_X_pow_mul_C {R : Type*} [Ring R] [Algebra ℚ R] (q : ℚ) (n : ℕ) (a : R) :
    q • (Polynomial.X ^ n * Polynomial.C a) = Polynomial.X ^ n * Polynomial.C (q • a) := by
  rw [← mul_smul_comm, Polynomial.smul_C]

/-- **Formal polynomial fourth-order Strang sub-splitting identity (line 863)**: in `Polynomial R`
for any associative `ℚ`-algebra `R`,
$\mathrm{exp}_4(\frac{1}{2} X B) \, \mathrm{exp}_4(X^3 C) \, \mathrm{exp}_4(\frac{1}{2} X B)
= \mathrm{exp}_4(X (B + X^2 C)) + X^5 \, \mathrm{rem}(X)$. -/
theorem parabolic_strang_substep_fourth_order_poly {R : Type*} [Ring R] [Algebra ℚ R]
    (B C : R) :
    ∃ rem : Polynomial R,
      expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C B)) *
        expTrunc4 (Polynomial.X ^ 3 * Polynomial.C C) *
        expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C B)) =
      expTrunc4 (Polynomial.X * (Polynomial.C B + Polynomial.X ^ 2 * Polynomial.C C)) +
        Polynomial.X ^ 5 * rem := by
  set p₁ : Polynomial R :=
    polyTrunc4 1 ((1 / 2 : ℚ) • B) ((1 / 8 : ℚ) • B ^ 2) ((1 / 48 : ℚ) • B ^ 3)
      ((1 / 384 : ℚ) • B ^ 4)
  set pC : Polynomial R := polyTrunc4 1 0 0 C 0
  set pMid : Polynomial R :=
    polyTrunc4 1 B ((1 / 2 : ℚ) • B ^ 2) ((1 / 6 : ℚ) • B ^ 3 + C)
      ((1 / 24 : ℚ) • B ^ 4 + (1 / 2 : ℚ) • (B * C + C * B))
  have hB_eq : expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C B)) = p₁ := by
    have hsm : (1 / 2 : ℚ) • (Polynomial.X * Polynomial.C B) =
        Polynomial.X ^ 1 * Polynomial.C ((1 / 2 : ℚ) • B) := by
      simpa only [pow_one] using smul_X_pow_mul_C (1 / 2 : ℚ) 1 B
    rw [hsm, expTrunc4_def]
    simp only [poly_X_pow_mul_C_pow, one_mul, smul_X_pow_mul_C, smul_pow, smul_smul, p₁,
      polyTrunc4, map_one]
    rw [pow_one, show (1 / 2 : ℚ) * (1 / 2) ^ 2 = 1 / 8 by norm_num,
      show (1 / 6 : ℚ) * (1 / 2) ^ 3 = 1 / 48 by norm_num,
      show (1 / 24 : ℚ) * (1 / 2) ^ 4 = 1 / 384 by norm_num]
  have hC_eq : ∃ rC : Polynomial R,
      expTrunc4 (Polynomial.X ^ 3 * Polynomial.C C) = pC + Polynomial.X ^ 5 * rC := by
    refine ⟨Polynomial.X * Polynomial.C ((1 / 2 : ℚ) • C ^ 2) +
      Polynomial.X ^ 4 * Polynomial.C ((1 / 6 : ℚ) • C ^ 3) +
      Polynomial.X ^ 7 * Polynomial.C ((1 / 24 : ℚ) • C ^ 4), ?_⟩
    rw [expTrunc4_def]
    simp only [poly_X_pow_mul_C_pow, smul_X_pow_mul_C, pC, polyTrunc4, map_one, map_zero,
      mul_zero, add_zero, mul_add, ← mul_assoc, ← pow_succ, ← pow_add]
    abel
  obtain ⟨rC, hrC⟩ := hC_eq
  obtain ⟨r1C, h1C⟩ := polyTrunc4_mul
    (1 : R) ((1 / 2 : ℚ) • B) ((1 / 8 : ℚ) • B ^ 2) ((1 / 48 : ℚ) • B ^ 3) ((1 / 384 : ℚ) • B ^ 4)
    (1 : R) 0 0 C 0
  obtain ⟨r1C1, h1C1⟩ := polyTrunc4_mul
    (1 * 1 : R)
    (1 * 0 + (1 / 2 : ℚ) • B * 1)
    (1 * 0 + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 1)
    (1 * C + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 0 + (1 / 48 : ℚ) • B ^ 3 * 1)
    (1 * 0 + (1 / 2 : ℚ) • B * C + (1 / 8 : ℚ) • B ^ 2 * 0 + (1 / 48 : ℚ) • B ^ 3 * 0 +
      (1 / 384 : ℚ) • B ^ 4 * 1)
    (1 : R) ((1 / 2 : ℚ) • B) ((1 / 8 : ℚ) • B ^ 2) ((1 / 48 : ℚ) • B ^ 3) ((1 / 384 : ℚ) • B ^ 4)
  have hmid_c0 : (1 * 1) * (1 : R) = 1 := by simp
  have hmid_c1 : (1 * 1) * ((1 / 2 : ℚ) • B) + (1 * 0 + (1 / 2 : ℚ) • B * 1) * 1 = B := by
    simp only [one_mul, mul_one, mul_zero, zero_add]
    module
  have hmid_c2 :
      (1 * 1) * ((1 / 8 : ℚ) • B ^ 2) +
        (1 * 0 + (1 / 2 : ℚ) • B * 1) * ((1 / 2 : ℚ) • B) +
        (1 * 0 + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 1) * 1 = (1 / 2 : ℚ) • B ^ 2 := by
    have hB2 : B * B = B ^ 2 := (pow_two B).symm
    simp only [one_mul, mul_one, mul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul, hB2]
    module
  have hmid_c3 :
      (1 * 1) * ((1 / 48 : ℚ) • B ^ 3) +
        (1 * 0 + (1 / 2 : ℚ) • B * 1) * ((1 / 8 : ℚ) • B ^ 2) +
        (1 * 0 + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 1) * ((1 / 2 : ℚ) • B) +
        (1 * C + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 0 + (1 / 48 : ℚ) • B ^ 3 * 1) * 1 =
      (1 / 6 : ℚ) • B ^ 3 + C := by
    have hB3a : B * B ^ 2 = B ^ 3 := by rw [← pow_succ']
    have hB3b : B ^ 2 * B = B ^ 3 := by rw [← pow_succ]
    simp only [one_mul, mul_one, mul_zero, zero_add, add_zero, smul_mul_assoc, mul_smul_comm,
      smul_smul, hB3a, hB3b]
    module
  have hmid_c4 :
      (1 * 1) * ((1 / 384 : ℚ) • B ^ 4) +
        (1 * 0 + (1 / 2 : ℚ) • B * 1) * ((1 / 48 : ℚ) • B ^ 3) +
        (1 * 0 + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 1) * ((1 / 8 : ℚ) • B ^ 2) +
        (1 * C + (1 / 2 : ℚ) • B * 0 + (1 / 8 : ℚ) • B ^ 2 * 0 + (1 / 48 : ℚ) • B ^ 3 * 1) *
          ((1 / 2 : ℚ) • B) +
        (1 * 0 + (1 / 2 : ℚ) • B * C + (1 / 8 : ℚ) • B ^ 2 * 0 + (1 / 48 : ℚ) • B ^ 3 * 0 +
          (1 / 384 : ℚ) • B ^ 4 * 1) * 1 =
      (1 / 24 : ℚ) • B ^ 4 + (1 / 2 : ℚ) • (B * C + C * B) := by
    have hB4a : B * B ^ 3 = B ^ 4 := by rw [← pow_succ']
    have hB4b : B ^ 2 * B ^ 2 = B ^ 4 := by rw [← pow_add]
    have hB4c : B ^ 3 * B = B ^ 4 := by rw [← pow_succ]
    simp only [one_mul, mul_one, mul_zero, zero_add, add_zero, add_mul, smul_mul_assoc,
      mul_smul_comm, smul_smul, hB4a, hB4b, hB4c]
    module
  set Z : Polynomial R := Polynomial.C B + Polynomial.X ^ 2 * Polynomial.C C
  have hZ2 : Z ^ 2 = Polynomial.C (B ^ 2) + Polynomial.X ^ 2 * Polynomial.C (B * C + C * B) +
      Polynomial.X ^ 4 * Polynomial.C (C ^ 2) := by
    have hX2 : ∀ p : Polynomial R, p * Polynomial.X ^ 2 = Polynomial.X ^ 2 * p :=
      fun p ↦ (Polynomial.commute_X_pow p 2).symm
    have hX2r : ∀ p q : Polynomial R, p * (Polynomial.X ^ 2 * q) = Polynomial.X ^ 2 * (p * q) :=
      fun p q ↦ by rw [← mul_assoc, hX2, mul_assoc]
    have hX4 : Polynomial.X ^ 2 * (Polynomial.X ^ 2 * (Polynomial.C C * Polynomial.C C)) =
        Polynomial.X ^ 4 * (Polynomial.C C * Polynomial.C C) := by
      rw [← mul_assoc, ← pow_add]
    have hB2 : B ^ 2 = B * B := pow_two B
    have hC2 : C ^ 2 = C * C := pow_two C
    rw [pow_two Z]
    dsimp only [Z]
    simp only [hB2, hC2, mul_add, add_mul, map_add, map_mul, mul_assoc, hX2r]
    rw [hX4]
    abel
  obtain ⟨r3, hr3⟩ := poly_add_X_sq_pow (Polynomial.C B) (Polynomial.C C) 3
  obtain ⟨r4, hr4⟩ := poly_add_X_sq_pow (Polynomial.C B) (Polynomial.C C) 4
  have hRhs : ∃ rR : Polynomial R,
      expTrunc4 (Polynomial.X * Z) = pMid + Polynomial.X ^ 5 * rR := by
    have hXZ_pow : ∀ k : ℕ, (Polynomial.X * Z) ^ k = Polynomial.X ^ k * Z ^ k :=
      fun k ↦ (Polynomial.commute_X Z).mul_pow k
    have hZ3 : Z ^ 3 = Polynomial.C (B ^ 3) + Polynomial.X ^ 2 * r3 := by
      simpa only [Z, map_pow] using hr3
    have hZ4 : Z ^ 4 = Polynomial.C (B ^ 4) + Polynomial.X ^ 2 * r4 := by
      simpa only [Z, map_pow] using hr4
    refine ⟨(1 / 2 : ℚ) • (Polynomial.X * Polynomial.C (C ^ 2)) +
      (1 / 6 : ℚ) • r3 + (1 / 24 : ℚ) • (Polynomial.X * r4), ?_⟩
    rw [expTrunc4_def]
    simp only [hXZ_pow, hZ2, hZ3, hZ4]
    have hX_Z : Polynomial.X * Z =
      Polynomial.X * Polynomial.C B + Polynomial.X ^ 3 * Polynomial.C C := by
      simp only [Z, mul_add, ← mul_assoc, ← pow_succ']
    have h51 : Polynomial.X ^ 2 * (Polynomial.X ^ 2 * Polynomial.C (B * C + C * B)) =
        Polynomial.X ^ 4 * Polynomial.C (B * C + C * B) := by
      rw [← mul_assoc, ← pow_add]
    have h52 : Polynomial.X ^ 2 * (Polynomial.X ^ 4 * Polynomial.C (C ^ 2)) =
        Polynomial.X ^ 5 * (Polynomial.X * Polynomial.C (C ^ 2)) := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_succ]
    have h53 : Polynomial.X ^ 3 * (Polynomial.X ^ 2 * r3) = Polynomial.X ^ 5 * r3 := by
      rw [← mul_assoc, ← pow_add]
    have h54 : Polynomial.X ^ 4 * (Polynomial.X ^ 2 * r4) =
        Polynomial.X ^ 5 * (Polynomial.X * r4) := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_succ]
    rw [hX_Z]
    simp only [mul_add, h51, h52, h53, h54]
    simp only [smul_add, smul_X_pow_mul_C, mul_smul_comm, pMid, polyTrunc4, map_one, map_add,
      mul_add]
    abel
  obtain ⟨rR, hrR⟩ := hRhs
  have hX5_comm : ∀ p : Polynomial R, p * Polynomial.X ^ 5 = Polynomial.X ^ 5 * p :=
    fun p ↦ (Polynomial.commute_X_pow p 5).symm
  refine ⟨p₁ * rC * p₁ + r1C * p₁ + r1C1 - rR, ?_⟩
  rw [hB_eq, hrC, mul_add, h1C, add_mul, add_mul, h1C1, hmid_c0, hmid_c1, hmid_c2, hmid_c3,
    hmid_c4]
  change pMid + Polynomial.X ^ 5 * r1C1 + Polynomial.X ^ 5 * r1C * p₁ +
      p₁ * (Polynomial.X ^ 5 * rC) * p₁ =
    expTrunc4 (Polynomial.X * Z) + Polynomial.X ^ 5 * (p₁ * rC * p₁ + r1C * p₁ + r1C1 - rR)
  rw [hrR]
  have hp1C : p₁ * (Polynomial.X ^ 5 * rC) * p₁ = Polynomial.X ^ 5 * (p₁ * rC * p₁) := by
    rw [← mul_assoc p₁, hX5_comm p₁, mul_assoc, mul_assoc, mul_assoc]
  have hr1C' : Polynomial.X ^ 5 * r1C * p₁ = Polynomial.X ^ 5 * (r1C * p₁) := by
    rw [mul_assoc]
  rw [hp1C, hr1C']
  simp only [mul_add, mul_sub]
  abel

private lemma eval_mul_central {R : Type*} [Ring R] (p q : Polynomial R) {t : R}
    (ht : ∀ r : R, r * t = t * r) :
    (p * q).eval t = p.eval t * q.eval t := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.eval_C, Polynomial.eval_mul_C_of_commute (ht a)]
  | add q₁ q₂ ih₁ ih₂ =>
    rw [mul_add, Polynomial.eval_add, ih₁, ih₂, Polynomial.eval_add, mul_add]
  | monomial n a _ =>
    rw [← mul_assoc, Polynomial.eval_mul_X_pow, Polynomial.eval_mul_C_of_commute (ht a),
      Polynomial.eval_mul_X_pow, Polynomial.eval_C, mul_assoc]

private lemma eval_pow_central {R : Type*} [Ring R] (p : Polynomial R) {t : R}
    (ht : ∀ r : R, r * t = t * r) (n : ℕ) :
    (p ^ n).eval t = p.eval t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, eval_mul_central _ _ ht, ih]

private lemma eval_expTrunc4_central {R : Type*} [Ring R] [Algebra ℚ R]
    (p : Polynomial R) {t : R} (ht : ∀ r : R, r * t = t * r) :
    (expTrunc4 p).eval t = expTrunc4 (p.eval t) := by
  simp only [expTrunc4_def, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul,
    eval_pow_central _ ht]

/-- **Fourth-order Strang sub-splitting accuracy (line 863)**: in any associative `ℚ`-algebra,
there exists a polynomial remainder `rem : Polynomial R` independent of `τ` such that for all
`τ : ℚ`,
$\mathrm{exp}_4(\frac{1}{2}\tau B) \, \mathrm{exp}_4(\tau^3 C) \, \mathrm{exp}_4(\frac{1}{2}\tau B)
= \mathrm{exp}_4(\tau (B + \tau^2 C)) + \tau^5 \, \mathrm{rem}(\tau)$. -/
theorem parabolic_strang_substep_fourth_order {R : Type*} [Ring R] [Algebra ℚ R]
    (B C : R) :
    ∃ rem : Polynomial R, ∀ τ : ℚ,
      parabolicStrangSubStep expTrunc4 B C τ =
        expTrunc4 (τ • (B + τ ^ 2 • C)) + τ ^ 5 • rem.eval (algebraMap ℚ R τ) := by
  obtain ⟨rem, hrem⟩ := parabolic_strang_substep_fourth_order_poly B C
  refine ⟨rem, fun τ ↦ ?_⟩
  set t : R := algebraMap ℚ R τ
  have ht : ∀ r : R, r * t = t * r := fun r ↦ (Algebra.commutes τ r).symm
  have hev := congrArg (Polynomial.eval t) hrem
  simp only [eval_mul_central _ _ ht, eval_expTrunc4_central _ ht, Polynomial.eval_add,
    Polynomial.eval_smul, eval_pow_central _ ht, Polynomial.eval_X, Polynomial.eval_C] at hev
  rw [parabolicStrangSubStep_def]
  simpa only [Algebra.smul_def, map_pow, t] using hev

/-- Closed-form exact flow of the scalar parabolic Bernoulli ODE
$\frac{\mathrm{d}}{\mathrm{d}t} u(t) = (V_0 + \vartheta |u(t)|^2) u(t)$
from lines 873–877 of `arXiv:2310.08969`. -/
noncomputable def parabolicNonlinearExactFlow (V₀ ϑ u₀ t : ℝ) : ℝ :=
  if V₀ = 0 then
    u₀ / Real.sqrt (1 - 2 * t * ϑ * u₀ ^ 2)
  else
    u₀ / Real.sqrt (Real.exp (-2 * t * V₀) + ϑ * (Real.exp (-2 * t * V₀) - 1) / V₀ * u₀ ^ 2)

/-- Definitional unfolding of `parabolicNonlinearExactFlow`. -/
theorem parabolicNonlinearExactFlow_def (V₀ ϑ u₀ t : ℝ) :
    parabolicNonlinearExactFlow V₀ ϑ u₀ t =
      if V₀ = 0 then
        u₀ / Real.sqrt (1 - 2 * t * ϑ * u₀ ^ 2)
      else
        u₀ / Real.sqrt
          (Real.exp (-2 * t * V₀) + ϑ * (Real.exp (-2 * t * V₀) - 1) / V₀ * u₀ ^ 2) := by
  unfold parabolicNonlinearExactFlow
  rfl

/-- Initial condition $u(0) = u_0$ of `parabolicNonlinearExactFlow`. -/
theorem parabolicNonlinearExactFlow_zero (V₀ ϑ u₀ : ℝ) :
    parabolicNonlinearExactFlow V₀ ϑ u₀ 0 = u₀ := by
  by_cases hV : V₀ = 0
  · simp [parabolicNonlinearExactFlow_def, hV]
  · simp [parabolicNonlinearExactFlow_def, hV]

/-- Exact time derivative of `parabolicNonlinearExactFlow` in the generic case $V_0 \neq 0$
(line 875 of `arXiv:2310.08969`). -/
theorem hasDerivAt_parabolicNonlinearExactFlow_ne {V₀ : ℝ} (hV : V₀ ≠ 0) (ϑ u₀ t : ℝ)
    (hden : 0 < Real.exp (-2 * t * V₀) + ϑ * (Real.exp (-2 * t * V₀) - 1) / V₀ * u₀ ^ 2) :
    HasDerivAt (parabolicNonlinearExactFlow V₀ ϑ u₀)
      ((V₀ + ϑ * (parabolicNonlinearExactFlow V₀ ϑ u₀ t) ^ 2) *
        parabolicNonlinearExactFlow V₀ ϑ u₀ t) t := by
  let D : ℝ → ℝ := fun s ↦
    Real.exp (-2 * s * V₀) + ϑ * (Real.exp (-2 * s * V₀) - 1) / V₀ * u₀ ^ 2
  have heq : parabolicNonlinearExactFlow V₀ ϑ u₀ = fun s ↦ u₀ / Real.sqrt (D s) := by
    ext s
    simp [parabolicNonlinearExactFlow_def, hV, D]
  rw [heq]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s * V₀))
      (Real.exp (-2 * t * V₀) * (-2 * V₀)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s * V₀) (-2 * 1 * V₀) t :=
      ((hasDerivAt_id t).const_mul (-2)).mul_const V₀
    exact (hlin.congr_deriv (by ring)).exp
  have hD : HasDerivAt D
      (-2 * (V₀ * Real.exp (-2 * t * V₀) + ϑ * Real.exp (-2 * t * V₀) * u₀ ^ 2)) t := by
    have hterm2 : HasDerivAt
        (fun s : ℝ ↦ ϑ * (Real.exp (-2 * s * V₀) - 1) / V₀ * u₀ ^ 2)
        (ϑ * (Real.exp (-2 * t * V₀) * (-2 * V₀)) / V₀ * u₀ ^ 2) t :=
      (((hexp.sub_const 1).const_mul ϑ).div_const V₀).mul_const (u₀ ^ 2)
    refine (hexp.add hterm2).congr_deriv ?_
    field_simp [hV]
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (D s))
      ((-2 * (V₀ * Real.exp (-2 * t * V₀) + ϑ * Real.exp (-2 * t * V₀) * u₀ ^ 2)) /
        (2 * Real.sqrt (D t))) t :=
    hD.sqrt (ne_of_gt hden)
  have hsqrt_ne : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden)
  have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt (le_of_lt hden)
  have hquot := (hasDerivAt_const t u₀).div hsqrt hsqrt_ne
  refine hquot.congr_deriv ?_
  dsimp only
  rw [zero_mul, zero_sub]
  have hnum : V₀ * Real.exp (-2 * t * V₀) + ϑ * Real.exp (-2 * t * V₀) * u₀ ^ 2 =
      V₀ * D t + ϑ * u₀ ^ 2 := by
    dsimp only [D]
    field_simp [hV]
    ring
  rw [hnum]
  have hD_ne : D t ≠ 0 := ne_of_gt hden
  calc
    -(u₀ * (-2 * (V₀ * D t + ϑ * u₀ ^ 2) / (2 * Real.sqrt (D t)))) / Real.sqrt (D t) ^ 2
      = ((V₀ * D t + ϑ * u₀ ^ 2) * u₀) / (Real.sqrt (D t) * D t) := by
          rw [hsq]
          field_simp [hsqrt_ne, hD_ne]
    _ = (V₀ + ϑ * (u₀ / Real.sqrt (D t)) ^ 2) * (u₀ / Real.sqrt (D t)) := by
          rw [div_pow, hsq]
          field_simp [hsqrt_ne, hD_ne]

/-- Exact time derivative of `parabolicNonlinearExactFlow` when $V_0 = 0$
(line 876 of `arXiv:2310.08969`). -/
theorem hasDerivAt_parabolicNonlinearExactFlow_eq_zero (ϑ u₀ t : ℝ)
    (hden : 0 < 1 - 2 * t * ϑ * u₀ ^ 2) :
    HasDerivAt (parabolicNonlinearExactFlow 0 ϑ u₀)
      ((0 + ϑ * (parabolicNonlinearExactFlow 0 ϑ u₀ t) ^ 2) *
        parabolicNonlinearExactFlow 0 ϑ u₀ t) t := by
  let D : ℝ → ℝ := fun s ↦ 1 - 2 * s * ϑ * u₀ ^ 2
  have heq : parabolicNonlinearExactFlow 0 ϑ u₀ = fun s ↦ u₀ / Real.sqrt (D s) := by
    ext s
    simp [parabolicNonlinearExactFlow_def, D]
  rw [heq]
  have hD : HasDerivAt D (-2 * ϑ * u₀ ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s * ϑ * u₀ ^ 2) (2 * 1 * ϑ * u₀ ^ 2) t :=
      (((hasDerivAt_id t).const_mul 2).mul_const ϑ).mul_const (u₀ ^ 2)
    refine (hlin.const_sub 1).congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (D s))
      ((-2 * ϑ * u₀ ^ 2) / (2 * Real.sqrt (D t))) t :=
    hD.sqrt (ne_of_gt hden)
  have hsqrt_ne : Real.sqrt (D t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hden)
  have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt (le_of_lt hden)
  have hquot := (hasDerivAt_const t u₀).div hsqrt hsqrt_ne
  refine hquot.congr_deriv ?_
  dsimp only
  rw [zero_mul, zero_sub]
  have hD_ne : D t ≠ 0 := ne_of_gt hden
  calc
    -(u₀ * (-2 * ϑ * u₀ ^ 2 / (2 * Real.sqrt (D t)))) / Real.sqrt (D t) ^ 2
      = (ϑ * u₀ ^ 2 * u₀) / (Real.sqrt (D t) * D t) := by
          rw [hsq]
          field_simp [hsqrt_ne, hD_ne]
    _ = (0 + ϑ * (u₀ / Real.sqrt (D t)) ^ 2) * (u₀ / Real.sqrt (D t)) := by
          rw [div_pow, hsq]
          field_simp [hsqrt_ne, hD_ne]
          ring

/-- First-order explicit Euler step for $\partial_t u = -\frac{1}{72}\tau^2 G_2(u)$ over $[0, \tau]$
(line 880 of `arXiv:2310.08969`). -/
noncomputable def parabolicEulerDoubleCommutatorStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (ϑ τ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  u x - (1 / 72 : ℝ) * τ ^ 3 * iteratedCommutatorParabolic V ϑ u x

/-- Definitional unfolding of `parabolicEulerDoubleCommutatorStep`. -/
theorem parabolicEulerDoubleCommutatorStep_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (ϑ τ : ℝ) (u : E → ℝ) (x : E) :
    parabolicEulerDoubleCommutatorStep V ϑ τ u x =
      u x - (1 / 72 : ℝ) * τ ^ 3 * iteratedCommutatorParabolic V ϑ u x := by
  unfold parabolicEulerDoubleCommutatorStep
  rfl

/-- Adapted parabolic nonlinear subproblem integrator combining exact Bernoulli flow for
$\frac{2}{3} F_2$ on half-steps $\frac{1}{2}\tau$ with explicit Euler for $-\frac{1}{72}\tau^2 G_2$
(lines 855 & 873–880 of `arXiv:2310.08969`). -/
noncomputable def parabolicModifiedAdaptedStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (ϑ τ : ℝ) (u₀ : E → ℝ) (x : E) : ℝ :=
  let u₁ : E → ℝ := fun y ↦
    parabolicNonlinearExactFlow ((2 / 3 : ℝ) * V y) ((2 / 3 : ℝ) * ϑ) (u₀ y) ((1 / 2 : ℝ) * τ)
  let u₂ : E → ℝ := fun y ↦ parabolicEulerDoubleCommutatorStep V ϑ τ u₁ y
  parabolicNonlinearExactFlow ((2 / 3 : ℝ) * V x) ((2 / 3 : ℝ) * ϑ) (u₂ x) ((1 / 2 : ℝ) * τ)

/-- Definitional unfolding of `parabolicModifiedAdaptedStep`. -/
theorem parabolicModifiedAdaptedStep_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : E → ℝ) (ϑ τ : ℝ) (u₀ : E → ℝ) (x : E) :
    parabolicModifiedAdaptedStep V ϑ τ u₀ x =
      let u₁ : E → ℝ := fun y ↦
        parabolicNonlinearExactFlow ((2 / 3 : ℝ) * V y) ((2 / 3 : ℝ) * ϑ)
          (u₀ y) ((1 / 2 : ℝ) * τ)
      let u₂ : E → ℝ := fun y ↦ parabolicEulerDoubleCommutatorStep V ϑ τ u₁ y
      parabolicNonlinearExactFlow ((2 / 3 : ℝ) * V x) ((2 / 3 : ℝ) * ϑ)
        (u₂ x) ((1 / 2 : ℝ) * τ) := by
  unfold parabolicModifiedAdaptedStep
  rfl

end ParabolicSubSplittingAndExactFlow

end Papers.arxiv_2310_08969
