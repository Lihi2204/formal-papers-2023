module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in the
   Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.StandingWaves
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Ablowitz--Ladik Equation, Separated Lax System, and Squared Eigenfunctions

Formalizes Sections 3.1--3.2 of Jinbing Chen and Dmitry E. Pelinovsky,
*"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"*
(`arXiv:2303.17052v1`, `ALwaves.tex`):

* The linearized Ablowitz--Ladik equation (`IsLinearizedALSolution`,
  `isLinearizedALSolution_iff_add_eq_zero`), its derivation as the first-order variation around
  standing waves (`linearizedAL_of_perturbation`), and the spectral stability eigenvalue problem
  (`IsSpectralStabilityEigenfunction`).
* The separated linear Lax system (`separatedLaxW`, `separatedAnsatz`,
  `IsSeparatedLaxSolution`, `IsStaticSeparatedLaxSolution`), time-independent reduction
  (`isSeparatedLaxSolution_const_iff`), backward spatial recurrence
  (`isSeparatedLaxSolution_back`, `isStaticSeparatedLaxSolution_back`), equivalence with the
  time-dependent Lax pair (`isLaxPairSolution_standingWave_iff`), and exponential separation
  (`isSeparatedLaxSolution_mul_exp_iff`).
* The squared-eigenfunction map (`squaredEigenfunction`) solving the linearized Ablowitz--Ladik
  equation (`isLinearizedALSolution_squaredEigenfunction`, Lemma `\ref{lem-spectrum}`) and
  generating both branches of spectral stability eigenfunctions
  (`isSpectralStabilityEigenfunction_of_separated`,
  `isSpectralStabilityEigenfunction_conj_of_separated`, Corollary
  `\ref{cor-squared-eigenfunction}`).

## Main declarations

* `Papers.arxiv_2303_17052.IsLinearizedALSolution`,
  `Papers.arxiv_2303_17052.isLinearizedALSolution_iff`,
  `Papers.arxiv_2303_17052.isLinearizedALSolution_iff_add_eq_zero`,
  `Papers.arxiv_2303_17052.linearizedAL_of_perturbation`: linearized Ablowitz--Ladik equation.
* `Papers.arxiv_2303_17052.IsSpectralStabilityEigenfunction`,
  `Papers.arxiv_2303_17052.isSpectralStabilityEigenfunction_iff`: spectral stability problem.
* `Papers.arxiv_2303_17052.separatedLaxW`, `Papers.arxiv_2303_17052.separatedAnsatz`,
  `Papers.arxiv_2303_17052.IsSeparatedLaxSolution`,
  `Papers.arxiv_2303_17052.IsStaticSeparatedLaxSolution`: separated linear Lax systems.
* `Papers.arxiv_2303_17052.isSeparatedLaxSolution_const_iff`,
  `Papers.arxiv_2303_17052.isSeparatedLaxSolution_back`,
  `Papers.arxiv_2303_17052.isStaticSeparatedLaxSolution_back`,
  `Papers.arxiv_2303_17052.isLaxPairSolution_standingWave_iff`,
  `Papers.arxiv_2303_17052.isSeparatedLaxSolution_mul_exp_iff`: separated Lax identities.
* `Papers.arxiv_2303_17052.squaredEigenfunction`,
  `Papers.arxiv_2303_17052.isLinearizedALSolution_squaredEigenfunction`: squared eigenfunctions.
* `Papers.arxiv_2303_17052.isSpectralStabilityEigenfunction_of_separated`,
  `Papers.arxiv_2303_17052.isSpectralStabilityEigenfunction_conj_of_separated`: stability
  eigenfunction branches.

## Source correspondence

* `ALwaves.tex` Section 3 (`\label{sec:3}`, `\eqref{3.1}`--`\eqref{squared-eigen}`,
  `\eqref{eigenfunct-separ}`--`\eqref{Lambda-Omega-relation}`, Lemma `\ref{lem-spectrum}`,
  Corollary `\ref{cor-squared-eigenfunction}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_17052

open Complex Real

/-! ### Linearized Ablowitz--Ladik equation and spectral stability problem -/

/-- Linearized Ablowitz--Ladik equation around a standing-wave profile $U$ with frequency $\omega$:
$i \dot{v}_n - 2\omega v_n + (1 + |U_n|^2)(v_{n+1} + v_{n-1}) +
(U_{n+1} + U_{n-1})(U_n \bar{v}_n + \bar{U}_n v_n) = 0$. -/
def IsLinearizedALSolution (U : ℤ → ℂ) (ω : ℝ) (v : ℝ → ℤ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ),
    HasDerivAt (fun s ↦ v s n)
      (I * (-2 * (ω : ℂ) * v t n +
        (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
        (U (n + 1) + U (n - 1)) *
          (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n))) t

theorem isLinearizedALSolution_iff (U : ℤ → ℂ) (ω : ℝ) (v : ℝ → ℤ → ℂ) :
    IsLinearizedALSolution U ω v ↔
      ∀ (n : ℤ) (t : ℝ),
        HasDerivAt (fun s ↦ v s n)
          (I * (-2 * (ω : ℂ) * v t n +
            (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
            (U (n + 1) + U (n - 1)) *
              (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n))) t :=
  Iff.rfl

theorem isLinearizedALSolution_iff_add_eq_zero (U : ℤ → ℂ) (ω : ℝ) (v : ℝ → ℤ → ℂ) :
    IsLinearizedALSolution U ω v ↔
      ∀ (n : ℤ) (t : ℝ),
        DifferentiableAt ℝ (fun s ↦ v s n) t ∧
          I * deriv (fun s ↦ v s n) t - 2 * (ω : ℂ) * v t n +
            (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
            (U (n + 1) + U (n - 1)) *
              (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) = 0 := by
  constructor
  · intro hv n t
    have hd := hv n t
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    linear_combination
      (-2 * (ω : ℂ) * v t n + (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
        (U (n + 1) + U (n - 1)) *
          (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n)) * I_sq
  · intro hv n t
    obtain ⟨hd, heq⟩ := hv n t
    refine hd.hasDerivAt.congr_deriv ?_
    linear_combination -I * heq + deriv (fun s ↦ v s n) t * I_sq

/-- First-order linearization of the Ablowitz--Ladik equation along
$u_\varepsilon(t, n) = e^{2i\omega t}(U_n + \varepsilon v_n(t))$: the derivative of the
Ablowitz--Ladik residual with respect to $\varepsilon$ at $\varepsilon = 0$ vanishes. -/
theorem linearizedAL_of_perturbation {U : ℤ → ℂ} {ω : ℝ} {v : ℝ → ℤ → ℂ}
    (hU : IsStandingWaveProfile U ω) (hv : IsLinearizedALSolution U ω v) (n : ℤ) (t : ℝ) :
    HasDerivAt
      (fun ε : ℝ ↦
        I * deriv (fun s : ℝ ↦ exp (2 * I * (ω : ℂ) * (s : ℂ)) * (U n + (ε : ℂ) * v s n)) t +
        (1 + (normSq (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U n + (ε : ℂ) * v t n)) : ℂ)) *
          (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n + 1) + (ε : ℂ) * v t (n + 1)) +
           exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n - 1) + (ε : ℂ) * v t (n - 1))))
      0 0 := by
  have hdv := hv n t
  set v' := I * (-2 * (ω : ℂ) * v t n +
    (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
    (U (n + 1) + U (n - 1)) * (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n))
  have hderiv_s : ∀ ε : ℝ,
      deriv (fun s : ℝ ↦ exp (2 * I * (ω : ℂ) * (s : ℂ)) * (U n + (ε : ℂ) * v s n)) t =
        exp (2 * I * (ω : ℂ) * (t : ℂ)) *
          ((ε : ℂ) * v' + (2 * I * (ω : ℂ)) * (U n + (ε : ℂ) * v t n)) := by
    intro ε
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * I * (ω : ℂ) * (s : ℂ)) (2 * I * (ω : ℂ)) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (2 * I * (ω : ℂ))
    have hmul : HasDerivAt
        (fun s : ℝ ↦ exp (2 * I * (ω : ℂ) * (s : ℂ)) * (U n + (ε : ℂ) * v s n))
        (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (2 * I * (ω : ℂ)) * (U n + (ε : ℂ) * v t n) +
          exp (2 * I * (ω : ℂ) * (t : ℂ)) * ((ε : ℂ) * v')) t :=
      hlin.cexp.mul ((hdv.const_mul (ε : ℂ)).const_add (U n))
    rw [hmul.deriv]
    ring
  have hnorm_eq : ∀ ε : ℝ,
      (normSq (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U n + (ε : ℂ) * v t n)) : ℂ) =
        (normSq (U n) : ℂ) +
        (ε : ℂ) * (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) +
        (ε : ℂ) ^ 2 * (normSq (v t n) : ℂ) := by
    intro ε
    have hexp_arg : (2 : ℂ) * I * (ω : ℂ) * (t : ℂ) = ((2 * ω * t : ℝ) : ℂ) * I := by
      push_cast
      ring
    have hexp_ns : normSq (exp (((2 * ω * t : ℝ) : ℂ) * I)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [normSq_mul, hexp_arg, hexp_ns, one_mul]
    have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ by rw [mul_conj]
    rw [hns (U n + (ε : ℂ) * v t n), hns (U n), hns (v t n)]
    simp only [map_add, map_mul, conj_ofReal]
    ring
  set c2 : ℂ := ((normSq (v t n) : ℂ) * (U (n + 1) + U (n - 1)) +
    (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) *
      (v t (n + 1) + v t (n - 1))) * exp (2 * I * (ω : ℂ) * (t : ℂ))
  set c3 : ℂ := ((normSq (v t n) : ℂ) * (v t (n + 1) + v t (n - 1))) *
    exp (2 * I * (ω : ℂ) * (t : ℂ))
  have hpoly : (fun ε : ℝ ↦
      I * deriv (fun s : ℝ ↦ exp (2 * I * (ω : ℂ) * (s : ℂ)) * (U n + (ε : ℂ) * v s n)) t +
      (1 + (normSq (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U n + (ε : ℂ) * v t n)) : ℂ)) *
        (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n + 1) + (ε : ℂ) * v t (n + 1)) +
         exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n - 1) + (ε : ℂ) * v t (n - 1)))) =
      fun ε : ℝ ↦ (ε : ℂ) ^ 2 * c2 + (ε : ℂ) ^ 3 * c3 := by
    ext ε
    rw [hderiv_s ε, hnorm_eq ε]
    have hn := hU n
    have hv'_eq : I * v' = -(-2 * (ω : ℂ) * v t n +
        (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
        (U (n + 1) + U (n - 1)) *
          (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n)) := by
      simp only [v']
      linear_combination
        (-2 * (ω : ℂ) * v t n + (1 + (normSq (U n) : ℂ)) * (v t (n + 1) + v t (n - 1)) +
          (U (n + 1) + U (n - 1)) *
            (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n)) * I_sq
    dsimp only [c2, c3]
    calc I * (exp (2 * I * (ω : ℂ) * (t : ℂ)) *
            ((ε : ℂ) * v' + (2 * I * (ω : ℂ)) * (U n + (ε : ℂ) * v t n))) +
          (1 + ((normSq (U n) : ℂ) +
            (ε : ℂ) * (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) +
            (ε : ℂ) ^ 2 * (normSq (v t n) : ℂ))) *
            (exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n + 1) + (ε : ℂ) * v t (n + 1)) +
             exp (2 * I * (ω : ℂ) * (t : ℂ)) * (U (n - 1) + (ε : ℂ) * v t (n - 1)))
        = (((ε : ℂ) * (I * v') + 2 * I ^ 2 * (ω : ℂ) * U n +
              2 * I ^ 2 * (ω : ℂ) * (ε : ℂ) * v t n) +
            (1 + (normSq (U n) : ℂ) +
              (ε : ℂ) * (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) +
              (ε : ℂ) ^ 2 * (normSq (v t n) : ℂ)) *
              ((U (n + 1) + U (n - 1)) + (ε : ℂ) * (v t (n + 1) + v t (n - 1)))) *
            exp (2 * I * (ω : ℂ) * (t : ℂ)) := by ring
      _ = (ε : ℂ) ^ 2 * (((normSq (v t n) : ℂ) * (U (n + 1) + U (n - 1)) +
              (U n * starRingEnd ℂ (v t n) + starRingEnd ℂ (U n) * v t n) *
                (v t (n + 1) + v t (n - 1))) * exp (2 * I * (ω : ℂ) * (t : ℂ))) +
            (ε : ℂ) ^ 3 * (((normSq (v t n) : ℂ) * (v t (n + 1) + v t (n - 1))) *
              exp (2 * I * (ω : ℂ) * (t : ℂ))) := by
          rw [hv'_eq]
          linear_combination
            exp (2 * I * (ω : ℂ) * (t : ℂ)) * hn +
              2 * (ω : ℂ) * (U n + (ε : ℂ) * v t n) * exp (2 * I * (ω : ℂ) * (t : ℂ)) * I_sq
  rw [hpoly]
  have hd2 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 2) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.pow 2 :
      HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 2) _ 0)).congr_deriv (by simp)
  have hd3 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 3) 0 0 :=
    (((hasDerivAt_id (0 : ℝ)).ofReal_comp.pow 3 :
      HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 3) _ 0)).congr_deriv (by simp)
  exact ((hd2.mul_const c2).add (hd3.mul_const c3)).congr_deriv (by ring)

/-- Spectral stability eigenvalue problem around a standing wave $U$ with frequency $\omega$ and
eigenvalue $\Lambda \in \mathbb{C}$. -/
def IsSpectralStabilityEigenfunction
    (U : ℤ → ℂ) (ω : ℝ) (Lam : ℂ) (V Vtilde : ℤ → ℂ) : Prop :=
  ∀ n : ℤ,
    (I * Lam * V n - 2 * (ω : ℂ) * V n +
      (1 + (normSq (U n) : ℂ)) * (V (n + 1) + V (n - 1)) +
      (U (n + 1) + U (n - 1)) * (U n * Vtilde n + starRingEnd ℂ (U n) * V n) = 0) ∧
    (-I * Lam * Vtilde n - 2 * (ω : ℂ) * Vtilde n +
      (1 + (normSq (U n) : ℂ)) * (Vtilde (n + 1) + Vtilde (n - 1)) +
      (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) *
        (starRingEnd ℂ (U n) * V n + U n * Vtilde n) = 0)

theorem isSpectralStabilityEigenfunction_iff
    (U : ℤ → ℂ) (ω : ℝ) (Lam : ℂ) (V Vtilde : ℤ → ℂ) :
    IsSpectralStabilityEigenfunction U ω Lam V Vtilde ↔
      ∀ n : ℤ,
        (I * Lam * V n - 2 * (ω : ℂ) * V n +
          (1 + (normSq (U n) : ℂ)) * (V (n + 1) + V (n - 1)) +
          (U (n + 1) + U (n - 1)) * (U n * Vtilde n + starRingEnd ℂ (U n) * V n) = 0) ∧
        (-I * Lam * Vtilde n - 2 * (ω : ℂ) * Vtilde n +
          (1 + (normSq (U n) : ℂ)) * (Vtilde (n + 1) + Vtilde (n - 1)) +
          (starRingEnd ℂ (U (n + 1)) + starRingEnd ℂ (U (n - 1))) *
            (starRingEnd ℂ (U n) * V n + U n * Vtilde n) = 0) :=
  Iff.rfl

/-! ### Separated linear Lax system -/

/-- Auxiliary diagonal entry
$W_n = \frac{1}{2}(\lambda^2 + \lambda^{-2} + U_n \bar{U}_{n-1} + \bar{U}_n U_{n-1})$
of the separated temporal Lax matrix. -/
noncomputable def separatedLaxW (U : ℤ → ℂ) (lam : ℂ) (n : ℤ) : ℂ :=
  (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + U n * starRingEnd ℂ (U (n - 1)) +
    starRingEnd ℂ (U n) * U (n - 1))

@[simp]
theorem separatedLaxW_def (U : ℤ → ℂ) (lam : ℂ) (n : ℤ) :
    separatedLaxW U lam n =
      (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + U n * starRingEnd ℂ (U (n - 1)) +
        starRingEnd ℂ (U n) * U (n - 1)) :=
  rfl

/-- Standing-wave gauge transformation $(p_n(t), q_n(t)) = (P_n(t) e^{i\omega t},
Q_n(t) e^{-i\omega t})$ for the Lax pair. -/
noncomputable def separatedAnsatz (ω : ℝ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : Fin 2 → ℂ
  | 0 => P t n * exp (I * (ω : ℂ) * (t : ℂ))
  | 1 => Q t n * exp (-I * (ω : ℂ) * (t : ℂ))

@[simp]
theorem separatedAnsatz_zero (ω : ℝ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    separatedAnsatz ω P Q t n 0 = P t n * exp (I * (ω : ℂ) * (t : ℂ)) :=
  rfl

@[simp]
theorem separatedAnsatz_one (ω : ℝ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    separatedAnsatz ω P Q t n 1 = Q t n * exp (-I * (ω : ℂ) * (t : ℂ)) :=
  rfl

/-- Separated linear Lax system on a standing-wave background $(U, \omega)$ at spectral parameter
$\lambda$. -/
noncomputable def IsSeparatedLaxSolution
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℝ → ℤ → ℂ) : Prop :=
  (∀ (n : ℤ) (t : ℝ),
    let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
    P t (n + 1) = s * (lam * P t n + U n * Q t n) ∧
    Q t (n + 1) = s * (-starRingEnd ℂ (U n) * P t n + lam⁻¹ * Q t n)) ∧
  (∀ (n : ℤ) (t : ℝ),
    HasDerivAt (fun τ ↦ P τ n)
      (I * ((separatedLaxW U lam n - (ω : ℂ)) * P t n +
        (lam * U n - lam⁻¹ * U (n - 1)) * Q t n)) t ∧
    HasDerivAt (fun τ ↦ Q τ n)
      (I * ((-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P t n +
        ((ω : ℂ) - separatedLaxW U lam n) * Q t n)) t)

theorem isSeparatedLaxSolution_iff
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℝ → ℤ → ℂ) :
    IsSeparatedLaxSolution U ω lam P Q ↔
      (∀ (n : ℤ) (t : ℝ),
        let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
        P t (n + 1) = s * (lam * P t n + U n * Q t n) ∧
        Q t (n + 1) = s * (-starRingEnd ℂ (U n) * P t n + lam⁻¹ * Q t n)) ∧
      (∀ (n : ℤ) (t : ℝ),
        HasDerivAt (fun τ ↦ P τ n)
          (I * ((separatedLaxW U lam n - (ω : ℂ)) * P t n +
            (lam * U n - lam⁻¹ * U (n - 1)) * Q t n)) t ∧
        HasDerivAt (fun τ ↦ Q τ n)
          (I * ((-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P t n +
            ((ω : ℂ) - separatedLaxW U lam n) * Q t n)) t) :=
  Iff.rfl

/-- Time-independent ($t$-constant) separated linear Lax system on $(U, \omega)$ at $\lambda$. -/
noncomputable def IsStaticSeparatedLaxSolution
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℤ → ℂ) : Prop :=
  (∀ n : ℤ,
    let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
    P (n + 1) = s * (lam * P n + U n * Q n) ∧
    Q (n + 1) = s * (-starRingEnd ℂ (U n) * P n + lam⁻¹ * Q n)) ∧
  (∀ n : ℤ,
    (separatedLaxW U lam n - (ω : ℂ)) * P n +
      (lam * U n - lam⁻¹ * U (n - 1)) * Q n = 0 ∧
    (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P n +
      ((ω : ℂ) - separatedLaxW U lam n) * Q n = 0)

theorem isStaticSeparatedLaxSolution_iff
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℤ → ℂ) :
    IsStaticSeparatedLaxSolution U ω lam P Q ↔
      (∀ n : ℤ,
        let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
        P (n + 1) = s * (lam * P n + U n * Q n) ∧
        Q (n + 1) = s * (-starRingEnd ℂ (U n) * P n + lam⁻¹ * Q n)) ∧
      (∀ n : ℤ,
        (separatedLaxW U lam n - (ω : ℂ)) * P n +
          (lam * U n - lam⁻¹ * U (n - 1)) * Q n = 0 ∧
        (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P n +
          ((ω : ℂ) - separatedLaxW U lam n) * Q n = 0) :=
  Iff.rfl

/-- Time-independent functions solve `IsSeparatedLaxSolution` if and only if they solve
`IsStaticSeparatedLaxSolution`. -/
theorem isSeparatedLaxSolution_const_iff
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℤ → ℂ) :
    IsSeparatedLaxSolution U ω lam (fun _ ↦ P) (fun _ ↦ Q) ↔
      IsStaticSeparatedLaxSolution U ω lam P Q := by
  constructor
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n ↦ hsp n 0, fun n ↦ ?_⟩
    obtain ⟨h1, h2⟩ := htm n 0
    have h1' := (hasDerivAt_const (0 : ℝ) (P n)).unique h1
    have h2' := (hasDerivAt_const (0 : ℝ) (Q n)).unique h2
    refine ⟨?_, ?_⟩
    · exact (mul_eq_zero.1 h1'.symm).resolve_left I_ne_zero
    · exact (mul_eq_zero.1 h2'.symm).resolve_left I_ne_zero
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n _ ↦ hsp n, fun n t ↦ ?_⟩
    obtain ⟨h1, h2⟩ := htm n
    refine ⟨(hasDerivAt_const t (P n)).congr_deriv ?_,
      (hasDerivAt_const t (Q n)).congr_deriv ?_⟩
    · rw [h1, mul_zero]
    · rw [h2, mul_zero]

/-- Backward spatial step for `IsSeparatedLaxSolution` when $\lambda \neq 0$. -/
theorem isSeparatedLaxSolution_back {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    {P Q : ℝ → ℤ → ℂ} (hPQ : IsSeparatedLaxSolution U ω lam P Q) (n : ℤ) (t : ℝ) :
    let s : ℂ := ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ)⁻¹
    P t (n - 1) = s * (lam⁻¹ * P t n - U (n - 1) * Q t n) ∧
    Q t (n - 1) = s * (starRingEnd ℂ (U (n - 1)) * P t n + lam * Q t n) := by
  obtain ⟨hP, hQ⟩ := hPQ.1 (n - 1) t
  rw [sub_add_cancel] at hP hQ
  set s : ℂ := ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ)⁻¹
  have hpos : 0 < 1 + normSq (U (n - 1)) := by positivity [normSq_nonneg (U (n - 1))]
  have hsq : s ^ 2 * (1 + (normSq (U (n - 1)) : ℂ)) = 1 := by
    have hne : ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
    have hr : ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ) ^ 2 =
        1 + (normSq (U (n - 1)) : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hpos.le]
      push_cast
      rfl
    dsimp only [s]
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  have hns : (normSq (U (n - 1)) : ℂ) = U (n - 1) * starRingEnd ℂ (U (n - 1)) := by
    rw [mul_conj]
  refine ⟨?_, ?_⟩
  · rw [hP, hQ]
    symm
    calc s * (lam⁻¹ * (s * (lam * P t (n - 1) + U (n - 1) * Q t (n - 1))) -
            U (n - 1) * (s * (-starRingEnd ℂ (U (n - 1)) * P t (n - 1) +
              lam⁻¹ * Q t (n - 1))))
        = s ^ 2 * (lam * lam⁻¹ + U (n - 1) * starRingEnd ℂ (U (n - 1))) * P t (n - 1) := by
          ring
      _ = s ^ 2 * (1 + (normSq (U (n - 1)) : ℂ)) * P t (n - 1) := by
          rw [mul_inv_cancel₀ hlam, hns]
      _ = P t (n - 1) := by rw [hsq, one_mul]
  · rw [hP, hQ]
    symm
    calc s * (starRingEnd ℂ (U (n - 1)) * (s * (lam * P t (n - 1) + U (n - 1) * Q t (n - 1))) +
            lam * (s * (-starRingEnd ℂ (U (n - 1)) * P t (n - 1) + lam⁻¹ * Q t (n - 1))))
        = s ^ 2 * (lam * lam⁻¹ + U (n - 1) * starRingEnd ℂ (U (n - 1))) * Q t (n - 1) := by
          ring
      _ = s ^ 2 * (1 + (normSq (U (n - 1)) : ℂ)) * Q t (n - 1) := by
          rw [mul_inv_cancel₀ hlam, hns]
      _ = Q t (n - 1) := by rw [hsq, one_mul]

/-- Backward spatial step for `IsStaticSeparatedLaxSolution` when $\lambda \neq 0$. -/
theorem isStaticSeparatedLaxSolution_back {U : ℤ → ℂ} {ω : ℝ} {lam : ℂ} (hlam : lam ≠ 0)
    {P Q : ℤ → ℂ} (hPQ : IsStaticSeparatedLaxSolution U ω lam P Q) (n : ℤ) :
    let s : ℂ := ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ)⁻¹
    P (n - 1) = s * (lam⁻¹ * P n - U (n - 1) * Q n) ∧
    Q (n - 1) = s * (starRingEnd ℂ (U (n - 1)) * P n + lam * Q n) :=
  isSeparatedLaxSolution_back hlam ((isSeparatedLaxSolution_const_iff U ω lam P Q).2 hPQ) n 0

/-- Equivalence between the non-standard Lax pair on a standing wave and the separated linear Lax
system. -/
theorem isLaxPairSolution_standingWave_iff
    (U : ℤ → ℂ) (ω : ℝ) (lam : ℂ) (P Q : ℝ → ℤ → ℂ) :
    IsLaxPairSolution (standingWave U ω) lam (separatedAnsatz ω P Q) ↔
      IsSeparatedLaxSolution U ω lam P Q := by
  have hnorm : ∀ (n : ℤ) (t : ℝ), normSq (standingWave U ω t n) = normSq (U n) := by
    intro n t
    have hexp : normSq (exp (((2 * ω * t : ℝ) : ℂ) * I)) = 1 := by
      rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [standingWave_def, normSq_mul, show (2 : ℂ) * I * (ω : ℂ) * (t : ℂ) =
      ((2 * ω * t : ℝ) : ℂ) * I by push_cast; ring, hexp, mul_one]
  have hW : ∀ (n : ℤ) (t : ℝ),
      (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 +
        standingWave U ω t n * starRingEnd ℂ (standingWave U ω t (n - 1)) +
        starRingEnd ℂ (standingWave U ω t n) * standingWave U ω t (n - 1)) =
      separatedLaxW U lam n := by
    intro n t
    simp only [standingWave_def, map_mul, ← exp_conj, conj_I, conj_ofReal, conj_ofNat]
    have hexp1 : exp (2 * I * (ω : ℂ) * (t : ℂ)) *
        exp (2 * -I * (ω : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hz : 2 * I * (ω : ℂ) * (t : ℂ) + 2 * -I * (ω : ℂ) * (t : ℂ) = 0 := by ring
      rw [hz, Complex.exp_zero]
    rw [separatedLaxW_def]
    linear_combination
      (1 / 2 : ℂ) * (U n * starRingEnd ℂ (U (n - 1)) +
        starRingEnd ℂ (U n) * U (n - 1)) * hexp1
  constructor
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
    · have h0 := congrArg (fun f ↦ f 0) (hsp n t)
      have h1 := congrArg (fun f ↦ f 1) (hsp n t)
      rw [laxSpaceMatrix_mulVec, hnorm] at h0 h1
      simp only [separatedAnsatz_zero, separatedAnsatz_one, standingWave_def] at h0 h1
      have hconj : starRingEnd ℂ (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) =
          starRingEnd ℂ (U n) * exp (-2 * I * (ω : ℂ) * (t : ℂ)) := by
        simp only [map_mul, ← exp_conj, conj_I, conj_ofReal, conj_ofNat]
        ring_nf
      rw [hconj] at h1
      have he1 : exp (I * (ω : ℂ) * (t : ℂ)) ≠ 0 := exp_ne_zero _
      have he2 : exp (-I * (ω : ℂ) * (t : ℂ)) ≠ 0 := exp_ne_zero _
      have hexp_pos : exp (2 * I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) =
          exp (I * (ω : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        ring_nf
      have hexp_neg : exp (-2 * I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) =
          exp (-I * (ω : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        ring_nf
      refine ⟨mul_right_cancel₀ he1 ?_, mul_right_cancel₀ he2 ?_⟩
      · rw [h0]
        linear_combination
          ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹ * U n * Q t n * hexp_pos
      · rw [h1]
        linear_combination
          -((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹ *
            starRingEnd ℂ (U n) * P t n * hexp_neg
    · have ht0 := htm n t 0
      have ht1 := htm n t 1
      rw [laxTimeMatrix_mulVec] at ht0 ht1
      dsimp only at ht0 ht1
      rw [hW] at ht0 ht1
      simp only [separatedAnsatz_zero, separatedAnsatz_one] at ht0 ht1
      have hlin1 : HasDerivAt (fun τ : ℝ ↦ -I * (ω : ℂ) * (τ : ℂ)) (-I * (ω : ℂ)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-I * (ω : ℂ))
      have hlin2 : HasDerivAt (fun τ : ℝ ↦ I * (ω : ℂ) * (τ : ℂ)) (I * (ω : ℂ)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * (ω : ℂ))
      have hp_eq : (fun τ : ℝ ↦ P τ n) =
          fun τ : ℝ ↦ (P τ n * exp (I * (ω : ℂ) * (τ : ℂ))) *
            exp (-I * (ω : ℂ) * (τ : ℂ)) := by
        ext τ
        rw [mul_assoc, ← Complex.exp_add]
        have hz : I * (ω : ℂ) * (τ : ℂ) + -I * (ω : ℂ) * (τ : ℂ) = 0 := by ring
        rw [hz, Complex.exp_zero, mul_one]
      have hq_eq : (fun τ : ℝ ↦ Q τ n) =
          fun τ : ℝ ↦ (Q τ n * exp (-I * (ω : ℂ) * (τ : ℂ))) *
            exp (I * (ω : ℂ) * (τ : ℂ)) := by
        ext τ
        rw [mul_assoc, ← Complex.exp_add]
        have hz : -I * (ω : ℂ) * (τ : ℂ) + I * (ω : ℂ) * (τ : ℂ) = 0 := by ring
        rw [hz, Complex.exp_zero, mul_one]
      refine ⟨?_, ?_⟩
      · rw [hp_eq]
        refine (ht0.mul hlin1.cexp).congr_deriv ?_
        simp only [standingWave_def]
        have hexp_a : exp (I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add]
          have hz : I * (ω : ℂ) * (t : ℂ) + -I * (ω : ℂ) * (t : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero]
        have hexp_b : exp (2 * I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) *
            exp (-I * (ω : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          have hz : 2 * I * (ω : ℂ) * (t : ℂ) + -I * (ω : ℂ) * (t : ℂ) +
              -I * (ω : ℂ) * (t : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero]
        calc (I * separatedLaxW U lam n * (P t n * exp (I * (ω : ℂ) * (t : ℂ))) +
              I * (lam * (U n * exp (2 * I * (ω : ℂ) * (t : ℂ))) -
                lam⁻¹ * (U (n - 1) * exp (2 * I * (ω : ℂ) * (t : ℂ)))) *
                (Q t n * exp (-I * (ω : ℂ) * (t : ℂ)))) *
                exp (-I * (ω : ℂ) * (t : ℂ)) +
              P t n * exp (I * (ω : ℂ) * (t : ℂ)) *
                (exp (-I * (ω : ℂ) * (t : ℂ)) * (-I * (ω : ℂ)))
            = I * (separatedLaxW U lam n - (ω : ℂ)) * P t n *
                (exp (I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ))) +
              I * (lam * U n - lam⁻¹ * U (n - 1)) * Q t n *
                (exp (2 * I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) *
                  exp (-I * (ω : ℂ) * (t : ℂ))) := by ring
          _ = I * ((separatedLaxW U lam n - (ω : ℂ)) * P t n +
                (lam * U n - lam⁻¹ * U (n - 1)) * Q t n) := by
              rw [hexp_a, hexp_b]
              ring
      · rw [hq_eq]
        refine (ht1.mul hlin2.cexp).congr_deriv ?_
        simp only [standingWave_def, map_mul, ← exp_conj, conj_I, conj_ofReal, conj_ofNat]
        have hexp_a : exp (-I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add]
          have hz : -I * (ω : ℂ) * (t : ℂ) + I * (ω : ℂ) * (t : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero]
        have hexp_b : exp (2 * -I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) *
            exp (I * (ω : ℂ) * (t : ℂ)) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          have hz : 2 * -I * (ω : ℂ) * (t : ℂ) + I * (ω : ℂ) * (t : ℂ) +
              I * (ω : ℂ) * (t : ℂ) = 0 := by ring
          rw [hz, Complex.exp_zero]
        calc (I * (-lam * (starRingEnd ℂ (U (n - 1)) * exp (2 * -I * (ω : ℂ) * (t : ℂ))) +
                lam⁻¹ * (starRingEnd ℂ (U n) * exp (2 * -I * (ω : ℂ) * (t : ℂ)))) *
                (P t n * exp (I * (ω : ℂ) * (t : ℂ))) +
              -I * separatedLaxW U lam n * (Q t n * exp (-I * (ω : ℂ) * (t : ℂ)))) *
                exp (I * (ω : ℂ) * (t : ℂ)) +
              Q t n * exp (-I * (ω : ℂ) * (t : ℂ)) *
                (exp (I * (ω : ℂ) * (t : ℂ)) * (I * (ω : ℂ)))
            = I * (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P t n *
                (exp (2 * -I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) *
                  exp (I * (ω : ℂ) * (t : ℂ))) +
              I * ((ω : ℂ) - separatedLaxW U lam n) * Q t n *
                (exp (-I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ))) := by ring
          _ = I * ((-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * P t n +
                ((ω : ℂ) - separatedLaxW U lam n) * Q t n) := by
              rw [hexp_a, hexp_b]
              ring
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n t ↦ ?_, fun n t i ↦ ?_⟩
    · obtain ⟨hP, hQ⟩ := hsp n t
      ext i
      rw [laxSpaceMatrix_mulVec, hnorm]
      fin_cases i
      · change separatedAnsatz ω P Q t (n + 1) 0 = _
        dsimp only
        simp only [separatedAnsatz_zero, separatedAnsatz_one, standingWave_def, hP]
        have hexp : exp (2 * I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) =
            exp (I * (ω : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          ring_nf
        linear_combination
          ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹ * U n * Q t n * hexp.symm
      · change separatedAnsatz ω P Q t (n + 1) 1 = _
        dsimp only
        simp only [separatedAnsatz_zero, separatedAnsatz_one, standingWave_def, hQ, map_mul,
          ← exp_conj, conj_I, conj_ofReal, conj_ofNat]
        have hexp : exp (2 * -I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) =
            exp (-I * (ω : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          ring_nf
        linear_combination
          -((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹ *
            starRingEnd ℂ (U n) * P t n * hexp.symm
    · obtain ⟨htP, htQ⟩ := htm n t
      have hlin1 : HasDerivAt (fun τ : ℝ ↦ I * (ω : ℂ) * (τ : ℂ)) (I * (ω : ℂ)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * (ω : ℂ))
      have hlin2 : HasDerivAt (fun τ : ℝ ↦ -I * (ω : ℂ) * (τ : ℂ)) (-I * (ω : ℂ)) t := by
        simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-I * (ω : ℂ))
      rw [laxTimeMatrix_mulVec]
      fin_cases i
      · change HasDerivAt (fun s ↦ separatedAnsatz ω P Q s n 0) _ t
        dsimp only
        rw [hW]
        simp only [separatedAnsatz_zero]
        refine (htP.mul hlin1.cexp).congr_deriv ?_
        simp only [separatedAnsatz_one, standingWave_def]
        have hexp : exp (2 * I * (ω : ℂ) * (t : ℂ)) * exp (-I * (ω : ℂ) * (t : ℂ)) =
            exp (I * (ω : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          ring_nf
        linear_combination I * (lam * U n - lam⁻¹ * U (n - 1)) * Q t n * hexp.symm
      · change HasDerivAt (fun s ↦ separatedAnsatz ω P Q s n 1) _ t
        dsimp only
        rw [hW]
        simp only [separatedAnsatz_one]
        refine (htQ.mul hlin2.cexp).congr_deriv ?_
        simp only [separatedAnsatz_zero, standingWave_def, map_mul,
          ← exp_conj, conj_I, conj_ofReal, conj_ofNat]
        have hexp : exp (2 * -I * (ω : ℂ) * (t : ℂ)) * exp (I * (ω : ℂ) * (t : ℂ)) =
            exp (-I * (ω : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          ring_nf
        linear_combination
          I * (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) *
            P t n * hexp.symm

/-- Separation of variables $(P_n(t), Q_n(t)) = (\hat{P}_n e^{\Omega t}, \hat{Q}_n e^{\Omega t})$
reduces `IsSeparatedLaxSolution` to an algebraic system in $n \in \mathbb{Z}$. -/
theorem isSeparatedLaxSolution_mul_exp_iff
    (U : ℤ → ℂ) (ω : ℝ) (lam Ω : ℂ) (Phat Qhat : ℤ → ℂ) :
    IsSeparatedLaxSolution U ω lam
        (fun t n ↦ Phat n * exp (Ω * (t : ℂ)))
        (fun t n ↦ Qhat n * exp (Ω * (t : ℂ))) ↔
      (∀ n : ℤ,
        let s : ℂ := ((Real.sqrt (1 + normSq (U n)) : ℝ) : ℂ)⁻¹
        Phat (n + 1) = s * (lam * Phat n + U n * Qhat n) ∧
        Qhat (n + 1) = s * (-starRingEnd ℂ (U n) * Phat n + lam⁻¹ * Qhat n)) ∧
      (∀ n : ℤ,
        (separatedLaxW U lam n - (ω : ℂ) + I * Ω) * Phat n +
          (lam * U n - lam⁻¹ * U (n - 1)) * Qhat n = 0 ∧
        (-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * Phat n +
          (I * Ω + (ω : ℂ) - separatedLaxW U lam n) * Qhat n = 0) := by
  have hderiv : ∀ (c : ℂ) (t : ℝ),
      HasDerivAt (fun τ : ℝ ↦ c * exp (Ω * (τ : ℂ))) (c * (exp (Ω * (t : ℂ)) * Ω)) t := by
    intro c t
    have hlin : HasDerivAt (fun τ : ℝ ↦ Ω * (τ : ℂ)) Ω t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul Ω
    exact hlin.cexp.const_mul c
  constructor
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hsp n 0
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1 h2
      exact ⟨h1, h2⟩
    · obtain ⟨ht1, ht2⟩ := htm n 0
      have h1 := (hderiv (Phat n) 0).unique ht1
      have h2 := (hderiv (Qhat n) 0).unique ht2
      simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h1 h2
      refine ⟨?_, ?_⟩
      · linear_combination
          I * h1 + ((separatedLaxW U lam n - (ω : ℂ)) * Phat n +
            (lam * U n - lam⁻¹ * U (n - 1)) * Qhat n) * I_sq
      · linear_combination
          I * h2 + ((-lam * starRingEnd ℂ (U (n - 1)) + lam⁻¹ * starRingEnd ℂ (U n)) * Phat n +
            ((ω : ℂ) - separatedLaxW U lam n) * Qhat n) * I_sq
  · rintro ⟨hsp, htm⟩
    refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hsp n
      dsimp only
      rw [h1, h2]
      refine ⟨by ring, by ring⟩
    · obtain ⟨h1, h2⟩ := htm n
      refine ⟨(hderiv (Phat n) t).congr_deriv ?_, (hderiv (Qhat n) t).congr_deriv ?_⟩
      · linear_combination -I * h1 * exp (Ω * (t : ℂ)) +
          Phat n * Ω * exp (Ω * (t : ℂ)) * I_sq
      · linear_combination -I * h2 * exp (Ω * (t : ℂ)) +
          Qhat n * Ω * exp (Ω * (t : ℂ)) * I_sq

/-! ### Squared eigenfunctions and spectral stability -/

/-- Squared-eigenfunction map
$v_n = \lambda P_n^2 - \bar{\lambda}^{-1} \bar{Q}_n^2 + U_n (P_n Q_n + \bar{P}_n \bar{Q}_n)$. -/
noncomputable def squaredEigenfunction
    (U : ℤ → ℂ) (lam : ℂ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) : ℂ :=
  lam * P t n ^ 2 - (starRingEnd ℂ lam)⁻¹ * starRingEnd ℂ (Q t n) ^ 2 +
    U n * (P t n * Q t n + starRingEnd ℂ (P t n) * starRingEnd ℂ (Q t n))

@[simp]
theorem squaredEigenfunction_def (U : ℤ → ℂ) (lam : ℂ) (P Q : ℝ → ℤ → ℂ) (t : ℝ) (n : ℤ) :
    squaredEigenfunction U lam P Q t n =
      lam * P t n ^ 2 - (starRingEnd ℂ lam)⁻¹ * starRingEnd ℂ (Q t n) ^ 2 +
        U n * (P t n * Q t n + starRingEnd ℂ (P t n) * starRingEnd ℂ (Q t n)) :=
  rfl

/-- Squared eigenfunctions of the separated linear Lax system solve the linearized
Ablowitz--Ladik equation. -/
theorem isLinearizedALSolution_squaredEigenfunction
    {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω)
    {lam : ℂ} (hlam : lam ≠ 0) {P Q : ℝ → ℤ → ℂ}
    (hPQ : IsSeparatedLaxSolution U ω lam P Q) :
    IsLinearizedALSolution U ω (squaredEigenfunction U lam P Q) := by
  have hlam_conj : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ by rw [mul_conj]
  intro n t
  obtain ⟨hP_fwd, hQ_fwd⟩ := hPQ.1 n t
  obtain ⟨hP_bwd, hQ_bwd⟩ := isSeparatedLaxSolution_back hlam hPQ n t
  obtain ⟨hdP, hdQ⟩ := hPQ.2 n t
  set Pn := P t n
  set Qn := Q t n
  set Pnb := starRingEnd ℂ Pn
  set Qnb := starRingEnd ℂ Qn
  set Un := U n
  set Unp1 := U (n + 1)
  set Unm1 := U (n - 1)
  set Unb := starRingEnd ℂ Un
  set Unp1b := starRingEnd ℂ Unp1
  set Unm1b := starRingEnd ℂ Unm1
  set lamb := starRingEnd ℂ lam
  set Wn := separatedLaxW U lam n
  set Wnb := separatedLaxW U lamb n
  have hW_conj : starRingEnd ℂ Wn = Wnb := by
    simp only [Wn, Wnb, lamb, separatedLaxW_def, map_mul, map_div₀, map_one, map_ofNat,
      map_add, map_pow, map_inv₀, conj_conj]
    ring
  set dP : ℂ := I * ((Wn - (ω : ℂ)) * Pn + (lam * Un - lam⁻¹ * Unm1) * Qn)
  set dQ : ℂ := I * ((-lam * Unm1b + lam⁻¹ * Unb) * Pn + ((ω : ℂ) - Wn) * Qn)
  have hdP' : HasDerivAt (fun s ↦ P s n) dP t := hdP
  have hdQ' : HasDerivAt (fun s ↦ Q s n) dQ t := hdQ
  have hdPb : HasDerivAt (fun s ↦ starRingEnd ℂ (P s n)) (starRingEnd ℂ dP) t := hdP'.star
  have hdQb : HasDerivAt (fun s ↦ starRingEnd ℂ (Q s n)) (starRingEnd ℂ dQ) t := hdQ'.star
  have hdv0 :=
    (((hdP'.pow 2).const_mul lam).sub ((hdQb.pow 2).const_mul lamb⁻¹)).add
      (((hdP'.mul hdQ').add (hdPb.mul hdQb)).const_mul Un)
  have hdv : HasDerivAt (fun s ↦ squaredEigenfunction U lam P Q s n)
      (lam * (2 * Pn * dP) - lamb⁻¹ * (2 * Qnb * starRingEnd ℂ dQ) +
        Un * ((dP * Qn + Pn * dQ) + (starRingEnd ℂ dP * Qnb + Pnb * starRingEnd ℂ dQ))) t := by
    simp only [squaredEigenfunction_def]
    exact hdv0.congr_deriv (by simp only [Pn, Qn, Pnb, Qnb]; ring)
  refine hdv.congr_deriv ?_
  set sn : ℂ := ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ)⁻¹
  have hsn_conj : starRingEnd ℂ sn = sn := by simp [sn]
  have hpos_n : 0 < 1 + normSq Un := by positivity [normSq_nonneg Un]
  have hsn_sq : sn ^ 2 * (1 + (normSq Un : ℂ)) = 1 := by
    have hne : ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_n)
    have hr : ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ) ^ 2 = 1 + (normSq Un : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hpos_n.le]
      push_cast
      rfl
    dsimp only [sn]
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  set snm1 : ℂ := ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ)⁻¹
  have hsnm1_conj : starRingEnd ℂ snm1 = snm1 := by simp [snm1]
  have hpos_nm1 : 0 < 1 + normSq Unm1 := by positivity [normSq_nonneg Unm1]
  have hsnm1_sq : snm1 ^ 2 * (1 + (normSq Unm1 : ℂ)) = 1 := by
    have hne : ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_nm1)
    have hr : ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ) ^ 2 = 1 + (normSq Unm1 : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hpos_nm1.le]
      push_cast
      rfl
    dsimp only [snm1]
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  have hns_n : (normSq Un : ℂ) = Un * Unb := hns Un
  have hns_nm1 : (normSq Unm1 : ℂ) = Unm1 * Unm1b := hns Unm1
  have hP_fwd_b : starRingEnd ℂ (P t (n + 1)) = sn * (lamb * Pnb + Unb * Qnb) := by
    rw [hP_fwd]
    simp only [map_mul, map_add, hsn_conj]
    rfl
  have hQ_fwd_b : starRingEnd ℂ (Q t (n + 1)) = sn * (-Un * Pnb + lamb⁻¹ * Qnb) := by
    rw [hQ_fwd]
    simp only [map_mul, map_add, map_neg, map_inv₀, hsn_conj]
    dsimp only [Unb]
    rw [conj_conj]
  have hP_bwd_b : starRingEnd ℂ (P t (n - 1)) = snm1 * (lamb⁻¹ * Pnb - Unm1b * Qnb) := by
    rw [hP_bwd]
    simp only [map_mul, map_sub, map_inv₀, hsnm1_conj]
    rfl
  have hQ_bwd_b : starRingEnd ℂ (Q t (n - 1)) = snm1 * (Unm1 * Pnb + lamb * Qnb) := by
    rw [hQ_bwd]
    simp only [map_mul, map_add, hsnm1_conj]
    dsimp only [Unm1b]
    rw [conj_conj]
  have hv_np1 : (1 + (normSq Un : ℂ)) * squaredEigenfunction U lam P Q t (n + 1) =
      Pn ^ 2 * (lam ^ 3 - lam * Unp1 * Unb) +
      Pn * Qn * (2 * lam ^ 2 * Un + Unp1 * (1 - (normSq Un : ℂ))) +
      Qn ^ 2 * (lam * Un ^ 2 + lam⁻¹ * Un * Unp1) -
      Pnb ^ 2 * (lamb⁻¹ * Un ^ 2 + lamb * Un * Unp1) +
      Pnb * Qnb * (2 * lamb⁻¹ ^ 2 * Un + Unp1 * (1 - (normSq Un : ℂ))) +
      Qnb ^ 2 * (lamb⁻¹ * Unp1 * Unb - lamb⁻¹ ^ 3) := by
    simp only [squaredEigenfunction_def]
    rw [hQ_fwd_b, hP_fwd_b, hP_fwd, hQ_fwd]
    change (1 + (normSq Un : ℂ)) *
        (lam * (sn * (lam * Pn + Un * Qn)) ^ 2 -
          lamb⁻¹ * (sn * (-Un * Pnb + lamb⁻¹ * Qnb)) ^ 2 +
          Unp1 * (sn * (lam * Pn + Un * Qn) * (sn * (-Unb * Pn + lam⁻¹ * Qn)) +
            sn * (lamb * Pnb + Unb * Qnb) * (sn * (-Un * Pnb + lamb⁻¹ * Qnb)))) = _
    have halg : (1 + (normSq Un : ℂ)) *
        (lam * (sn * (lam * Pn + Un * Qn)) ^ 2 -
          lamb⁻¹ * (sn * (-Un * Pnb + lamb⁻¹ * Qnb)) ^ 2 +
          Unp1 * (sn * (lam * Pn + Un * Qn) * (sn * (-Unb * Pn + lam⁻¹ * Qn)) +
            sn * (lamb * Pnb + Unb * Qnb) * (sn * (-Un * Pnb + lamb⁻¹ * Qnb)))) =
        (sn ^ 2 * (1 + (normSq Un : ℂ))) *
          (lam * (lam * Pn + Un * Qn) ^ 2 -
            lamb⁻¹ * (-Un * Pnb + lamb⁻¹ * Qnb) ^ 2 +
            Unp1 * ((lam * Pn + Un * Qn) * (-Unb * Pn + lam⁻¹ * Qn) +
              (lamb * Pnb + Unb * Qnb) * (-Un * Pnb + lamb⁻¹ * Qnb))) := by
      ring
    rw [halg, hsn_sq, one_mul, hns_n]
    field_simp [hlam, hlam_conj]
    ring
  have hv_nm1 : squaredEigenfunction U lam P Q t (n - 1) =
      lam⁻¹ * Pn ^ 2 - lamb * Qnb ^ 2 - Unm1 * (Pn * Qn + Pnb * Qnb) := by
    simp only [squaredEigenfunction_def]
    rw [hQ_bwd_b, hP_bwd_b, hP_bwd, hQ_bwd]
    change lam * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn)) ^ 2 -
        lamb⁻¹ * (snm1 * (Unm1 * Pnb + lamb * Qnb)) ^ 2 +
        Unm1 * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn) * (snm1 * (Unm1b * Pn + lam * Qn)) +
          snm1 * (lamb⁻¹ * Pnb - Unm1b * Qnb) * (snm1 * (Unm1 * Pnb + lamb * Qnb))) = _
    have halg : lam * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn)) ^ 2 -
        lamb⁻¹ * (snm1 * (Unm1 * Pnb + lamb * Qnb)) ^ 2 +
        Unm1 * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn) * (snm1 * (Unm1b * Pn + lam * Qn)) +
          snm1 * (lamb⁻¹ * Pnb - Unm1b * Qnb) * (snm1 * (Unm1 * Pnb + lamb * Qnb))) =
        (snm1 ^ 2 * (1 + (normSq Unm1 : ℂ))) *
          (lam⁻¹ * Pn ^ 2 - lamb * Qnb ^ 2 - Unm1 * (Pn * Qn + Pnb * Qnb)) := by
      rw [hns_nm1]
      field_simp [hlam, hlam_conj]
      ring
    rw [halg, hsnm1_sq, one_mul]
  have hconj_v : Un * starRingEnd ℂ (squaredEigenfunction U lam P Q t n) +
      Unb * squaredEigenfunction U lam P Q t n =
      lam * Unb * Pn ^ 2 - lam⁻¹ * Un * Qn ^ 2 + lamb * Un * Pnb ^ 2 -
      lamb⁻¹ * Unb * Qnb ^ 2 + 2 * (normSq Un : ℂ) * (Pn * Qn + Pnb * Qnb) := by
    simp only [squaredEigenfunction_def, map_add, map_sub, map_mul, map_pow, map_inv₀,
      conj_conj]
    rw [hns Un]
    ring
  have hdPb_eq : starRingEnd ℂ dP =
      -I * ((Wnb - (ω : ℂ)) * Pnb + (lamb * Unb - lamb⁻¹ * Unm1b) * Qnb) := by
    simp only [dP, map_mul, conj_I, map_sub, map_add, map_inv₀, conj_ofReal, hW_conj]
    dsimp only [Wnb, lamb, Unb, Unm1b, Pnb, Qnb]
  have hdQb_eq : starRingEnd ℂ dQ =
      -I * ((-lamb * Unm1 + lamb⁻¹ * Un) * Pnb + ((ω : ℂ) - Wnb) * Qnb) := by
    simp only [dQ, map_mul, conj_I, map_sub, map_add, map_neg, map_inv₀, conj_ofReal, hW_conj]
    dsimp only [Wnb, lamb, Un, Unm1, Unb, Unm1b, Pnb, Qnb]
    simp only [conj_conj]
  have hU_eq : (1 + Un * Unb) * (Unp1 + Unm1) = 2 * (ω : ℂ) * Un := by
    rw [← hns_n]
    exact hU n
  have hWn_eq : Wn = (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + Un * Unm1b + Unb * Unm1) := rfl
  have hWnb_eq : Wnb = (1 / 2 : ℂ) * (lamb ^ 2 + lamb⁻¹ ^ 2 + Un * Unm1b + Unb * Unm1) := by
    simp only [Wnb, separatedLaxW_def]
    ring
  have hgoal : I * (lam * (2 * Pn * dP) - lamb⁻¹ * (2 * Qnb * starRingEnd ℂ dQ) +
        Un * ((dP * Qn + Pn * dQ) + (starRingEnd ℂ dP * Qnb + Pnb * starRingEnd ℂ dQ))) -
      2 * (ω : ℂ) * squaredEigenfunction U lam P Q t n +
      (1 + (normSq Un : ℂ)) * (squaredEigenfunction U lam P Q t (n + 1) +
        squaredEigenfunction U lam P Q t (n - 1)) +
      (Unp1 + Unm1) * (Un * starRingEnd ℂ (squaredEigenfunction U lam P Q t n) +
        Unb * squaredEigenfunction U lam P Q t n) = 0 := by
    rw [mul_add (1 + (normSq Un : ℂ)), hv_np1, hv_nm1, hconj_v, hdPb_eq, hdQb_eq]
    have hsq_n : squaredEigenfunction U lam P Q t n =
        lam * Pn ^ 2 - lamb⁻¹ * Qnb ^ 2 + Un * (Pn * Qn + Pnb * Qnb) := rfl
    rw [hsq_n]
    dsimp only [dP, dQ]
    rw [hWn_eq, hWnb_eq, hns_n]
    field_simp [hlam, hlam_conj]
    linear_combination
      2 * lam ^ 2 * lamb ^ 3 * (Pn * Qn + Pnb * Qnb) * hU_eq +
      (lam * Pn ^ 2 * Un * Unb * lamb ^ 3 * 2 + lam * Pn ^ 2 * lamb ^ 3 * 2 -
        lam * Un * Unm1 * Qn ^ 2 * lamb ^ 3 * 2 - lam ^ 2 * Pn * Unm1 * Qn * lamb ^ 3 * 4 -
        lam ^ 2 * Un * Unb * lamb ^ 4 * Qnb ^ 2 * 2 +
        lam ^ 2 * Un * Unm1 * lamb ^ 4 * Pnb ^ 2 * 2 +
        lam ^ 2 * Un * lamb * Qnb * Pnb * 4 - lam ^ 2 * Un ^ 2 * lamb ^ 2 * Pnb ^ 2 * 2 -
        lam ^ 2 * Unb * Unm1 * lamb ^ 2 * Qnb ^ 2 * 2 -
        lam ^ 2 * Unm1 * lamb ^ 3 * Qnb * Pnb * 4 +
        lam ^ 2 * (ω : ℂ) * lamb ^ 2 * Qnb ^ 2 * 4 - lam ^ 2 * lamb ^ 4 * Qnb ^ 2 * 2 -
        lam ^ 2 * Qnb ^ 2 * 2 + lam ^ 3 * Pn ^ 2 * Unb * Unm1 * lamb ^ 3 * 2 -
        lam ^ 3 * Pn ^ 2 * (ω : ℂ) * lamb ^ 3 * 4 + lam ^ 3 * Un ^ 2 * Qn ^ 2 * lamb ^ 3 * 2 +
        lam ^ 4 * Pn * Un * Qn * lamb ^ 3 * 4 + lam ^ 5 * Pn ^ 2 * lamb ^ 3 * 2) * I_sq
  linear_combination -I * hgoal +
    (lam * (2 * Pn * dP) - lamb⁻¹ * (2 * Qnb * starRingEnd ℂ dQ) +
      Un * ((dP * Qn + Pn * dQ) + (starRingEnd ℂ dP * Qnb + Pnb * starRingEnd ℂ dQ))) * I_sq

/-- First spectral-stability branch $(V_n, \tilde{V}_n, 2\Omega)$ induced by a separated Lax
eigenfunction $(P_n(t), Q_n(t)) = (\hat{P}_n e^{\Omega t}, \hat{Q}_n e^{\Omega t})$. -/
theorem isSpectralStabilityEigenfunction_of_separated
    {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω)
    {lam : ℂ} (hlam : lam ≠ 0) (Ω : ℂ) {Phat Qhat : ℤ → ℂ}
    (hsep : IsSeparatedLaxSolution U ω lam
      (fun t n ↦ Phat n * exp (Ω * (t : ℂ)))
      (fun t n ↦ Qhat n * exp (Ω * (t : ℂ)))) :
    IsSpectralStabilityEigenfunction U ω (2 * Ω)
      (fun n ↦ lam * Phat n ^ 2 + U n * Phat n * Qhat n)
      (fun n ↦ -lam⁻¹ * Qhat n ^ 2 + starRingEnd ℂ (U n) * Phat n * Qhat n) := by
  obtain ⟨hsp, htm⟩ := (isSeparatedLaxSolution_mul_exp_iff U ω lam Ω Phat Qhat).1 hsep
  have hns : ∀ z : ℂ, (normSq z : ℂ) = z * starRingEnd ℂ z := fun z ↦ by rw [mul_conj]
  intro n
  obtain ⟨hPf, hQf⟩ := hsp n
  obtain ⟨ht1, ht2⟩ := htm n
  have hback : let s : ℂ := ((Real.sqrt (1 + normSq (U (n - 1))) : ℝ) : ℂ)⁻¹
      Phat (n - 1) = s * (lam⁻¹ * Phat n - U (n - 1) * Qhat n) ∧
      Qhat (n - 1) = s * (starRingEnd ℂ (U (n - 1)) * Phat n + lam * Qhat n) := by
    have hb := isSeparatedLaxSolution_back hlam hsep n 0
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hb
    exact hb
  obtain ⟨hPb, hQb⟩ := hback
  set Pn := Phat n
  set Qn := Qhat n
  set Un := U n
  set Unp1 := U (n + 1)
  set Unm1 := U (n - 1)
  set Unb := starRingEnd ℂ Un
  set Unp1b := starRingEnd ℂ Unp1
  set Unm1b := starRingEnd ℂ Unm1
  set Wn := separatedLaxW U lam n
  set sn : ℂ := ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ)⁻¹
  have hpos_n : 0 < 1 + normSq Un := by positivity [normSq_nonneg Un]
  have hsn_sq : sn ^ 2 * (1 + (normSq Un : ℂ)) = 1 := by
    have hne : ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_n)
    have hr : ((Real.sqrt (1 + normSq Un) : ℝ) : ℂ) ^ 2 = 1 + (normSq Un : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hpos_n.le]
      push_cast
      rfl
    dsimp only [sn]
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  set snm1 : ℂ := ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ)⁻¹
  have hpos_nm1 : 0 < 1 + normSq Unm1 := by positivity [normSq_nonneg Unm1]
  have hsnm1_sq : snm1 ^ 2 * (1 + (normSq Unm1 : ℂ)) = 1 := by
    have hne : ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos_nm1)
    have hr : ((Real.sqrt (1 + normSq Unm1) : ℝ) : ℂ) ^ 2 = 1 + (normSq Unm1 : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hpos_nm1.le]
      push_cast
      rfl
    dsimp only [snm1]
    rw [inv_pow, ← hr]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hne)
  have hns_n : (normSq Un : ℂ) = Un * Unb := hns Un
  have hns_nm1 : (normSq Unm1 : ℂ) = Unm1 * Unm1b := hns Unm1
  have hOmP : I * Ω * Pn = -(Wn - (ω : ℂ)) * Pn - (lam * Un - lam⁻¹ * Unm1) * Qn := by
    linear_combination ht1
  have hOmQ : I * Ω * Qn =
      -(-lam * Unm1b + lam⁻¹ * Unb) * Pn - ((ω : ℂ) - Wn) * Qn := by
    linear_combination ht2
  have hV_np1 : (1 + (normSq Un : ℂ)) *
      (lam * Phat (n + 1) ^ 2 + Unp1 * Phat (n + 1) * Qhat (n + 1)) =
      (lam ^ 3 - lam * Unp1 * Unb) * Pn ^ 2 +
      (2 * lam ^ 2 * Un + Unp1 * (1 - (normSq Un : ℂ))) * Pn * Qn +
      (lam * Un ^ 2 + lam⁻¹ * Un * Unp1) * Qn ^ 2 := by
    rw [hPf, hQf]
    have halg : (1 + (normSq Un : ℂ)) *
        (lam * (sn * (lam * Pn + Un * Qn)) ^ 2 +
          Unp1 * (sn * (lam * Pn + Un * Qn)) * (sn * (-Unb * Pn + lam⁻¹ * Qn))) =
        (sn ^ 2 * (1 + (normSq Un : ℂ))) *
          (lam * (lam * Pn + Un * Qn) ^ 2 +
            Unp1 * (lam * Pn + Un * Qn) * (-Unb * Pn + lam⁻¹ * Qn)) := by
      ring
    rw [halg, hsn_sq, one_mul, hns_n]
    field_simp [hlam]
    ring
  have hV_nm1 : lam * Phat (n - 1) ^ 2 + Unm1 * Phat (n - 1) * Qhat (n - 1) =
      lam⁻¹ * Pn ^ 2 - Unm1 * Pn * Qn := by
    rw [hPb, hQb]
    have halg : lam * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn)) ^ 2 +
        Unm1 * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn)) * (snm1 * (Unm1b * Pn + lam * Qn)) =
        (snm1 ^ 2 * (1 + (normSq Unm1 : ℂ))) * (lam⁻¹ * Pn ^ 2 - Unm1 * Pn * Qn) := by
      rw [hns_nm1]
      field_simp [hlam]
      ring
    rw [halg, hsnm1_sq, one_mul]
  have hVt_np1 : (1 + (normSq Un : ℂ)) *
      (-lam⁻¹ * Qhat (n + 1) ^ 2 + Unp1b * Phat (n + 1) * Qhat (n + 1)) =
      (-lam⁻¹ * Unb ^ 2 - lam * Unb * Unp1b) * Pn ^ 2 +
      (2 * lam⁻¹ ^ 2 * Unb + Unp1b * (1 - (normSq Un : ℂ))) * Pn * Qn +
      (lam⁻¹ * Unp1b * Un - lam⁻¹ ^ 3) * Qn ^ 2 := by
    rw [hPf, hQf]
    have halg : (1 + (normSq Un : ℂ)) *
        (-lam⁻¹ * (sn * (-Unb * Pn + lam⁻¹ * Qn)) ^ 2 +
          Unp1b * (sn * (lam * Pn + Un * Qn)) * (sn * (-Unb * Pn + lam⁻¹ * Qn))) =
        (sn ^ 2 * (1 + (normSq Un : ℂ))) *
          (-lam⁻¹ * (-Unb * Pn + lam⁻¹ * Qn) ^ 2 +
            Unp1b * (lam * Pn + Un * Qn) * (-Unb * Pn + lam⁻¹ * Qn)) := by
      ring
    rw [halg, hsn_sq, one_mul, hns_n]
    field_simp [hlam]
    ring
  have hVt_nm1 : -lam⁻¹ * Qhat (n - 1) ^ 2 + Unm1b * Phat (n - 1) * Qhat (n - 1) =
      -lam * Qn ^ 2 - Unm1b * Pn * Qn := by
    rw [hPb, hQb]
    have halg : -lam⁻¹ * (snm1 * (Unm1b * Pn + lam * Qn)) ^ 2 +
        Unm1b * (snm1 * (lam⁻¹ * Pn - Unm1 * Qn)) * (snm1 * (Unm1b * Pn + lam * Qn)) =
        (snm1 ^ 2 * (1 + (normSq Unm1 : ℂ))) * (-lam * Qn ^ 2 - Unm1b * Pn * Qn) := by
      rw [hns_nm1]
      field_simp [hlam]
      ring
    rw [halg, hsnm1_sq, one_mul]
  have hU_eq : (1 + Un * Unb) * (Unp1 + Unm1) = 2 * (ω : ℂ) * Un := by
    rw [← hns_n]
    exact hU n
  have hU_conj : (1 + Un * Unb) * (Unp1b + Unm1b) = 2 * (ω : ℂ) * Unb := by
    rw [← hns_n]
    have hc := congrArg (starRingEnd ℂ) (hU n)
    simpa [map_mul, map_add, map_one, conj_ofReal, conj_ofNat] using hc
  have hWn_eq : Wn = (1 / 2 : ℂ) * (lam ^ 2 + lam⁻¹ ^ 2 + Un * Unm1b + Unb * Unm1) := rfl
  refine ⟨?_, ?_⟩
  · have hsplit : I * (2 * Ω) * (lam * Pn ^ 2 + Un * Pn * Qn) =
        2 * lam * Pn * (I * Ω * Pn) + Un * Qn * (I * Ω * Pn) + Un * Pn * (I * Ω * Qn) := by
      ring
    change I * (2 * Ω) * (lam * Pn ^ 2 + Un * Pn * Qn) -
        2 * (ω : ℂ) * (lam * Pn ^ 2 + Un * Pn * Qn) +
        (1 + (normSq Un : ℂ)) *
          ((lam * Phat (n + 1) ^ 2 + Unp1 * Phat (n + 1) * Qhat (n + 1)) +
           (lam * Phat (n - 1) ^ 2 + Unm1 * Phat (n - 1) * Qhat (n - 1))) +
        (Unp1 + Unm1) * (Un * (-lam⁻¹ * Qn ^ 2 + Unb * Pn * Qn) +
          Unb * (lam * Pn ^ 2 + Un * Pn * Qn)) = 0
    rw [hsplit, hOmP, hOmQ, mul_add (1 + (normSq Un : ℂ)), hV_np1, hV_nm1, hWn_eq, hns_n]
    field_simp [hlam]
    linear_combination 2 * lam ^ 2 * Pn * Qn * hU_eq
  · have hsplit : -I * (2 * Ω) * (-lam⁻¹ * Qn ^ 2 + Unb * Pn * Qn) =
        2 * lam⁻¹ * Qn * (I * Ω * Qn) - Unb * Qn * (I * Ω * Pn) - Unb * Pn * (I * Ω * Qn) := by
      ring
    change -I * (2 * Ω) * (-lam⁻¹ * Qn ^ 2 + Unb * Pn * Qn) -
        2 * (ω : ℂ) * (-lam⁻¹ * Qn ^ 2 + Unb * Pn * Qn) +
        (1 + (normSq Un : ℂ)) *
          ((-lam⁻¹ * Qhat (n + 1) ^ 2 + Unp1b * Phat (n + 1) * Qhat (n + 1)) +
           (-lam⁻¹ * Qhat (n - 1) ^ 2 + Unm1b * Phat (n - 1) * Qhat (n - 1))) +
        (Unp1b + Unm1b) * (Unb * (lam * Pn ^ 2 + Un * Pn * Qn) +
          Un * (-lam⁻¹ * Qn ^ 2 + Unb * Pn * Qn)) = 0
    rw [hsplit, hOmP, hOmQ, mul_add (1 + (normSq Un : ℂ)), hVt_np1, hVt_nm1, hWn_eq, hns_n]
    field_simp [hlam]
    linear_combination 2 * lam ^ 3 * Pn * Qn * hU_conj

/-- Conjugate spectral-stability branch $(V_n, \tilde{V}_n, 2\bar{\Omega})$ induced by a separated
Lax eigenfunction. -/
theorem isSpectralStabilityEigenfunction_conj_of_separated
    {U : ℤ → ℂ} {ω : ℝ} (hU : IsStandingWaveProfile U ω)
    {lam : ℂ} (hlam : lam ≠ 0) (Ω : ℂ) {Phat Qhat : ℤ → ℂ}
    (hsep : IsSeparatedLaxSolution U ω lam
      (fun t n ↦ Phat n * exp (Ω * (t : ℂ)))
      (fun t n ↦ Qhat n * exp (Ω * (t : ℂ)))) :
    IsSpectralStabilityEigenfunction U ω (2 * starRingEnd ℂ Ω)
      (fun n ↦ -(starRingEnd ℂ lam)⁻¹ * starRingEnd ℂ (Qhat n) ^ 2 +
        U n * starRingEnd ℂ (Phat n) * starRingEnd ℂ (Qhat n))
      (fun n ↦ starRingEnd ℂ lam * starRingEnd ℂ (Phat n) ^ 2 +
        starRingEnd ℂ (U n) * starRingEnd ℂ (Phat n) * starRingEnd ℂ (Qhat n)) := by
  set Ub : ℤ → ℂ := fun n ↦ starRingEnd ℂ (U n)
  have hUb : IsStandingWaveProfile Ub ω := by
    intro n
    have hc := congrArg (starRingEnd ℂ) (hU n)
    simpa [Ub, normSq_conj, map_mul, map_add, map_one, conj_ofReal, conj_ofNat] using hc
  have hlam_b : starRingEnd ℂ lam ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  obtain ⟨hsp, htm⟩ := (isSeparatedLaxSolution_mul_exp_iff U ω lam Ω Phat Qhat).1 hsep
  have hsep_b : IsSeparatedLaxSolution Ub ω (starRingEnd ℂ lam)
      (fun t n ↦ starRingEnd ℂ (Phat n) * exp (-starRingEnd ℂ Ω * (t : ℂ)))
      (fun t n ↦ starRingEnd ℂ (Qhat n) * exp (-starRingEnd ℂ Ω * (t : ℂ))) := by
    rw [isSeparatedLaxSolution_mul_exp_iff]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := hsp n
      have h1' := congrArg (starRingEnd ℂ) h1
      have h2' := congrArg (starRingEnd ℂ) h2
      simp only [map_mul, map_add, map_neg, map_inv₀, conj_ofReal] at h1' h2'
      simpa only [Ub, normSq_conj] using ⟨h1', h2'⟩
    · obtain ⟨h1, h2⟩ := htm n
      have hW : separatedLaxW Ub (starRingEnd ℂ lam) n = starRingEnd ℂ (separatedLaxW U lam n) := by
        simp only [Ub, separatedLaxW_def, map_mul, map_div₀, map_one, map_ofNat, map_add, map_pow,
          map_inv₀, conj_conj]
      have h1' := congrArg (starRingEnd ℂ) h1
      have h2' := congrArg (starRingEnd ℂ) h2
      simp only [map_add, map_sub, map_mul, map_neg, map_inv₀, conj_I, conj_ofReal,
        map_zero] at h1' h2'
      rw [hW]
      refine ⟨?_, ?_⟩
      · linear_combination h1'
      · linear_combination h2'
  have hbranch := isSpectralStabilityEigenfunction_of_separated
    hUb hlam_b (-starRingEnd ℂ Ω) hsep_b
  intro n
  obtain ⟨heq1, heq2⟩ := hbranch n
  simp only [Ub, normSq_conj, conj_conj] at heq1 heq2
  refine ⟨?_, ?_⟩
  · linear_combination heq2
  · linear_combination heq1

end Papers.arxiv_2303_17052

end
