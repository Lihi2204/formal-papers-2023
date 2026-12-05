module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Continuous and Discrete Laguerre Domain Bases and Inner Products

This module formalizes the Laguerre-domain framework of Section 2 of `arXiv:2306.11805`:
continuous-time Laguerre shift `T_c(s)`, Laplace-domain basis functions `ℓ_k(s)`, time-domain
basis functions `ℓ_k(t)`, imaginary-axis Hardy inner product `⟨W, V⟩_c` (`\eqref{eq:inner}`),
discrete-time Laguerre shift `T_d(z)`, `Z`-domain basis functions `L_j(z)` (`\eqref{eq:Laguerre}`),
and unit-circle Hardy inner product `⟨W, V⟩_d` (`\eqref{eq:inner_disc}`).

## Main declarations

* `Papers.«arxiv-2306.11805».contLaguerreShift`,
  `Papers.«arxiv-2306.11805».contLaguerreBasisLaplace`,
  `Papers.«arxiv-2306.11805».contLaguerreTime`,
  `Papers.«arxiv-2306.11805».contLaguerreInner`: continuous-time Laguerre shift, Laplace- and
  time-domain Laguerre functions, and imaginary-axis inner product.
* `Papers.«arxiv-2306.11805».contLaguerreShift_norm_imagAxis`: unimodularity `‖T_c(iω)‖ = 1` on
  the imaginary axis for `0 < p`.
* `Papers.«arxiv-2306.11805».contLaguerreTime_orthonormal`,
  `Papers.«arxiv-2306.11805».contLaguerre_energy_parseval`: `L²(0, ∞)` orthonormality and finite
  Parseval energy identity for continuous-time Laguerre functions.
* `Papers.«arxiv-2306.11805».discLaguerreShift`,
  `Papers.«arxiv-2306.11805».discLaguerreBasisZ`,
  `Papers.«arxiv-2306.11805».discLaguerreInner`: discrete-time Laguerre shift, `Z`-domain
  basis functions, and unit-circle inner product.
* `Papers.«arxiv-2306.11805».discLaguerreShift_norm_unitCircle`: unimodularity `‖T_d(e^{iθ})‖ = 1`
  on the unit circle for `0 < p < 1`.

## Source correspondence

* Section 2, Continuous time (`closed_delay.tex`, lines 127--142,
  Equation `\eqref{eq:inner}`): `contLaguerreShift`, `contLaguerreBasisLaplace`,
  `contLaguerreTime`, `contLaguerreInner`, `contLaguerreShift_norm_imagAxis`,
  `contLaguerreTime_orthonormal`.
* Section 2, Discrete time (`closed_delay.tex`, lines 144--162, Equations `\eqref{eq:Laguerre}`
  and `\eqref{eq:inner_disc}`): `discLaguerreShift`, `discLaguerreBasisZ`, `discLaguerreInner`,
  `discLaguerreShift_norm_unitCircle`.
* Section 5 (`closed_delay.tex`, lines 397, 433, 449--455): `contLaguerre_energy_parseval`.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Complex Finset MeasureTheory Polynomial Set
open scoped Nat Real

/-! ### 1. Continuous-Time Laguerre Shift, Basis, and Inner Product -/

/-- Continuous-time Laguerre shift operator `T_c(s) = (s - p) / (s + p)`
(`closed_delay.tex:129`). -/
noncomputable def contLaguerreShift (p : ℝ) (s : ℂ) : ℂ :=
  (s - (p : ℂ)) / (s + (p : ℂ))

/-- Definitional expansion of `contLaguerreShift`. -/
theorem contLaguerreShift_def (p : ℝ) (s : ℂ) :
    contLaguerreShift p s = (s - (p : ℂ)) / (s + (p : ℂ)) :=
  rfl

/-- Laplace transform `ℓ_k(s) = (√(2p) / (s + p)) * T_c(s)^k` of the `k`-th continuous Laguerre
function (`closed_delay.tex:129`). -/
noncomputable def contLaguerreBasisLaplace (p : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  ((Real.sqrt (2 * p) : ℝ) : ℂ) / (s + (p : ℂ)) * (contLaguerreShift p s) ^ k

/-- Definitional expansion of `contLaguerreBasisLaplace`. -/
theorem contLaguerreBasisLaplace_def (p : ℝ) (k : ℕ) (s : ℂ) :
    contLaguerreBasisLaplace p k s =
      ((Real.sqrt (2 * p) : ℝ) : ℂ) / (s + (p : ℂ)) * (contLaguerreShift p s) ^ k :=
  rfl

/-- Time-domain `k`-th continuous Laguerre function
`ℓ_k(t) = √(2p) e^{-pt} L_k^{(0)}(2pt)` (`closed_delay.tex:397, 449, 453`). -/
noncomputable def contLaguerreTime (p : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (2 * p) * Real.exp (-p * t) *
    (Polynomial.genLaguerre ℝ (0 : ℝ) k).eval (2 * p * t)

/-- Definitional expansion of `contLaguerreTime`. -/
theorem contLaguerreTime_def (p : ℝ) (k : ℕ) (t : ℝ) :
    contLaguerreTime p k t =
      Real.sqrt (2 * p) * Real.exp (-p * t) *
        (Polynomial.genLaguerre ℝ (0 : ℝ) k).eval (2 * p * t) :=
  rfl

/-- Imaginary-axis Hardy inner product `⟨W, V⟩_c = (1 / (2πi)) ∫_{-∞}^∞ W(iω) V(-iω) i dω`
(`\eqref{eq:inner}`). -/
noncomputable def contLaguerreInner (W V : ℂ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ ω : ℝ, W (Complex.I * (ω : ℂ)) * V (-Complex.I * (ω : ℂ)) * Complex.I

/-- Definitional expansion of `contLaguerreInner`. -/
theorem contLaguerreInner_def (W V : ℂ → ℂ) :
    contLaguerreInner W V =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ ω : ℝ, W (Complex.I * (ω : ℂ)) * V (-Complex.I * (ω : ℂ)) * Complex.I :=
  rfl

/-- Unimodularity `‖T_c(iω)‖ = 1` of the continuous Laguerre shift along the imaginary axis for
`0 < p`. -/
theorem contLaguerreShift_norm_imagAxis {p : ℝ} (hp : 0 < p) (ω : ℝ) :
    ‖contLaguerreShift p (Complex.I * (ω : ℂ))‖ = 1 := by
  rw [contLaguerreShift_def, norm_div]
  have hnum : Complex.normSq (Complex.I * (ω : ℂ) - (p : ℂ)) = p ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hden : Complex.normSq (Complex.I * (ω : ℂ) + (p : ℂ)) = p ^ 2 + ω ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hnorm_eq : ‖Complex.I * (ω : ℂ) - (p : ℂ)‖ = ‖Complex.I * (ω : ℂ) + (p : ℂ)‖ := by
    simp only [Complex.norm_def, hnum, hden]
  have hden_ne : ‖Complex.I * (ω : ℂ) + (p : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hzero
    have hre := congrArg Complex.re hzero
    simp at hre
    linarith
  rw [hnorm_eq, div_self hden_ne]

/-- **Time-domain `L²(0, ∞)` orthonormality** of the continuous Laguerre functions `ℓ_k(t)` for
`0 < p`: `∫_0^∞ ℓ_k(t) ℓ_n(t) dt = δ_{k,n}`. -/
theorem contLaguerreTime_orthonormal {p : ℝ} (hp : 0 < p) (k n : ℕ) :
    ∫ t in Ioi (0 : ℝ), contLaguerreTime p k t * contLaguerreTime p n t =
      if k = n then 1 else 0 := by
  have h2p : 0 < 2 * p := by linarith
  have hcongr :
      EqOn (fun t : ℝ ↦ contLaguerreTime p k t * contLaguerreTime p n t)
        (fun t : ℝ ↦
          (2 * p) * ((fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (0 : ℝ) k).eval x *
            (Polynomial.genLaguerre ℝ (0 : ℝ) n).eval x *
            (x ^ (0 : ℝ) * Real.exp (-x))) (2 * p * t)))
        (Ioi 0) := by
    intro t _
    simp only [contLaguerreTime_def, Real.rpow_zero, one_mul]
    have hsq : Real.sqrt (2 * p) * Real.sqrt (2 * p) = 2 * p := Real.mul_self_sqrt h2p.le
    have hexp : Real.exp (-p * t) * Real.exp (-p * t) = Real.exp (-(2 * p * t)) := by
      rw [← Real.exp_add]
      ring_nf
    calc
      Real.sqrt (2 * p) * Real.exp (-p * t) * (Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
          (Real.sqrt (2 * p) * Real.exp (-p * t) * (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t))
        = (Real.sqrt (2 * p) * Real.sqrt (2 * p)) *
            (Real.exp (-p * t) * Real.exp (-p * t)) *
            ((Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
              (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t)) := by ring
      _ = (2 * p) * ((Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
            (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t) * Real.exp (-(2 * p * t))) := by
          rw [hsq, hexp]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ (Polynomial.genLaguerre ℝ (0 : ℝ) k).eval x *
        (Polynomial.genLaguerre ℝ (0 : ℝ) n).eval x * (x ^ (0 : ℝ) * Real.exp (-x))) 0 h2p,
    mul_zero, Polynomial.integral_genLaguerre_mul (by norm_num : (-1 : ℝ) < 0) k n,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ h2p.ne', one_mul]
  by_cases hkn : k = n
  · subst hkn
    simp only [↓reduceIte, zero_add]
    have harg : ((k : ℕ) : ℝ) + 1 = ((k : ℕ) : ℝ) + 1 := rfl
    rw [harg, Real.Gamma_nat_eq_factorial]
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hkf]
  · simp [hkn]

/-- Integrability on `(0, ∞)` of the pairwise product `ℓ_k(t) ℓ_n(t)` for `0 < p`. -/
theorem integrableOn_contLaguerreTime_mul {p : ℝ} (hp : 0 < p) (k n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ contLaguerreTime p k t * contLaguerreTime p n t) (Ioi 0) := by
  have h2p : 0 < 2 * p := by linarith
  let g : ℝ → ℝ := fun x ↦ (Polynomial.genLaguerre ℝ (0 : ℝ) k).eval x *
    (Polynomial.genLaguerre ℝ (0 : ℝ) n).eval x * (x ^ (0 : ℝ) * Real.exp (-x))
  have hg : IntegrableOn g (Ioi 0) :=
    (Polynomial.integrableOn_poly_mul_laguerreWeight (by norm_num : (-1 : ℝ) < 0)
      (Polynomial.genLaguerre ℝ 0 k * Polynomial.genLaguerre ℝ 0 n)).congr_fun
      (fun x _ ↦ by simp [g]) measurableSet_Ioi
  have hcomp : IntegrableOn (fun t : ℝ ↦ (2 * p) * g (2 * p * t)) (Ioi 0) := by
    have hind : Integrable ((Ioi (0 : ℝ)).indicator g) :=
      (integrable_indicator_iff measurableSet_Ioi).mpr hg
    have hind_mul : Integrable (fun t : ℝ ↦ (Ioi (0 : ℝ)).indicator g (2 * p * t)) :=
      (MeasureTheory.integrable_comp_mul_left_iff ((Ioi (0 : ℝ)).indicator g) h2p.ne').mpr hind
    have h1 : IntegrableOn (fun t : ℝ ↦ g (2 * p * t)) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hind_mul.congr (Filter.Eventually.of_forall fun t ↦ ?_)
      by_cases ht : (0 : ℝ) < t
      · have h2pt : (0 : ℝ) < 2 * p * t := mul_pos h2p ht
        simp [ht, h2pt]
      · have h2pt : ¬ ((0 : ℝ) < 2 * p * t) := fun h ↦ ht (pos_of_mul_pos_right h h2p.le)
        simp [ht, h2pt]
    exact h1.const_mul (2 * p)
  refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  simp only [contLaguerreTime_def, g, Real.rpow_zero, one_mul]
  have hsq : Real.sqrt (2 * p) * Real.sqrt (2 * p) = 2 * p := Real.mul_self_sqrt h2p.le
  have hexp : Real.exp (-p * t) * Real.exp (-p * t) = Real.exp (-(2 * p * t)) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    (2 * p) * ((Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
        (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t) * Real.exp (-(2 * p * t)))
      = (Real.sqrt (2 * p) * Real.sqrt (2 * p)) *
          (Real.exp (-p * t) * Real.exp (-p * t)) *
          ((Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
            (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t)) := by
        rw [hsq, hexp]
        ring
    _ = Real.sqrt (2 * p) * Real.exp (-p * t) * (Polynomial.genLaguerre ℝ 0 k).eval (2 * p * t) *
          (Real.sqrt (2 * p) * Real.exp (-p * t) *
            (Polynomial.genLaguerre ℝ 0 n).eval (2 * p * t)) := by ring

private lemma setIntegral_finset_sum_Ioi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in Ioi (0 : ℝ), f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a s))
      (integrable_finsetSum _ fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

/-- **Finite Parseval `L²(0, ∞)` energy identity** for continuous Laguerre expansions
(`closed_delay.tex:433, 455`): `∫_0^∞ (∑_{k < N} c_k ℓ_k(t))^2 dt = ∑_{k < N} c_k^2`. -/
theorem contLaguerre_energy_parseval {p : ℝ} (hp : 0 < p) (N : ℕ) (c : ℕ → ℝ) :
    ∫ t in Ioi (0 : ℝ), (∑ k ∈ range N, c k * contLaguerreTime p k t) ^ 2 =
      ∑ k ∈ range N, (c k) ^ 2 := by
  have hexpand : ∀ t : ℝ, (∑ k ∈ range N, c k * contLaguerreTime p k t) ^ 2 =
      ∑ k ∈ range N, ∑ n ∈ range N,
        (c k * c n) * (contLaguerreTime p k t * contLaguerreTime p n t) := by
    intro t
    rw [sq, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ ↦ by ring
  simp_rw [hexpand]
  rw [setIntegral_finset_sum_Ioi _ _ fun k _ ↦
      integrable_finsetSum _ fun n _ ↦ (integrableOn_contLaguerreTime_mul hp k n).const_mul _]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [setIntegral_finset_sum_Ioi _ _ fun n _ ↦
      (integrableOn_contLaguerreTime_mul hp k n).const_mul _]
  simp_rw [integral_const_mul, contLaguerreTime_orthonormal hp]
  rw [sum_eq_single k]
  · simp [sq]
  · intro n _ hnk
    simp [hnk.symm]
  · intro hnot
    exact absurd hk hnot

/-! ### 2. Discrete-Time Laguerre Shift, Basis, and Inner Product -/

/-- Discrete-time Laguerre shift operator `T_d(z) = (1 - √p z) / (z - √p)`
(`\eqref{eq:Laguerre}`, `closed_delay.tex:147`). -/
noncomputable def discLaguerreShift (p : ℝ) (z : ℂ) : ℂ :=
  (1 - ((Real.sqrt p : ℝ) : ℂ) * z) / (z - ((Real.sqrt p : ℝ) : ℂ))

/-- Definitional expansion of `discLaguerreShift`. -/
theorem discLaguerreShift_def (p : ℝ) (z : ℂ) :
    discLaguerreShift p z = (1 - ((Real.sqrt p : ℝ) : ℂ) * z) / (z - ((Real.sqrt p : ℝ) : ℂ)) :=
  rfl

/-- Discrete Laguerre function in `Z`-domain `L_j(z) = (√(1 - p) / (z - √p)) * T_d(z)^j`
(`\eqref{eq:Laguerre}`, `closed_delay.tex:147`). -/
noncomputable def discLaguerreBasisZ (p : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (1 - p) : ℝ) : ℂ) / (z - ((Real.sqrt p : ℝ) : ℂ)) * (discLaguerreShift p z) ^ j

/-- Definitional expansion of `discLaguerreBasisZ`. -/
theorem discLaguerreBasisZ_def (p : ℝ) (j : ℕ) (z : ℂ) :
    discLaguerreBasisZ p j z =
      ((Real.sqrt (1 - p) : ℝ) : ℂ) / (z - ((Real.sqrt p : ℝ) : ℂ)) * (discLaguerreShift p z) ^ j :=
  rfl

/-- Unit-circle Hardy inner product `⟨W, V⟩_d = (1 / (2π)) ∫_0^{2π} W(e^{iθ}) V(e^{-iθ}) dθ`
(`\eqref{eq:inner_disc}`, `closed_delay.tex:154`). -/
noncomputable def discLaguerreInner (W V : ℂ → ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      W (Complex.exp (Complex.I * (θ : ℂ))) * V (Complex.exp (-Complex.I * (θ : ℂ)))

/-- Definitional expansion of `discLaguerreInner`. -/
theorem discLaguerreInner_def (W V : ℂ → ℂ) :
    discLaguerreInner W V =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          W (Complex.exp (Complex.I * (θ : ℂ))) * V (Complex.exp (-Complex.I * (θ : ℂ))) :=
  rfl

/-- Unimodularity `‖T_d(e^{iθ})‖ = 1` of the discrete Laguerre shift on the unit circle for
`0 ≤ p < 1`. -/
theorem discLaguerreShift_norm_unitCircle {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (θ : ℝ) :
    ‖discLaguerreShift p (Complex.exp (Complex.I * (θ : ℂ)))‖ = 1 := by
  rw [discLaguerreShift_def, norm_div]
  set r : ℝ := Real.sqrt p
  have hr_sq : r ^ 2 = p := Real.sq_sqrt hp0
  have hexpI : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    norm_cast
  have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnum : Complex.normSq (1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [hexpI]
    simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    linear_combination r ^ 2 * hcos_sin
  have hden : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ)) - (r : ℂ)) =
      1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [hexpI]
    simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    linear_combination hcos_sin
  have hnorm_eq :
      ‖1 - (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ =
        ‖Complex.exp (Complex.I * (θ : ℂ)) - (r : ℂ)‖ := by
    simp only [Complex.norm_def, hnum, hden]
  have hden_ne : ‖Complex.exp (Complex.I * (θ : ℂ)) - (r : ℂ)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hzero
    have heq : Complex.exp (Complex.I * (θ : ℂ)) = (r : ℂ) := sub_eq_zero.mp hzero
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg p)]
      at hnorm
    have hnorm' : (1 : ℝ) = r := hnorm
    have hp_eq : p = 1 := by
      calc
        p = r ^ 2 := hr_sq.symm
        _ = 1 ^ 2 := by rw [← hnorm']
        _ = 1 := one_pow 2
    linarith
  rw [hnorm_eq, div_self hden_ne]

end Papers.arxiv_2306_11805
