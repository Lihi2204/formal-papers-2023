module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. N. Koutsokostas, S. Sypsas, O. Evnin, T.
   P. Horikis, D. J. Frantzeskakis, "Nonlinear instability and solitons in a self-gravitating
   fluid", arXiv:2312.16577 (v1), https://arxiv.org/abs/2312.16577v1, DOI:
   https://doi.org/10.1002/mma.9912. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2312_16577.FirstOrderWaves

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-Order Harmonic Fields and Third-Order Multiscale Forcing

Formalization of Section 3.4b and the third-order forcing expressions in Section 3.5 of G. N.
Koutsokostas, S. Sypsas, O. Evnin, T. P. Horikis, and D. J. Frantzeskakis, *Nonlinear instability
and solitons in a self-gravitating fluid*, `arXiv:2312.16577v1` (compiled source `fluid14.tex`,
Section 3, lines 717–759), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16577.secondOrderRho`, `Papers.arxiv_2312_16577.secondOrderU`,
  `Papers.arxiv_2312_16577.secondOrderPhi`,
  `Papers.arxiv_2312_16577.secondOrder_solves_hierarchy`,
  `Papers.arxiv_2312_16577.paperSecondOrderPhi`,
  `Papers.arxiv_2312_16577.erratum_eq_10c_poisson_residual`: second-order harmonic fields
  (`10a`–`10c`) solving the $j = 2$ hierarchy and a counterexample to the printed $k^4$ factor in
  `10c`.
- `Papers.arxiv_2312_16577.rho22Coeff`, `Papers.arxiv_2312_16577.u22Coeff`,
  `Papers.arxiv_2312_16577.phi22Coeff`: second-harmonic amplitude coefficients.
- `Papers.arxiv_2312_16577.thirdOrderForcingF`,
  `Papers.arxiv_2312_16577.thirdOrderForcingG`,
  `Papers.arxiv_2312_16577.thirdOrderForcingH`,
  `Papers.arxiv_2312_16577.paperThirdOrderForcingG`,
  `Papers.arxiv_2312_16577.thirdOrder_forcing_matches_multiscale`,
  `Papers.arxiv_2312_16577.paperThirdOrder_forcing_matches_paper`: third-order forcing (`f_3`,
  `g_3`, `h_3`, lines 738–759) directly verified from the multiscale expansions.

## Source correspondence

Formalizes `fluid14.tex` (Section 3, lines 717–759): equations
`\label{10a}`–`\label{10c}` and third-order forcing terms $f_3$, $g_3$, $h_3$ (lines 738–759).

## Formalization Notes

1. **Equation `10c` (line 728)**: The printed second-harmonic coefficient of $\Phi_2$ is
   $\frac{1}{6} k^4 (2k^2 - 3)$, which violates Poisson's equation (`7c`) with nonzero residual
   `erratum_eq_10c_poisson_residual`; the unique consistent coefficient is
   $\frac{1}{6} k^2 (2k^2 - 3)$.
2. **Third-order forcing $g_3$ (line 754)**: Expanding $-\rho \partial_t u$ at $O(\epsilon^3)$
   produces $-\rho_2 \partial_t u_1$ alongside $-\rho_1 \partial_{T_1} u_1 - \rho_1 \partial_t u_2$;
   `paperThirdOrderForcingG` records the printed formula without $-\rho_2 \partial_t u_1$ and
   `thirdOrderForcingG` includes it.
-/

public section

namespace Papers.arxiv_2312_16577

/-! ### Section 3.4b: Second-order fields (`10a`–`10c`) -/

/-- Second-order density perturbation
$\rho_2 = -\frac{2}{3} k^4 (2k^2 - 3) A^2 e^{2i\theta} + \mathrm{c.c.}$ (`10a`, line 721). -/
@[expose]
noncomputable def secondOrderRho (A : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
    Complex.exp (2 * Complex.I * carrierPhase k ω r t))

theorem secondOrderRho_def :
    secondOrderRho = fun (A : ℂ) (k ω r t : ℝ) ↦ reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 *
      (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := rfl

theorem secondOrderRho_apply (A : ℂ) (k ω r t : ℝ) :
    secondOrderRho A k ω r t = reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 *
      (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := rfl

/-- Second-order velocity perturbation
$u_2 = -\frac{k^3(4k^4 - 7k^2 + 3)}{3\omega} A^2 e^{2i\theta} +
\frac{i}{\omega} A_R e^{i\theta} + \mathrm{c.c.}$ (`10b`, line 724). -/
@[expose]
noncomputable def secondOrderU (A A_R : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) *
    A ^ 2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
    reHarmonic ((Complex.I / (ω : ℂ)) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem secondOrderU_def :
    secondOrderU = fun (A A_R : ℂ) (k ω r t : ℝ) ↦
      reHarmonic (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) *
        A ^ 2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

theorem secondOrderU_apply (A A_R : ℂ) (k ω r t : ℝ) :
    secondOrderU A A_R k ω r t =
      reHarmonic (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) *
        A ^ 2 * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) :=
  rfl

/-- Second-order gravitational potential perturbation
$\Phi_2 = \frac{1}{6} k^2 (2k^2 - 3) A^2 e^{2i\theta} +
\frac{2i}{k} A_R e^{i\theta} + \mathrm{c.c.}$ (`10c`, line 728, with the Poisson-consistent
$k^2$ factor). -/
@[expose]
noncomputable def secondOrderPhi (A A_R : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
    Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
    reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem secondOrderPhi_def :
    secondOrderPhi = fun (A A_R : ℂ) (k ω r t : ℝ) ↦
      reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := rfl

theorem secondOrderPhi_apply (A A_R : ℂ) (k ω r t : ℝ) :
    secondOrderPhi A A_R k ω r t =
      reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := rfl

private lemma differentiableAt_reHarmonic_mode_r (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    DifferentiableAt ℝ
      (fun r' : ℝ ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r' t))) r := by
  have hre : (fun r' : ℝ ↦ reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r' t))) = fun r' : ℝ ↦ 2 * (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r' t)).re := funext fun _ ↦ reHarmonic_eq_two_mul_re _
  rw [hre]
  exact ((Complex.reCLM.differentiableAt.comp _ (DifferentiableAt.const_mul
    (Complex.differentiable_exp.differentiableAt.comp _ (DifferentiableAt.const_mul
      (Complex.ofRealCLM.differentiableAt.comp _
        ((differentiableAt_id.const_mul k).sub_const (ω * t))) _)) _)).const_mul 2)

private lemma differentiableAt_reHarmonic_mode_t (m : ℕ) (Z : ℂ) (k ω r t : ℝ) :
    DifferentiableAt ℝ
      (fun t' : ℝ ↦
        reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I * carrierPhase k ω r t'))) t := by
  have hre : (fun t' : ℝ ↦ reHarmonic (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r t'))) = fun t' : ℝ ↦ 2 * (Z * Complex.exp ((m : ℂ) * Complex.I *
      carrierPhase k ω r t')).re := funext fun _ ↦ reHarmonic_eq_two_mul_re _
  rw [hre]
  exact ((Complex.reCLM.differentiableAt.comp _ (DifferentiableAt.const_mul
    (Complex.differentiable_exp.differentiableAt.comp _ (DifferentiableAt.const_mul
      (Complex.ofRealCLM.differentiableAt.comp _
        ((differentiableAt_const (k * r)).sub (differentiableAt_id.const_mul ω))) _))
    _)).const_mul 2)

private lemma partialR_twoMode (Z2 Z1 : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦ reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (2 * Complex.I * (k : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * Z1 * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  rw [partialR_apply, deriv_fun_add
    (by simpa using differentiableAt_reHarmonic_mode_r 2 Z2 k ω r t)
    (by simpa using differentiableAt_reHarmonic_mode_r 1 Z1 k ω r t)]
  have h2 := partialR_reHarmonic_mode2 Z2 k ω r t
  have h1 := partialR_reHarmonic_mode1 Z1 k ω r t
  simp only [partialR_apply] at h2 h1
  rw [h2, h1]

private lemma partialT_twoMode (Z2 Z1 : ℂ) (k ω r t : ℝ) :
    partialT (fun r' t' ↦ reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t'))) r t =
      reHarmonic (-2 * Complex.I * (ω : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-Complex.I * (ω : ℂ) * Z1 * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  rw [partialT_apply, deriv_fun_add
    (by simpa using differentiableAt_reHarmonic_mode_t 2 Z2 k ω r t)
    (by simpa using differentiableAt_reHarmonic_mode_t 1 Z1 k ω r t)]
  have h2 := partialT_reHarmonic_mode2 Z2 k ω r t
  have h1 := partialT_reHarmonic_mode1 Z1 k ω r t
  simp only [partialT_apply] at h2 h1
  rw [h2, h1]

private lemma partialR_partialR_twoMode (Z2 Z1 : ℂ) (k ω r t : ℝ) :
    partialR (partialR (fun r' t' ↦
        reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t')))) r t =
      reHarmonic (2 * Complex.I * (k : ℂ) * (2 * Complex.I * (k : ℂ) * Z2) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * Z1) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  have hr1 : partialR (fun r' t' ↦
        reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t'))) =
      fun r' t' ↦ reHarmonic (2 * Complex.I * (k : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Complex.I * (k : ℂ) * Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t')) :=
    funext fun r' ↦ funext fun t' ↦ partialR_twoMode Z2 Z1 k ω r' t'
  rw [hr1]
  exact partialR_twoMode (2 * Complex.I * (k : ℂ) * Z2) (Complex.I * (k : ℂ) * Z1) k ω r t

private lemma jeansFreq_complex_props {k : ℝ} (hk : 1 < k) :
    (jeansFreq k : ℂ) ^ 2 = (k : ℂ) ^ 2 - 1 ∧ (jeansFreq k : ℂ) ≠ 0 ∧ (k : ℂ) ≠ 0 := by
  have hωpos : 0 < jeansFreq k := jeansFreq_pos hk
  have hdisp : jeansFreq k ^ 2 = k ^ 2 - 1 :=
    jeansFreq_sq (by rw [abs_of_pos (by linarith)]; exact hk.le)
  exact ⟨by exact_mod_cast hdisp, Complex.ofReal_ne_zero.mpr hωpos.ne',
    Complex.ofReal_ne_zero.mpr (by linarith)⟩

/-- For $k > 1$, $\omega = \sqrt{k^2 - 1}$, and $V = k/\omega$, $(\rho_2, u_2, \Phi_2)$ solves the
second-order perturbation hierarchy (`7a`–`7c` at $j = 2$). -/
theorem secondOrder_solves_hierarchy {k : ℝ} (hk : 1 < k) (A A_R : ℂ) :
    let ω := jeansFreq k
    let V := groupVelocity k
    PerturbationOrderEqs (secondOrderForcingF A A_R k ω V)
      (secondOrderForcingG A A_R k ω V) (secondOrderForcingH A_R k ω)
      (secondOrderRho A k ω) (secondOrderU A A_R k ω) (secondOrderPhi A A_R k ω) := by
  dsimp only
  set ω := jeansFreq k with hω_def
  obtain ⟨hdispC, hωC, hkC⟩ := jeansFreq_complex_props hk
  rw [← hω_def] at hdispC hωC
  refine ⟨?_, ?_, ?_⟩
  · intro r t
    have hru2 : partialR (secondOrderU A A_R k ω) r t = _ :=
      partialR_twoMode (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) *
        A ^ 2) ((Complex.I / (ω : ℂ)) * A_R) k ω r t
    rw [secondOrderRho_def, partialT_reHarmonic_mode2, hru2, secondOrderForcingF_apply]
    have h1 : reHarmonic (Complex.I * (k : ℂ) * ((Complex.I / (ω : ℂ)) * A_R) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) =
        reHarmonic (-((k : ℂ) ^ 2 * (groupVelocity k : ℂ) - (k : ℂ) * (ω : ℂ)) * A_R *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      congr 2; simp only [groupVelocity_apply, ← hω_def]; push_cast
      field_simp [hωC, hkC]; rw [Complex.I_sq]; linear_combination -A_R * hdispC
    have h2 : reHarmonic (-2 * Complex.I * (ω : ℂ) * (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 *
          (2 * (k : ℂ) ^ 2 - 3) * A ^ 2) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic (2 * Complex.I * (k : ℂ) * (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 -
          7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) * A ^ 2) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
        reHarmonic (-2 * Complex.I * (k : ℂ) ^ 4 * (ω : ℂ) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
      rw [← reHarmonic_add, ← add_mul]; congr 2; field_simp [hωC]
      linear_combination (4 * (k : ℂ) ^ 2 - 3) * A ^ 2 * hdispC
    linarith
  · intro r t
    have htu2 : partialT (secondOrderU A A_R k ω) r t = _ :=
      partialT_twoMode (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) *
        A ^ 2) ((Complex.I / (ω : ℂ)) * A_R) k ω r t
    have hrΦ2 : partialR (secondOrderPhi A A_R k ω) r t = _ :=
      partialR_twoMode ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2)
        ((2 * Complex.I / (k : ℂ)) * A_R) k ω r t
    rw [htu2, secondOrderRho_def, partialR_reHarmonic_mode2, hrΦ2, secondOrderForcingG_apply]
    have h1 : reHarmonic (-Complex.I * (ω : ℂ) * ((Complex.I / (ω : ℂ)) * A_R) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (Complex.I * (k : ℂ) * ((2 * Complex.I / (k : ℂ)) * A_R) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) =
        reHarmonic ((-((k : ℂ) * (ω : ℂ) * (groupVelocity k : ℂ)) + (k : ℂ) ^ 2 - 1) * A_R *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      rw [← reHarmonic_add, ← add_mul]; congr 2; simp only [groupVelocity_apply, ← hω_def]
      push_cast; field_simp [hωC, hkC]; rw [Complex.I_sq]; ring
    have h2 : reHarmonic (-2 * Complex.I * (ω : ℂ) * (-((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 -
          7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) * A ^ 2) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic (2 * Complex.I * (k : ℂ) * (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 *
          (2 * (k : ℂ) ^ 2 - 3) * A ^ 2) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic (2 * Complex.I * (k : ℂ) * ((1 / 6 : ℂ) * (k : ℂ) ^ 2 *
          (2 * (k : ℂ) ^ 2 - 3) * A ^ 2) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
        reHarmonic (Complex.I * (k : ℂ) ^ 3 * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
      rw [← reHarmonic_add, ← reHarmonic_add, ← add_mul, ← add_mul]; congr 2; field_simp [hωC]
      ring
    linarith
  · intro r t
    rw [secondOrderPhi_def, partialR_partialR_twoMode, secondOrderRho_apply,
      secondOrderForcingH_apply]
    have hquad : reHarmonic (2 * Complex.I * (k : ℂ) * (2 * Complex.I * (k : ℂ) *
          ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2)) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) = 0 := by
      rw [← reHarmonic_sub, ← sub_mul]
      have hc : 2 * Complex.I * (k : ℂ) * (2 * Complex.I * (k : ℂ) *
          ((1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2)) -
          -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 = 0 := by
        calc _ = (2 / 3 : ℂ) * (Complex.I * Complex.I + 1) * (k : ℂ) ^ 4 *
                (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 := by ring
          _ = 0 := by rw [Complex.I_mul_I]; ring
      rw [hc, zero_mul, reHarmonic_eq_two_mul_re]; simp
    have hlin : reHarmonic (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) *
          ((2 * Complex.I / (k : ℂ)) * A_R)) * Complex.exp (Complex.I * carrierPhase k ω r t)) =
        reHarmonic (-2 * Complex.I * (k : ℂ) * A_R *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      congr 2; field_simp [hkC]; rw [Complex.I_sq]; ring
    linarith

/-- Printed expression for $\Phi_2$ in Eq. (`10c`) (line 728), containing the typographical $k^4$
factor in the second harmonic. -/
@[expose]
noncomputable def paperSecondOrderPhi (A A_R : ℂ) (k ω r t : ℝ) : ℝ :=
  reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
    Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
    reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R * Complex.exp (Complex.I * carrierPhase k ω r t))

theorem paperSecondOrderPhi_def :
    paperSecondOrderPhi = fun (A A_R : ℂ) (k ω r t : ℝ) ↦
      reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := rfl

theorem paperSecondOrderPhi_apply (A A_R : ℂ) (k ω r t : ℝ) :
    paperSecondOrderPhi A A_R k ω r t =
      reHarmonic ((1 / 6 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_R *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := rfl

/-- Erratum counterexample for Eq. (`10c`) (line 728): with the printed coefficient
$\frac{1}{6} k^4 (2k^2 - 3)$, the second-order Poisson equation $\partial_r^2 \Phi_2 - \rho_2 - h_2$
has a nonzero second-harmonic residual
$-\frac{2}{3} k^4 (k^2 - 1)(2k^2 - 3) A^2 e^{2i\theta} + \mathrm{c.c.}$ whenever $k > 1$,
$2k^2 \ne 3$, and $A \ne 0$. -/
theorem erratum_eq_10c_poisson_residual {k : ℝ} (hk : 1 < k) (hk3 : 2 * k ^ 2 ≠ 3)
    {A : ℂ} (hA : A ≠ 0) (A_R : ℂ) :
    let ω := jeansFreq k
    (∀ r t,
      partialR (partialR (paperSecondOrderPhi A A_R k ω)) r t -
          secondOrderRho A k ω r t - secondOrderForcingH A_R k ω r t =
        reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 * ((k : ℂ) ^ 2 - 1) *
          (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t))) ∧
      -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * ((k : ℂ) ^ 2 - 1) * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 ≠ 0 ∧
      ∃ r t,
        partialR (partialR (paperSecondOrderPhi A A_R k ω)) r t -
          secondOrderRho A k ω r t - secondOrderForcingH A_R k ω r t ≠ 0 := by
  dsimp only
  obtain ⟨_, _, hkC⟩ := jeansFreq_complex_props hk
  set ω := jeansFreq k
  have hres : ∀ r t,
      partialR (partialR (paperSecondOrderPhi A A_R k ω)) r t -
          secondOrderRho A k ω r t - secondOrderForcingH A_R k ω r t =
        reHarmonic (-(2 / 3 : ℂ) * (k : ℂ) ^ 4 * ((k : ℂ) ^ 2 - 1) *
          (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    intro r t
    rw [paperSecondOrderPhi_def, partialR_partialR_twoMode, secondOrderRho_apply,
      secondOrderForcingH_apply]
    have hlin : reHarmonic (Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) *
          ((2 * Complex.I / (k : ℂ)) * A_R)) * Complex.exp (Complex.I * carrierPhase k ω r t)) =
        reHarmonic (-2 * Complex.I * (k : ℂ) * A_R *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      congr 2; field_simp [hkC]; rw [Complex.I_sq]; ring
    have hcancel : ∀ x y z : ℝ, x + y - z - y = x - z := fun _ _ _ ↦ by ring
    rw [hlin, hcancel, ← reHarmonic_sub, ← sub_mul]
    congr 2
    calc _ = (2 / 3 : ℂ) * ((Complex.I * Complex.I) * (k : ℂ) ^ 2 + 1) * (k : ℂ) ^ 4 *
            (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hk2 : (k : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast show k ^ 2 - 1 ≠ 0 by nlinarith
  have hk3C : 2 * (k : ℂ) ^ 2 - 3 ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hk3
  have hZ : -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * ((k : ℂ) ^ 2 - 1) *
      (2 * (k : ℂ) ^ 2 - 3) * A ^ 2 ≠ 0 := by
    simp [hkC, hk2, hk3C, hA]
  refine ⟨hres, hZ, ?_⟩
  set Z := -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * ((k : ℂ) ^ 2 - 1) * (2 * (k : ℂ) ^ 2 - 3) * A ^ 2
  by_contra hnone
  push Not at hnone
  have h0 := hnone 0 0
  have hpi := hnone (Real.pi / (4 * k)) 0
  rw [hres] at h0 hpi
  have hphase0 : carrierPhase k ω 0 0 = 0 := by simp [carrierPhase_apply]
  have hk_ne : k ≠ 0 := by linarith
  have hphase1 : 2 * Complex.I * (carrierPhase k ω (Real.pi / (4 * k)) 0 : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [carrierPhase_apply]
    simp only [mul_zero, sub_zero]
    rw [show 2 * Complex.I * ((k * (Real.pi / (4 * k)) : ℝ) : ℂ) =
      (((2 * (k * (Real.pi / (4 * k))) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    have hmul' : 2 * (k * (Real.pi / (4 * k))) = Real.pi / 2 := by
      field_simp [hk_ne]; ring
    rw [hmul']
  rw [hphase0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    reHarmonic_eq_two_mul_re] at h0
  rw [show 2 * Complex.I * carrierPhase k ω (Real.pi / (4 * k)) 0 =
    2 * Complex.I * (carrierPhase k ω (Real.pi / (4 * k)) 0 : ℂ) from rfl,
    hphase1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hpi
  simp only [Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add,
    reHarmonic_eq_two_mul_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero] at hpi
  have hre : Z.re = 0 := by linarith
  have him : Z.im = 0 := by linarith
  exact hZ (Complex.ext hre him)

/-! ### Second-harmonic coefficients and third-order multiscale forcing -/

/-- Second-harmonic amplitude coefficient of $\rho_2$ (`10a`). -/
@[expose]
noncomputable def rho22Coeff (k : ℝ) : ℂ :=
  -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3)

theorem rho22Coeff_def :
    rho22Coeff = fun (k : ℝ) ↦ -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) := rfl

theorem rho22Coeff_apply (k : ℝ) :
    rho22Coeff k = -(2 / 3 : ℂ) * (k : ℂ) ^ 4 * (2 * (k : ℂ) ^ 2 - 3) := rfl

/-- Second-harmonic amplitude coefficient of $u_2$ (`10b`). -/
@[expose]
noncomputable def u22Coeff (k ω : ℝ) : ℂ :=
  -((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ)))

theorem u22Coeff_def : u22Coeff = fun (k ω : ℝ) ↦
    -((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) := rfl

theorem u22Coeff_apply (k ω : ℝ) : u22Coeff k ω =
    -((k : ℂ) ^ 3 * (4 * (k : ℂ) ^ 4 - 7 * (k : ℂ) ^ 2 + 3) / (3 * (ω : ℂ))) := rfl

/-- Second-harmonic amplitude coefficient of $\Phi_2$ (`10c`). -/
@[expose]
noncomputable def phi22Coeff (k : ℝ) : ℂ :=
  (1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3)

theorem phi22Coeff_def :
    phi22Coeff = fun (k : ℝ) ↦ (1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) := rfl

theorem phi22Coeff_apply (k : ℝ) :
    phi22Coeff k = (1 / 6 : ℂ) * (k : ℂ) ^ 2 * (2 * (k : ℂ) ^ 2 - 3) := rfl

/-- Third-order continuity forcing $f_3$ (line 738). -/
@[expose]
noncomputable def thirdOrderForcingF (k ω V T2 : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) : ℝ :=
  reHarmonic (((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
      (Complex.I / (ω : ℂ)) * A_RR +
      Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
    Complex.exp (Complex.I * carrierPhase k ω r t)) +
  reHarmonic (-2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) +
  reHarmonic ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
      2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R) *
    Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
  reHarmonic (3 * Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω + (ω : ℂ) * rho22Coeff k) *
    A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t))

theorem thirdOrderForcingF_def :
    thirdOrderForcingF = fun (k ω V T2 : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) ↦
      reHarmonic (((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
          (Complex.I / (ω : ℂ)) * A_RR + Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
          (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) +
      reHarmonic ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
          2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (3 * Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
        (ω : ℂ) * rho22Coeff k) * A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

theorem thirdOrderForcingF_apply (k ω V T2 : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    thirdOrderForcingF k ω V T2 A A_R A_RR A_T2 r t =
      reHarmonic (((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
          (Complex.I / (ω : ℂ)) * A_RR + Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
          (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) +
      reHarmonic ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω -
          2 * (k : ℂ) ^ 3 * (ω : ℂ) - 2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (3 * Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
        (ω : ℂ) * rho22Coeff k) * A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

/-- Third-order momentum forcing $g_3$ (line 746, including the $-\rho_2 \partial_t u_1$ term
from expanding $-\rho \partial_t u$ at $O(\epsilon^3)$). -/
@[expose]
noncomputable def thirdOrderForcingG (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) : ℝ :=
  reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
      Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) *
        rho22Coeff k + (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
  reHarmonic ((k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) * (k : ℂ) - (ω : ℂ)) * (A * star A_R)) +
  reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
      (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2) *
      (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
  reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
    2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
    ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3 *
    Complex.exp (3 * Complex.I * carrierPhase k ω r t))

theorem thirdOrderForcingG_def :
    thirdOrderForcingG = fun (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) ↦
      reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 +
          Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
          Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) *
            rho22Coeff k + (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
            ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) * (k : ℂ) - (ω : ℂ)) * (A * star A_R)) +
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
          (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2) *
          (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
        2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
        ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

theorem thirdOrderForcingG_apply (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    thirdOrderForcingG k ω V A A_R A_RR A_T2 r t =
      reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 +
          Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) * A_RR +
          Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + ((ω : ℂ) ^ 2 + 1) *
            rho22Coeff k + (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
            ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) * (k : ℂ) - (ω : ℂ)) * (A * star A_R)) +
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
          (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2) *
          (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
        2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
        ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

/-- Third-order Poisson forcing
$h_3 = -\frac{2}{V T_2} \partial_r \Phi_1 - \partial_{R_1}^2 \Phi_1 -
2 \partial_r \partial_{R_1} \Phi_2$ (line 757). -/
@[expose]
noncomputable def thirdOrderForcingH (k ω V T2 : ℝ) (A A_R A_RR : ℂ) (r t : ℝ) : ℝ :=
  reHarmonic (((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) *
      Complex.exp (Complex.I * carrierPhase k ω r t)) +
    reHarmonic (-8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R) *
      Complex.exp (2 * Complex.I * carrierPhase k ω r t))

theorem thirdOrderForcingH_def :
    thirdOrderForcingH = fun (k ω V T2 : ℝ) (A A_R A_RR : ℂ) (r t : ℝ) ↦
      reHarmonic (((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := rfl

theorem thirdOrderForcingH_apply (k ω V T2 : ℝ) (A A_R A_RR : ℂ) (r t : ℝ) :
    thirdOrderForcingH k ω V T2 A A_R A_RR r t =
      reHarmonic (((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := rfl

/-- Printed third-order forcing $g_3$ in line 754, omitting $-\rho_2 \partial_t u_1$. -/
@[expose]
noncomputable def paperThirdOrderForcingG (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) : ℝ :=
  thirdOrderForcingG k ω V A A_R A_RR A_T2 r t -
    reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
      Complex.exp (Complex.I * carrierPhase k ω r t)) -
    reHarmonic (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * A ^ 3 *
      Complex.exp (3 * Complex.I * carrierPhase k ω r t))

theorem paperThirdOrderForcingG_def :
    paperThirdOrderForcingG = fun (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) ↦
      thirdOrderForcingG k ω V A A_R A_RR A_T2 r t -
        reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) *
          A * Complex.exp (Complex.I * carrierPhase k ω r t)) -
        reHarmonic (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

theorem paperThirdOrderForcingG_apply (k ω V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    paperThirdOrderForcingG k ω V A A_R A_RR A_T2 r t =
      thirdOrderForcingG k ω V A A_R A_RR A_T2 r t -
        reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) *
          A * Complex.exp (Complex.I * carrierPhase k ω r t)) -
        reHarmonic (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := rfl

private lemma star_rho22Coeff (k : ℝ) : star (rho22Coeff k) = rho22Coeff k := by
  simp [rho22Coeff_apply, Complex.conj_ofReal]

private lemma star_u22Coeff (k ω : ℝ) : star (u22Coeff k ω) = u22Coeff k ω := by
  simp [u22Coeff_apply, Complex.conj_ofReal]

private lemma star_phi22Coeff (k : ℝ) : star (phi22Coeff k) = phi22Coeff k := by
  simp [phi22Coeff_apply, Complex.conj_ofReal]

private lemma star_mul_self_normSq (A : ℂ) : star A * A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma reHarmonic_mode2_mul_mode1 (X Y : ℂ) (θ : ℝ) :
    reHarmonic (X * Complex.exp (2 * Complex.I * (θ : ℂ))) *
        reHarmonic (Y * Complex.exp (Complex.I * (θ : ℂ))) =
      reHarmonic (X * Y * Complex.exp (3 * Complex.I * (θ : ℂ))) +
        reHarmonic (X * star Y * Complex.exp (Complex.I * (θ : ℂ))) := by
  have h := reHarmonic_mul_reHarmonic_int 2 1 X Y θ
  simpa [show ((2 : ℤ) + 1 : ℤ) = 3 by decide, show ((2 : ℤ) - 1 : ℤ) = 1 by decide] using h

private lemma reHarmonic_mode1_mul_mode2 (X Y : ℂ) (θ : ℝ) :
    reHarmonic (X * Complex.exp (Complex.I * (θ : ℂ))) *
        reHarmonic (Y * Complex.exp (2 * Complex.I * (θ : ℂ))) =
      reHarmonic (X * Y * Complex.exp (3 * Complex.I * (θ : ℂ))) +
        reHarmonic (star X * Y * Complex.exp (Complex.I * (θ : ℂ))) := by
  have h := reHarmonic_mul_reHarmonic_int 1 2 X Y θ
  have he3 : (((1 : ℤ) + 2 : ℤ) : ℂ) * Complex.I * (θ : ℂ) = 3 * Complex.I * (θ : ℂ) := by
    push_cast; ring
  have he1 : (((1 : ℤ) - 2 : ℤ) : ℂ) * Complex.I * (θ : ℂ) =
      -(1 : ℂ) * Complex.I * (θ : ℂ) := by
    push_cast; ring
  have hneg := reHarmonic_mode_neg 1 (X * star Y) θ
  simp only [Int.cast_one] at hneg
  rw [he3, he1, hneg] at h
  simpa [star_mul', star_star, mul_comm (star Y) X] using h

private lemma reHarmonic_conj_symm_mul (c : ℝ) (A A_R : ℂ) :
    reHarmonic ((c : ℂ) * (A_R * star A)) + reHarmonic ((c : ℂ) * (A * star A_R)) =
      reHarmonic (2 * (c : ℂ) * (A * star A_R)) := by
  have h1 : reHarmonic ((c : ℂ) * (A_R * star A)) = reHarmonic ((c : ℂ) * (A * star A_R)) := by
    rw [← reHarmonic_conj ((c : ℂ) * (A_R * star A))]
    congr 1; simp [Complex.conj_ofReal, mul_comm]
  rw [h1, ← reHarmonic_add]; congr 1; ring

private lemma reHarmonic_mode1_mul_symm (a b : ℝ) (A A_R : ℂ) (θ : ℝ) :
    reHarmonic ((a : ℂ) * A_R * Complex.exp (Complex.I * (θ : ℂ))) *
        reHarmonic ((b : ℂ) * A * Complex.exp (Complex.I * (θ : ℂ))) +
      reHarmonic ((a : ℂ) * A * Complex.exp (Complex.I * (θ : ℂ))) *
        reHarmonic ((b : ℂ) * A_R * Complex.exp (Complex.I * (θ : ℂ))) =
      reHarmonic (2 * (a : ℂ) * (b : ℂ) * (A * A_R) *
          Complex.exp (2 * Complex.I * (θ : ℂ))) +
        reHarmonic (2 * (a : ℂ) * (b : ℂ) * (A * star A_R)) := by
  simp only [reHarmonic_mul_reHarmonic, Complex.star_def, map_mul, Complex.conj_ofReal]
  have hm2 : reHarmonic ((a : ℂ) * A_R * ((b : ℂ) * A) * Complex.exp (2 * Complex.I * (θ : ℂ))) +
      reHarmonic ((a : ℂ) * A * ((b : ℂ) * A_R) * Complex.exp (2 * Complex.I * (θ : ℂ))) =
      reHarmonic (2 * (a : ℂ) * (b : ℂ) * (A * A_R) *
        Complex.exp (2 * Complex.I * (θ : ℂ))) := by
    rw [← reHarmonic_add]; congr 2; ring
  have hm0 := reHarmonic_conj_symm_mul (a * b) A A_R
  have hm0' : reHarmonic ((a : ℂ) * A_R * ((b : ℂ) * starRingEnd ℂ A)) +
      reHarmonic ((a : ℂ) * A * ((b : ℂ) * starRingEnd ℂ A_R)) =
      reHarmonic (2 * (a : ℂ) * (b : ℂ) * (A * starRingEnd ℂ A_R)) := by
    convert hm0 using 2
    · congr 1; simp; ring
    · congr 1; simp; ring
    · push_cast; simp only [Complex.star_def]; ring
  linarith

private lemma partialR_harmSum4 (Z3 Z2 Z1 Z0 : ℂ) (k ω r t : ℝ) :
    partialR (fun r' t' ↦
        reHarmonic (Z3 * Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z2 * Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (Z1 * Complex.exp (Complex.I * carrierPhase k ω r' t')) +
        reHarmonic Z0) r t =
      reHarmonic (3 * Complex.I * (k : ℂ) * Z3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) * Z2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * Z1 * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  have hd3 : DifferentiableAt ℝ (fun r' ↦ reHarmonic (Z3 * Complex.exp (3 * Complex.I *
      carrierPhase k ω r' t))) r := by simpa using differentiableAt_reHarmonic_mode_r 3 Z3 k ω r t
  have hd2 : DifferentiableAt ℝ (fun r' ↦ reHarmonic (Z2 * Complex.exp (2 * Complex.I *
      carrierPhase k ω r' t))) r := by simpa using differentiableAt_reHarmonic_mode_r 2 Z2 k ω r t
  have hd1 : DifferentiableAt ℝ (fun r' ↦ reHarmonic (Z1 * Complex.exp (Complex.I *
      carrierPhase k ω r' t))) r := by simpa using differentiableAt_reHarmonic_mode_r 1 Z1 k ω r t
  rw [partialR_apply,
    deriv_fun_add ((hd3.fun_add hd2).fun_add hd1) (differentiableAt_const _),
    deriv_const, add_zero, deriv_fun_add (hd3.fun_add hd2) hd1, deriv_fun_add hd3 hd2]
  have h3 := partialR_reHarmonic_mode3 Z3 k ω r t
  have h2 := partialR_reHarmonic_mode2 Z2 k ω r t
  have h1 := partialR_reHarmonic_mode1 Z1 k ω r t
  simp only [partialR_apply] at h3 h2 h1
  rw [h3, h2, h1]

private lemma thirdOrder_f3_matches {ω V T2 : ℝ} (hω : ω ≠ 0) (hV : V ≠ 0) (hT2 : T2 ≠ 0)
    (k : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    let θ := carrierPhase k ω r t
    let dT2_ρ1 := firstOrderRho A_T2 k ω r t
    let dT1_ρ2 := reHarmonic (rho22Coeff k * (-2 * (V : ℂ) * A * A_R) *
      Complex.exp (2 * Complex.I * θ))
    let dR1_ρ1u1 := firstOrderRho A_R k ω r t * firstOrderU A k ω r t +
      firstOrderRho A k ω r t * firstOrderU A_R k ω r t
    let dR1_u2 := reHarmonic (u22Coeff k ω * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * A_RR * Complex.exp (Complex.I * θ));
    -(2 / (V * T2)) * firstOrderU A k ω r t - dT2_ρ1 - dT1_ρ2 - dR1_ρ1u1 -
      partialR (fun r' t' ↦ firstOrderRho A k ω r' t' * secondOrderU A A_R k ω r' t' +
        secondOrderRho A k ω r' t' * firstOrderU A k ω r' t') r t - dR1_u2 =
      thirdOrderForcingF k ω V T2 A A_R A_RR A_T2 r t := by
  dsimp only
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hVC : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  have hT2C : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  have hAA : star A * A = ((‖A‖ ^ 2 : ℝ) : ℂ) := star_mul_self_normSq A
  have hprod_fn :
      (fun r' t' ↦ firstOrderRho A k ω r' t' * secondOrderU A A_R k ω r' t' +
          secondOrderRho A k ω r' t' * firstOrderU A k ω r' t') =
        fun r' t' ↦
          reHarmonic (-((k : ℂ) ^ 2 * u22Coeff k ω + (k : ℂ) * (ω : ℂ) * rho22Coeff k) * A ^ 3 *
            Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) +
          reHarmonic (-((k : ℂ) ^ 2 * Complex.I / (ω : ℂ)) * (A * A_R) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
          reHarmonic (-((k : ℂ) ^ 2 * u22Coeff k ω + (k : ℂ) * (ω : ℂ) * rho22Coeff k) *
            ((‖A‖ ^ 2 : ℝ) : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r' t')) +
          reHarmonic (-((k : ℂ) ^ 2) * A * star (Complex.I / (ω : ℂ) * A_R)) := by
    ext r' t'
    rw [firstOrderRho_apply, firstOrderU_apply, secondOrderRho_apply, secondOrderU_apply,
      ← rho22Coeff_apply, ← u22Coeff_apply, mul_add, reHarmonic_mode1_mul_mode2,
      reHarmonic_mul_reHarmonic, reHarmonic_mode2_mul_mode1]
    have hsk : star (-((k : ℂ) ^ 2) * A) = -((k : ℂ) ^ 2) * star A := by
      simp only [Complex.star_def, map_mul, map_neg, map_pow, Complex.conj_ofReal]
    have hsku : star (-((k : ℂ) * (ω : ℂ)) * A) = -((k : ℂ) * (ω : ℂ)) * star A := by
      simp only [Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
    rw [hsk, hsku]
    have ha3 : reHarmonic (-((k : ℂ) ^ 2) * A * (u22Coeff k ω * A ^ 2) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (rho22Coeff k * A ^ 2 * (-((k : ℂ) * (ω : ℂ)) * A) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-((k : ℂ) ^ 2 * u22Coeff k ω + (k : ℂ) * (ω : ℂ) * rho22Coeff k) *
          A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) := by
      rw [← reHarmonic_add]; congr 2; ring
    have ha1 : reHarmonic (-((k : ℂ) ^ 2) * star A * (u22Coeff k ω * A ^ 2) *
          Complex.exp (Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (rho22Coeff k * A ^ 2 * (-((k : ℂ) * (ω : ℂ)) * star A) *
          Complex.exp (Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-((k : ℂ) ^ 2 * u22Coeff k ω + (k : ℂ) * (ω : ℂ) * rho22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r' t')) := by
      rw [← reHarmonic_add, ← hAA]; congr 2; ring
    have ha2 : reHarmonic (-((k : ℂ) ^ 2) * A * (Complex.I / (ω : ℂ) * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-((k : ℂ) ^ 2 * Complex.I / (ω : ℂ)) * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) := by congr 2; ring
    rw [ha2]; linarith
  have hdr_prod : partialR (fun r' t' ↦ firstOrderRho A k ω r' t' * secondOrderU A A_R k ω r' t' +
      secondOrderRho A k ω r' t' * firstOrderU A k ω r' t') r t =
      reHarmonic (3 * Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * u22Coeff k ω +
        (k : ℂ) * (ω : ℂ) * rho22Coeff k) * A ^ 3) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * Complex.I / (ω : ℂ)) * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * u22Coeff k ω +
        (k : ℂ) * (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [hprod_fn]; exact partialR_harmSum4 _ _ _ _ k ω r t
  have hdr_rho1u1 : firstOrderRho A_R k ω r t * firstOrderU A k ω r t +
      firstOrderRho A k ω r t * firstOrderU A_R k ω r t =
      reHarmonic (2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) := by
    have h := reHarmonic_mode1_mul_symm (-k ^ 2) (-k * ω) A A_R (carrierPhase k ω r t)
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow] at h
    simp only [firstOrderRho_apply, firstOrderU_apply]
    calc _ = reHarmonic (2 * (-((k : ℂ) ^ 2)) * (-((k : ℂ) * (ω : ℂ))) * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
          reHarmonic (2 * (-((k : ℂ) ^ 2)) * (-((k : ℂ) * (ω : ℂ))) * (A * star A_R)) := by
          simpa [mul_assoc] using h
      _ = _ := by
          congr 1
          · congr 2; ring
          · congr 1; ring
  rw [hdr_prod, hdr_rho1u1, firstOrderU_apply, firstOrderRho_apply, thirdOrderForcingF_apply,
    ← reHarmonic_smul_real]
  have he1 : reHarmonic (((-(2 / (V * T2)) : ℝ) : ℂ) * (-((k : ℂ) * (ω : ℂ)) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t))) -
      reHarmonic (-((k : ℂ) ^ 2) * A_T2 * Complex.exp (Complex.I * carrierPhase k ω r t)) -
      reHarmonic (Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * u22Coeff k ω +
        (k : ℂ) * (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) -
      reHarmonic ((Complex.I / (ω : ℂ)) * A_RR * Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (((k : ℂ) ^ 2 * A_T2 + (2 * (k : ℂ) * (ω : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A -
        (Complex.I / (ω : ℂ)) * A_RR + Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
        (ω : ℂ) * rho22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_sub, ← reHarmonic_sub, ← reHarmonic_sub]
    congr 1; push_cast; field_simp [hVC, hT2C]; ring
  have he0 : -reHarmonic (2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) =
      reHarmonic (-2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A_R)) := by
    rw [← reHarmonic_neg]; congr 1; ring
  have he2 : -reHarmonic (rho22Coeff k * (-2 * (V : ℂ) * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (2 * (k : ℂ) ^ 3 * (ω : ℂ) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (2 * Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * Complex.I / (ω : ℂ)) * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (u22Coeff k ω * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((2 * (V : ℂ) * rho22Coeff k - 2 * u22Coeff k ω - 2 * (k : ℂ) ^ 3 * (ω : ℂ) -
        2 * (k : ℂ) ^ 3 / (ω : ℂ)) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_neg, ← reHarmonic_sub, ← reHarmonic_sub, ← reHarmonic_sub]
    congr 2; field_simp [hωC]; rw [Complex.I_sq]; ring
  have he3 : -reHarmonic (3 * Complex.I * (k : ℂ) * (-((k : ℂ) ^ 2 * u22Coeff k ω +
        (k : ℂ) * (ω : ℂ) * rho22Coeff k) * A ^ 3) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (3 * Complex.I * (k : ℂ) ^ 2 * ((k : ℂ) * u22Coeff k ω +
        (ω : ℂ) * rho22Coeff k) * A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_neg]; congr 2; ring
  linarith

private lemma thirdOrder_g3_rho2dtu1 (k ω r t : ℝ) (A : ℂ) :
    -(secondOrderRho A k ω r t * partialT (firstOrderU A k ω) r t) =
      reHarmonic (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
  have htu1 : partialT (firstOrderU A k ω) r t =
      reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderU_def, partialT_reHarmonic_mode1]; congr 2; ring
  rw [secondOrderRho_apply, ← rho22Coeff_apply, htu1, reHarmonic_mode2_mul_mode1, neg_add,
    ← reHarmonic_neg, ← reHarmonic_neg]
  have hAA' : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, star_mul_self_normSq]
  congr 1
  · congr 2; ring
  · congr 1
    simp only [Complex.star_def, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]
    calc _ = Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * (A * starRingEnd ℂ A) * A *
            Complex.exp (Complex.I * carrierPhase k ω r t) := by ring
      _ = _ := by rw [← Complex.star_def, hAA']

private lemma thirdOrder_g3_bilin_part (k ω V : ℝ) (A A_R : ℂ) (r t : ℝ) :
    let θ := carrierPhase k ω r t;
    -firstOrderRho A k ω r t * firstOrderU (-((V : ℂ)) * A_R) k ω r t -
      firstOrderU A k ω r t * firstOrderU A_R k ω r t -
      firstOrderRho A k ω r t * firstOrderPhi A_R k ω r t -
      reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) * Complex.exp (2 * Complex.I * θ)) -
      reHarmonic (rho22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) -
      reHarmonic (phi22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) =
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
          (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
          (A * A_R) * Complex.exp (2 * Complex.I * θ)) +
        reHarmonic (((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
          (A * star A_R)) := by
  dsimp only
  rw [neg_mul (firstOrderRho A k ω r t)]
  simp only [firstOrderRho_apply, firstOrderU_apply, firstOrderPhi_apply,
    reHarmonic_mul_reHarmonic, Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
  have h1 : -(reHarmonic (-((k : ℂ) ^ 2) * A * (-((k : ℂ) * (ω : ℂ)) * (-((V : ℂ)) * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) ^ 2) * A * (-((k : ℂ) * (ω : ℂ)) * (-((V : ℂ)) * starRingEnd ℂ A_R)))) =
      reHarmonic ((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) * (A * starRingEnd ℂ A_R)) := by
    rw [neg_add, ← reHarmonic_neg, ← reHarmonic_neg]; congr 1
    · congr 2; ring
    · congr 1; ring
  have h2 : -(reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * (-((k : ℂ) * (ω : ℂ)) * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * (-((k : ℂ) * (ω : ℂ)) * starRingEnd ℂ A_R))) =
      reHarmonic (-((k : ℂ) ^ 2 * (ω : ℂ) ^ 2) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) ^ 2 * (ω : ℂ) ^ 2) * (A * starRingEnd ℂ A_R)) := by
    rw [neg_add, ← reHarmonic_neg, ← reHarmonic_neg]; congr 1
    · congr 2; ring
    · congr 1; ring
  have h3 : -(reHarmonic (-((k : ℂ) ^ 2) * A * A_R *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) ^ 2) * A * starRingEnd ℂ A_R)) =
      reHarmonic ((k : ℂ) ^ 2 * (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (A * starRingEnd ℂ A_R)) := by
    rw [neg_add, ← reHarmonic_neg, ← reHarmonic_neg]; congr 1
    · congr 2; ring
    · congr 1; ring
  have hm2 :
      reHarmonic ((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) ^ 2 * (ω : ℂ) ^ 2) * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (rho22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (phi22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
        (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
        (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    simp only [sub_eq_add_neg, ← reHarmonic_neg, ← reHarmonic_add]; congr 2; ring
  have hm0 :
      reHarmonic ((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) * (A * starRingEnd ℂ A_R)) +
      reHarmonic (-((k : ℂ) ^ 2 * (ω : ℂ) ^ 2) * (A * starRingEnd ℂ A_R)) +
      reHarmonic ((k : ℂ) ^ 2 * (A * starRingEnd ℂ A_R)) =
      reHarmonic (((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
        (A * starRingEnd ℂ A_R)) := by
    simp only [← reHarmonic_add]; congr 1; ring
  linarith

private lemma thirdOrder_g3_deriv_part {k ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (A A_R : ℂ) (r t : ℝ) :
    -firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
      firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
      partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
      firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
      secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t =
      reHarmonic (Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + rho22Coeff k +
        (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-3 * (k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-((k : ℂ) ^ 2) * (A * star A_R)) +
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
        2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω - rho22Coeff k) *
        A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hωC : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hAA : star A * A = ((‖A‖ ^ 2 : ℝ) : ℂ) := star_mul_self_normSq A
  have hAA' : A * star A = ((‖A‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hAA]
  have htu2 : partialT (secondOrderU A A_R k ω) r t =
      reHarmonic (-2 * Complex.I * (ω : ℂ) * u22Coeff k ω * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    have h := partialT_twoMode (u22Coeff k ω * A ^ 2) ((Complex.I / (ω : ℂ)) * A_R) k ω r t
    change partialT (secondOrderU A A_R k ω) r t = _ at h
    rw [h]; congr 1
    · congr 2; ring
    · congr 2; field_simp [hωC]; rw [Complex.I_sq]; ring
  have hrΦ2 : partialR (secondOrderPhi A A_R k ω) r t =
      reHarmonic (2 * Complex.I * (k : ℂ) * phi22Coeff k * A ^ 2 *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * A_R * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    have h := partialR_twoMode (phi22Coeff k * A ^ 2) ((2 * Complex.I / (k : ℂ)) * A_R) k ω r t
    change partialR (secondOrderPhi A A_R k ω) r t = _ at h
    rw [h]; congr 1
    · congr 2; ring
    · congr 2; field_simp [hkC]; rw [Complex.I_sq]; ring
  have hu1u2_fn : (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') =
      fun r' t' ↦
        reHarmonic (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (-Complex.I * (k : ℂ) * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
          Complex.exp (Complex.I * carrierPhase k ω r' t')) +
        reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * star ((Complex.I / (ω : ℂ)) * A_R)) := by
    ext r' t'
    rw [firstOrderU_apply, secondOrderU_apply, ← u22Coeff_apply, mul_add,
      reHarmonic_mode1_mul_mode2, reHarmonic_mul_reHarmonic]
    have ha3 : reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * (u22Coeff k ω * A ^ 2) *
          Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r' t')) := by congr 2; ring
    have ha1 : reHarmonic (star (-((k : ℂ) * (ω : ℂ)) * A) * (u22Coeff k ω * A ^ 2) *
          Complex.exp (Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
          Complex.exp (Complex.I * carrierPhase k ω r' t')) := by
      rw [← hAA]; congr 2; simp [Complex.conj_ofReal]; ring
    have ha2 : reHarmonic (-((k : ℂ) * (ω : ℂ)) * A * ((Complex.I / (ω : ℂ)) * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) =
        reHarmonic (-Complex.I * (k : ℂ) * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) := by
      congr 2; field_simp [hωC]
    rw [ha3, ha1, ha2]; ring
  have hdru1u2 : partialR (fun r' t' ↦
      firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t =
      reHarmonic (3 * Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * A ^ 3) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) * (-Complex.I * (k : ℂ) * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [hu1u2_fn]; exact partialR_harmSum4 _ _ _ _ k ω r t
  have hru1 : partialR (firstOrderU A k ω) r t =
      reHarmonic (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderU_def, partialR_reHarmonic_mode1]; congr 2; ring
  have hcubic1 :
      firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t =
      reHarmonic (-Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderRho_apply, firstOrderU_apply, hru1, reHarmonic_mul_reHarmonic]
    have h0 : -((k : ℂ) ^ 2) * A * star (-((k : ℂ) * (ω : ℂ)) * A) =
        (((k ^ 3 * ω * ‖A‖ ^ 2 : ℝ)) : ℂ) := by
      calc -((k : ℂ) ^ 2) * A * star (-((k : ℂ) * (ω : ℂ)) * A)
          = (k : ℂ) ^ 3 * (ω : ℂ) * (A * star A) := by
            simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal]; ring
        _ = (((k ^ 3 * ω * ‖A‖ ^ 2 : ℝ)) : ℂ) := by rw [hAA']; push_cast; ring
    rw [h0, add_mul, reHarmonic_mode2_mul_mode1, reHarmonic_eq_two_mul_re (((k ^ 3 * ω *
      ‖A‖ ^ 2 : ℝ) : ℂ)), Complex.ofReal_re, ← reHarmonic_smul_real, add_assoc, ← reHarmonic_add]
    congr 1
    · congr 1; ring
    · congr 1
      calc -((k : ℂ) ^ 2) * A * (-((k : ℂ) * (ω : ℂ)) * A) *
            star (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A) *
            Complex.exp (Complex.I * carrierPhase k ω r t) +
          (((2 * (k ^ 3 * ω * ‖A‖ ^ 2) : ℝ)) : ℂ) *
            (-Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * A *
              Complex.exp (Complex.I * carrierPhase k ω r t))
          = Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * (A * star A) * A *
              Complex.exp (Complex.I * carrierPhase k ω r t) +
            (-2 * Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
              Complex.exp (Complex.I * carrierPhase k ω r t)) := by
            simp only [Complex.star_def, map_neg, map_mul, map_pow, Complex.conj_I,
              Complex.conj_ofReal]
            push_cast; ring
        _ = _ := by rw [hAA']; ring
  have hrΦ1 : partialR (firstOrderPhi A k ω) r t =
      reHarmonic (Complex.I * (k : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderPhi_def, partialR_reHarmonic_mode1]
  have h_r1u2 : -firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t =
      reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic ((k : ℂ) ^ 2 * (A * star A_R)) := by
    rw [neg_mul, htu2, firstOrderRho_apply, mul_add, reHarmonic_mode1_mul_mode2,
      reHarmonic_mul_reHarmonic]
    simp only [neg_add, ← reHarmonic_neg]
    have g1 : reHarmonic (-(-((k : ℂ) ^ 2) * A * (-2 * Complex.I * (ω : ℂ) * u22Coeff k ω * A ^ 2) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t))) =
        reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by congr 2; ring
    have g2 : reHarmonic (-(star (-((k : ℂ) ^ 2) * A) *
        (-2 * Complex.I * (ω : ℂ) * u22Coeff k ω * A ^ 2) *
        Complex.exp (Complex.I * carrierPhase k ω r t))) =
        reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * ((‖A‖ ^ 2 : ℝ) : ℂ) *
          A * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      congr 2; rw [← hAA]; simp [Complex.conj_ofReal]; ring
    have g3 : reHarmonic (-(-((k : ℂ) ^ 2) * A * A_R *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t))) =
        reHarmonic ((k : ℂ) ^ 2 * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by congr 2; ring
    have g4 : reHarmonic (-(-((k : ℂ) ^ 2) * A * star A_R)) =
        reHarmonic ((k : ℂ) ^ 2 * (A * star A_R)) := by congr 1; ring
    linarith
  have h_r1Φ2 : -(firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t) =
      reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * (k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * (k : ℂ) ^ 2 * (A * star A_R)) := by
    rw [hrΦ2, firstOrderRho_apply, mul_add, reHarmonic_mode1_mul_mode2,
      reHarmonic_mul_reHarmonic]
    simp only [neg_add, ← reHarmonic_neg]
    have g1 : reHarmonic (-(-((k : ℂ) ^ 2) * A * (2 * Complex.I * (k : ℂ) * phi22Coeff k * A ^ 2) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t))) =
        reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by congr 2; ring
    have g2 : reHarmonic (-(star (-((k : ℂ) ^ 2) * A) *
        (2 * Complex.I * (k : ℂ) * phi22Coeff k * A ^ 2) *
        Complex.exp (Complex.I * carrierPhase k ω r t))) =
        reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
      congr 2; rw [← hAA]; simp [Complex.conj_ofReal]; ring
    have g3 : reHarmonic (-(-((k : ℂ) ^ 2) * A * (-2 * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t))) =
        reHarmonic (-2 * (k : ℂ) ^ 2 * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by congr 2; ring
    have g4 : reHarmonic (-(-((k : ℂ) ^ 2) * A * star (-2 * A_R))) =
        reHarmonic (-2 * (k : ℂ) ^ 2 * (A * star A_R)) := by
      congr 1; simp; ring
    linarith
  have h_r2Φ1 : -(secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t) =
      reHarmonic (-Complex.I * (k : ℂ) * rho22Coeff k * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [secondOrderRho_apply, ← rho22Coeff_apply, hrΦ1, reHarmonic_mode2_mul_mode1, neg_add,
      ← reHarmonic_neg, ← reHarmonic_neg]
    congr 1
    · congr 2; ring
    · congr 2; rw [← hAA']; simp [Complex.conj_ofReal]; ring
  rw [sub_eq_add_neg _ (secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t),
    sub_eq_add_neg _ (firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t),
    h_r1u2, hcubic1, hdru1u2, h_r1Φ2, h_r2Φ1]
  have h3_eq : -reHarmonic (3 * Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω *
        A ^ 3) * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (3 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_neg]; congr 2; ring
  have h2_eq : -reHarmonic (2 * Complex.I * (k : ℂ) * (-Complex.I * (k : ℂ) * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (-2 * (k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_neg]; congr 1
    calc -(2 * Complex.I * (k : ℂ) * (-Complex.I * (k : ℂ) * (A * A_R)) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t))
        = 2 * (Complex.I * Complex.I) * (k : ℂ) ^ 2 * (A * A_R) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have h1_eq : -reHarmonic (Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_neg]; congr 1; ring
  have he1 : reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) -
      reHarmonic (-Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) -
      reHarmonic (Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω *
        ((‖A‖ ^ 2 : ℝ) : ℂ) * A) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) +
      reHarmonic (Complex.I * (k : ℂ) * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + rho22Coeff k +
        (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, h1_eq, ← reHarmonic_neg]
    simp only [← reHarmonic_add]; congr 1; ring
  have he2 : reHarmonic ((k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (2 * Complex.I * (k : ℂ) * (-Complex.I * (k : ℂ) * (A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-2 * (k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (-3 * (k : ℂ) ^ 2 * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [sub_eq_add_neg, h2_eq, ← reHarmonic_add, ← reHarmonic_add]; congr 1; ring
  have he0 : reHarmonic ((k : ℂ) ^ 2 * (A * star A_R)) +
      reHarmonic (-2 * (k : ℂ) ^ 2 * (A * star A_R)) =
      reHarmonic (-((k : ℂ) ^ 2) * (A * star A_R)) := by
    rw [← reHarmonic_add]; congr 1; ring
  have he3 : reHarmonic (-2 * Complex.I * (k : ℂ) ^ 2 * (ω : ℂ) * u22Coeff k ω * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (-Complex.I * (k : ℂ) ^ 5 * (ω : ℂ) ^ 2 * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) -
      reHarmonic (3 * Complex.I * (k : ℂ) * (-((k : ℂ) * (ω : ℂ)) * u22Coeff k ω * A ^ 3) *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (2 * Complex.I * (k : ℂ) ^ 3 * phi22Coeff k * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) +
      reHarmonic (-Complex.I * (k : ℂ) * rho22Coeff k * A ^ 3 *
        Complex.exp (3 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
        2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω - rho22Coeff k) *
        A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, h3_eq, ← reHarmonic_neg]
    simp only [← reHarmonic_add]; congr 1; ring
  linarith

private lemma thirdOrder_g3_paper_matches {k ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    -firstOrderU A_T2 k ω r t -
      firstOrderRho A k ω r t * firstOrderU (-((V : ℂ)) * A_R) k ω r t -
      (reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) *
          Complex.exp (Complex.I * carrierPhase k ω r t))) -
      firstOrderU A k ω r t * firstOrderU A_R k ω r t -
      reHarmonic (rho22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
      firstOrderRho A k ω r t * firstOrderPhi A_R k ω r t -
      (reHarmonic (phi22Coeff k * (2 * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
          Complex.exp (Complex.I * carrierPhase k ω r t))) -
      firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
      firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
      partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
      firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
      secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t =
      paperThirdOrderForcingG k ω V A A_R A_RR A_T2 r t := by
  have hlin : -firstOrderU A_T2 k ω r t -
      reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) -
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
        Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) -
        2 / (k : ℂ)) * A_RR) * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderU_apply, ← reHarmonic_neg, ← reHarmonic_sub, ← reHarmonic_sub]
    congr 2; ring
  have hbilin := thirdOrder_g3_bilin_part k ω V A A_R r t
  have hderiv := thirdOrder_g3_deriv_part hk hω A A_R r t
  have hcombine :
      -firstOrderU A_T2 k ω r t -
        firstOrderRho A k ω r t * firstOrderU (-((V : ℂ)) * A_R) k ω r t -
        (reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
          reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) *
            Complex.exp (Complex.I * carrierPhase k ω r t))) -
        firstOrderU A k ω r t * firstOrderU A_R k ω r t -
        reHarmonic (rho22Coeff k * (2 * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
        firstOrderRho A k ω r t * firstOrderPhi A_R k ω r t -
        (reHarmonic (phi22Coeff k * (2 * A * A_R) *
            Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
          reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
            Complex.exp (Complex.I * carrierPhase k ω r t))) -
        firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
        firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
        partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
        firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
        secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t =
      (-firstOrderU A_T2 k ω r t -
        reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) -
        reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
          Complex.exp (Complex.I * carrierPhase k ω r t))) +
      (-firstOrderRho A k ω r t * firstOrderU (-((V : ℂ)) * A_R) k ω r t -
        firstOrderU A k ω r t * firstOrderU A_R k ω r t -
        firstOrderRho A k ω r t * firstOrderPhi A_R k ω r t -
        reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (rho22Coeff k * (2 * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (phi22Coeff k * (2 * A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t))) +
      (-firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
        firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
        partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
        firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
        secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t) := by ring
  rw [hcombine, hlin, hbilin, hderiv, paperThirdOrderForcingG_apply, thirdOrderForcingG_apply]
  have he1 :
      reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) *
          A_RR) * Complex.exp (Complex.I * carrierPhase k ω r t)) +
        reHarmonic (Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω + rho22Coeff k +
          (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 + 2 * (k : ℂ) ^ 2 * phi22Coeff k) *
          ((‖A‖ ^ 2 : ℝ) : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (((k : ℂ) * (ω : ℂ) * A_T2 + Complex.I * ((V : ℂ) / (ω : ℂ) - 2 / (k : ℂ)) *
          A_RR + Complex.I * (k : ℂ) * (-(k : ℂ) * (ω : ℂ) * u22Coeff k ω +
          ((ω : ℂ) ^ 2 + 1) * rho22Coeff k + (k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
          2 * (k : ℂ) ^ 2 * phi22Coeff k) * ((‖A‖ ^ 2 : ℝ) : ℂ) * A) *
          Complex.exp (Complex.I * carrierPhase k ω r t)) -
        reHarmonic (Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * ((‖A‖ ^ 2 : ℝ) : ℂ) * A *
          Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [eq_sub_iff_add_eq, ← reHarmonic_add, ← reHarmonic_add]; congr 2; ring
  have he0 :
      reHarmonic (((V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
          (A * star A_R)) + reHarmonic (-((k : ℂ) ^ 2) * (A * star A_R)) =
      reHarmonic ((k : ℂ) ^ 2 * (ω : ℂ) * ((V : ℂ) * (k : ℂ) - (ω : ℂ)) * (A * star A_R)) := by
    rw [← reHarmonic_add]; congr 1; ring
  have he2 :
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
          (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 + (k : ℂ) ^ 2) *
          (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) +
        reHarmonic (-3 * (k : ℂ) ^ 2 * (A * A_R) *
          Complex.exp (2 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic ((2 * (V : ℂ) * u22Coeff k ω - 2 * rho22Coeff k - 2 * phi22Coeff k +
          (V : ℂ) * (k : ℂ) ^ 3 * (ω : ℂ) - (k : ℂ) ^ 2 * (ω : ℂ) ^ 2 - 2 * (k : ℂ) ^ 2) *
          (A * A_R) * Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_add]; congr 2; ring
  have he3 :
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
          2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω - rho22Coeff k) *
          A ^ 3 * Complex.exp (3 * Complex.I * carrierPhase k ω r t)) =
      reHarmonic (Complex.I * (k : ℂ) * ((k : ℂ) ^ 4 * (ω : ℂ) ^ 2 +
          2 * (k : ℂ) ^ 2 * phi22Coeff k + (k : ℂ) * (ω : ℂ) * u22Coeff k ω -
          ((ω : ℂ) ^ 2 + 1) * rho22Coeff k) * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) -
        reHarmonic (-Complex.I * (k : ℂ) * (ω : ℂ) ^ 2 * rho22Coeff k * A ^ 3 *
          Complex.exp (3 * Complex.I * carrierPhase k ω r t)) := by
    rw [eq_sub_iff_add_eq, ← reHarmonic_add]; congr 2; ring
  linarith

private lemma thirdOrder_h3_matches {k V T2 : ℝ} (hk : k ≠ 0) (hV : V ≠ 0) (hT2 : T2 ≠ 0)
    (ω : ℝ) (A A_R A_RR : ℂ) (r t : ℝ) :
    let dR1_Φ2_r := fun r' t' ↦
      reHarmonic (phi22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
        Complex.exp (Complex.I * carrierPhase k ω r' t'));
    -(2 / (V * T2)) * partialR (firstOrderPhi A k ω) r t - firstOrderPhi A_RR k ω r t -
      2 * partialR dR1_Φ2_r r t = thirdOrderForcingH k ω V T2 A A_R A_RR r t := by
  dsimp only
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hVC : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV
  have hT2C : (T2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT2
  have hruΦ2 : partialR (fun r' t' ↦
      reHarmonic (phi22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
        Complex.exp (Complex.I * carrierPhase k ω r' t'))) r t = _ := partialR_twoMode _ _ k ω r t
  have hrΦ1 : partialR (firstOrderPhi A k ω) r t =
      reHarmonic (Complex.I * (k : ℂ) * A * Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [firstOrderPhi_def, partialR_reHarmonic_mode1]
  rw [hrΦ1, hruΦ2, firstOrderPhi_apply, thirdOrderForcingH_apply, ← reHarmonic_smul_real]
  have hc1 : reHarmonic (((-(2 / (V * T2)) : ℝ) : ℂ) * (Complex.I * (k : ℂ) * A *
        Complex.exp (Complex.I * carrierPhase k ω r t))) -
      reHarmonic (A_RR * Complex.exp (Complex.I * carrierPhase k ω r t)) -
      2 * reHarmonic (Complex.I * (k : ℂ) * ((2 * Complex.I / (k : ℂ)) * A_RR) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) =
      reHarmonic (((-2 * Complex.I * (k : ℂ) / ((V : ℂ) * (T2 : ℂ))) * A + 3 * A_RR) *
        Complex.exp (Complex.I * carrierPhase k ω r t)) := by
    rw [show (2 : ℝ) * _ = reHarmonic ((2 : ℂ) * _) from (reHarmonic_smul_real 2 _).symm,
      ← reHarmonic_sub, ← reHarmonic_sub]
    congr 2; push_cast; field_simp [hkC, hVC, hT2C]; rw [Complex.I_sq]; ring
  have hc2 : -(2 * reHarmonic (2 * Complex.I * (k : ℂ) * (phi22Coeff k * (2 * A * A_R)) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t))) =
      reHarmonic (-8 * Complex.I * (k : ℂ) * phi22Coeff k * (A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r t)) := by
    rw [← reHarmonic_smul_real, ← reHarmonic_neg]; congr 2; push_cast; ring
  linarith

/-- Verification that the multiscale formulas for $f_3$, $g_3$ (including $-\rho_2 \partial_t u_1$),
and $h_3$ (`fluid14.tex`, lines 738–759) evaluate to `thirdOrderForcingF`, `thirdOrderForcingG`,
and `thirdOrderForcingH`. -/
theorem thirdOrder_forcing_matches_multiscale {k ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    {V T2 : ℝ} (hV : V ≠ 0) (hT2 : T2 ≠ 0) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    let θ := carrierPhase k ω r t
    let dT2_ρ1 := firstOrderRho A_T2 k ω r t
    let dT1_ρ2 := reHarmonic (rho22Coeff k * (-2 * (V : ℂ) * A * A_R) *
      Complex.exp (2 * Complex.I * θ))
    let dR1_ρ1u1 := firstOrderRho A_R k ω r t * firstOrderU A k ω r t +
      firstOrderRho A k ω r t * firstOrderU A_R k ω r t
    let dR1_u2 := reHarmonic (u22Coeff k ω * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * A_RR * Complex.exp (Complex.I * θ));
    let f3 := -(2 / (V * T2)) * firstOrderU A k ω r t - dT2_ρ1 - dT1_ρ2 - dR1_ρ1u1 -
      partialR (fun r' t' ↦ firstOrderRho A k ω r' t' * secondOrderU A A_R k ω r' t' +
        secondOrderRho A k ω r' t' * firstOrderU A k ω r' t') r t - dR1_u2
    let dT2_u1 := firstOrderU A_T2 k ω r t
    let dT1_u1 := firstOrderU (-((V : ℂ)) * A_R) k ω r t
    let dT1_u2 := reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
        Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) * Complex.exp (Complex.I * θ))
    let dR1_u1 := firstOrderU A_R k ω r t
    let dR1_ρ2 := reHarmonic (rho22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ))
    let dR1_Φ1 := firstOrderPhi A_R k ω r t
    let dR1_Φ2 := reHarmonic (phi22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR * Complex.exp (Complex.I * θ));
    let g3 := -dT2_u1 - firstOrderRho A k ω r t * dT1_u1 - dT1_u2 -
      firstOrderU A k ω r t * dR1_u1 - dR1_ρ2 - firstOrderRho A k ω r t * dR1_Φ1 - dR1_Φ2 -
      firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
      firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
      partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
      firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
      secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t -
      secondOrderRho A k ω r t * partialT (firstOrderU A k ω) r t
    let dR1_Φ2_r := fun r' t' ↦
      reHarmonic (phi22Coeff k * (2 * A * A_R) *
        Complex.exp (2 * Complex.I * carrierPhase k ω r' t')) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR *
        Complex.exp (Complex.I * carrierPhase k ω r' t'));
    let h3 := -(2 / (V * T2)) * partialR (firstOrderPhi A k ω) r t - firstOrderPhi A_RR k ω r t -
      2 * partialR dR1_Φ2_r r t;
    (f3 = thirdOrderForcingF k ω V T2 A A_R A_RR A_T2 r t ∧
      g3 = thirdOrderForcingG k ω V A A_R A_RR A_T2 r t ∧
      h3 = thirdOrderForcingH k ω V T2 A A_R A_RR r t) := by
  refine ⟨thirdOrder_f3_matches hω hV hT2 k A A_R A_RR A_T2 r t, ?_,
    thirdOrder_h3_matches hk hV hT2 ω A A_R A_RR r t⟩
  rw [sub_eq_add_neg _ (secondOrderRho A k ω r t * partialT (firstOrderU A k ω) r t),
    thirdOrder_g3_paper_matches hk hω V A A_R A_RR A_T2 r t,
    thirdOrder_g3_rho2dtu1, paperThirdOrderForcingG_apply]
  ring

/-- Verification that the printed momentum forcing formula in `fluid14.tex` (lines 746–755),
which omits $-\rho_2 \partial_t u_1$, evaluates to `paperThirdOrderForcingG`. -/
theorem paperThirdOrder_forcing_matches_paper {k ω : ℝ} (hk : k ≠ 0) (hω : ω ≠ 0)
    (V : ℝ) (A A_R A_RR A_T2 : ℂ) (r t : ℝ) :
    let θ := carrierPhase k ω r t
    let dT1_u2 := reHarmonic (u22Coeff k ω * (-2 * (V : ℂ) * A * A_R) *
        Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((Complex.I / (ω : ℂ)) * (-((V : ℂ)) * A_RR) * Complex.exp (Complex.I * θ))
    let dR1_Φ2 := reHarmonic (phi22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) +
      reHarmonic ((2 * Complex.I / (k : ℂ)) * A_RR * Complex.exp (Complex.I * θ));
    -firstOrderU A_T2 k ω r t -
      firstOrderRho A k ω r t * firstOrderU (-((V : ℂ)) * A_R) k ω r t - dT1_u2 -
      firstOrderU A k ω r t * firstOrderU A_R k ω r t -
      reHarmonic (rho22Coeff k * (2 * A * A_R) * Complex.exp (2 * Complex.I * θ)) -
      firstOrderRho A k ω r t * firstOrderPhi A_R k ω r t - dR1_Φ2 -
      firstOrderRho A k ω r t * partialT (secondOrderU A A_R k ω) r t -
      firstOrderRho A k ω r t * firstOrderU A k ω r t * partialR (firstOrderU A k ω) r t -
      partialR (fun r' t' ↦ firstOrderU A k ω r' t' * secondOrderU A A_R k ω r' t') r t -
      firstOrderRho A k ω r t * partialR (secondOrderPhi A A_R k ω) r t -
      secondOrderRho A k ω r t * partialR (firstOrderPhi A k ω) r t =
      paperThirdOrderForcingG k ω V A A_R A_RR A_T2 r t :=
  thirdOrder_g3_paper_matches hk hω V A A_R A_RR A_T2 r t

end Papers.arxiv_2312_16577
