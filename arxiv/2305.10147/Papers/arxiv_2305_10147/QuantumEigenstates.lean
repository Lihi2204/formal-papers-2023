module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.QuantumSymmetries
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical-Harmonic Bridges, Complete 3D Eigenstate Towers, and Quantum Errata Witnesses

Connects the factorization-generated Legendre functions, associated Legendre functions, and
spherical harmonics of `QuantumAngular` to the canonical `Polynomial.legendre`,
`Real.assocLegendre`, and `SphericalHarmonic.sphericalHarmonic` APIs in `PaperLib`, completes
the generated-state ladder and symmetry actions across Sections 2–4 of `arXiv:2305.10147v1`
(`KC_HO_17may23.tex`), constructs the odd-sector 3D harmonic oscillator eigenstate tower, proves
general non-vanishing for all `0 ≤ m ≤ l`, and provides standard-Lean-axiom counterexamples for
two additional source discrepancies.

## Main declarations

* **Canonical spherical-harmonic bridges**:
  `Papers.arxiv_2305_10147.genLegendre_eq_factorial_mul_legendre`,
  `Papers.arxiv_2305_10147.genAssocLegendre_eq_factorial_mul_assocLegendre`,
  `Papers.arxiv_2305_10147.genSphericalHarmonic_eq_sphericalHarmonic`.
* **Section 2 generated-state ladder/shift actions and general non-vanishing**:
  `Papers.arxiv_2305_10147.genAssocLegendre_self_eq_sin_pow`,
  `Papers.arxiv_2305_10147.genAssocLegendre_self_ne_zero`,
  `Papers.arxiv_2305_10147.thetaShiftPlusOp_genAssocLegendre_self`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_genAssocLegendre_self`,
  `Papers.arxiv_2305_10147.thetaShiftMinusOp_genAssocLegendre_succ`,
  `Papers.arxiv_2305_10147.thetaLadderMinusOp_genLegendre_succ`,
  `Papers.arxiv_2305_10147.exists_genSphericalHarmonic_ne_zero`.
* **Section 3 & 4 3D ladder/symmetry actions, odd HO tower, and ground-state properties**:
  `Papers.arxiv_2305_10147.hoLadderPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoLadderMinus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoSymPlus3DOp_comp_hoSymMinus3DOp_eigen`,
  `Papers.arxiv_2305_10147.hoOddRadialState`,
  `Papers.arxiv_2305_10147.hoOddRadialAt`,
  `Papers.arxiv_2305_10147.hoOddState3D`,
  `Papers.arxiv_2305_10147.hoHamiltonian3DOp_hoOddState3D`,
  `Papers.arxiv_2305_10147.lSq3DOp_hoOddState3D`,
  `Papers.arxiv_2305_10147.lz3DOp_hoOddState3D`,
  `Papers.arxiv_2305_10147.comm_kcRadialOp_kcLadderMinusOp_on_eigen`,
  `Papers.arxiv_2305_10147.kcLadderMinusCore_kcCircularState_zero`,
  `Papers.arxiv_2305_10147.kcGround3D_ne_zero`.
* **General 3D quantum commutators and 3D KC ladder operators**:
  `Papers.arxiv_2305_10147.comm_centralHamiltonian3DOp_lSq3DOp_sepWave_general`,
  `Papers.arxiv_2305_10147.comm_centralHamiltonian3DOp_angSymPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.comm_centralHamiltonian3DOp_angSymMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.comm_lSqReducedOp_thetaLadderMinusOp_of_eigen`,
  `Papers.arxiv_2305_10147.comm_lSqReducedOp_thetaLadderPlusOp_of_eigen`,
  `Papers.arxiv_2305_10147.kcLadderPlus3DOp`,
  `Papers.arxiv_2305_10147.kcLadderMinus3DOp`,
  `Papers.arxiv_2305_10147.kcLadderPlus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.kcLadderMinus3DOp_sepWave`,
  `Papers.arxiv_2305_10147.kcLadderPlus3DOp_eigen`,
  `Papers.arxiv_2305_10147.kcLadderMinus3DOp_eigen`.
* **Quantum source-discrepancy counterexamples**:
  `Papers.arxiv_2305_10147.not_hoEvenState_seed_eq_line630`,
  `Papers.arxiv_2305_10147.not_thetaShiftPlusOp_zero_const`.

## Source correspondence

Formalizes the remaining quantum results from `KC_HO_17may23.tex`
(`arXiv:2305.10147v1`):
* Section 2 (lines 172, 206), Section 2.1 (`\label{dtheta}`, lines 274–315),
  and Section 2.2–2.3 (`\label{generating}`, lines 404–433).
* Section 3 (lines 602–632).
* Section 4.2 (`\label{hkc2}`, 3D ladder actions, and ground-state generation, lines 723–767).

## Formalization Notes

1. In Section 3 (unnumbered display on line 630 of `KC_HO_17may23.tex`), the even-sector
   3D harmonic oscillator tower is written with seed $\Psi_{n,0,0}$ instead of $\Psi_{2n,0,0}$;
   for $\omega = 2, n = 1$, $\Psi_{2,0,0}$ has energy $E_2 = 7 \neq 5 = E_1$
   (`not_hoEvenState_seed_eq_line630`).
2. In Section 4.2 (unnumbered display on line 759 of `KC_HO_17may23.tex`), the ground-state
   annihilation conditions write $\hat{\Sigma}^-_{r,0,\theta}\Psi_0 =
   \hat{L}^\pm_{\theta,0,\varphi}\Psi_0 =
   \hat{\Lambda}^-_{0,r}\Psi_0 = 0$; at $m = 0$, the reduced raising shift $\Sigma^+_{\theta,0}$
   on $P_0^0 = 1$ evaluates to $1 \neq 0$ (`not_thetaShiftPlusOp_zero_const`), whereas the
   annihilating operators are $\hat{L}^\pm_{\theta,\varphi}$ and $\hat{S}^+_{r,1,\theta}$
   (`angSymPlus3DOp_kcGround3D`, `kcSymPlus3DOp_kcGround3D` in `QuantumSymmetries`), and the
   regular pre-dilation factor of $\hat{\Lambda}^-_{0,r}$ annihilates $R_0^0$
   (`kcLadderMinusCore_kcCircularState_zero`).
-/

namespace Papers.arxiv_2305_10147

open scoped Topology Polynomial

/-! ### 1. Bridges to canonical `PaperLib` Legendre and spherical harmonic definitions -/

private lemma coeff_shiftedLegendre_recurrence (n m : ℕ) :
    ((n + 2 * m + 3 : ℕ) : ℤ) * (Polynomial.shiftedLegendre n).coeff (m + 1) -
      ((2 * m + 2 * n + 2 : ℕ) : ℤ) * (Polynomial.shiftedLegendre n).coeff m -
      ((n + 1 : ℕ) : ℤ) * (Polynomial.shiftedLegendre (n + 1)).coeff (m + 1) = 0 := by
  rw [Polynomial.coeff_shiftedLegendre, Polynomial.coeff_shiftedLegendre,
    Polynomial.coeff_shiftedLegendre]
  rcases le_or_gt m n with hmn | hnm
  · have h1 : (m + 1) * n.choose (m + 1) = (n - m) * n.choose m := by
      linarith [Nat.choose_succ_right_eq n m]
    have h2 : (m + 1) * (n + m + 1).choose (m + 1) = (n + m + 1) * (n + m).choose m := by
      linarith [Nat.choose_succ_right_eq (n + m + 1) m, Nat.choose_mul_succ_eq (n + m) m]
    have h3 : (m + 1) * (n + 1).choose (m + 1) = (n + 1) * n.choose m := by
      linarith [Nat.choose_succ_right_eq (n + 1) m, Nat.choose_mul_succ_eq n m]
    have h4 : (m + 1) * (n + m + 2).choose (m + 1) = (n + m + 2) * (n + m + 1).choose m := by
      linarith [Nat.choose_succ_right_eq (n + m + 2) m, Nat.choose_mul_succ_eq (n + m + 1) m]
    have h5 : (n + 1) * (n + m + 1).choose m = (n + m + 1) * (n + m).choose m := by
      have hc := Nat.choose_mul_succ_eq (n + m) m
      rw [show n + m + 1 - m = n + 1 by omega] at hc; linarith
    have hpoly : (n + 2 * m + 3) * (n - m) * (n + m + 1) +
        (m + 1) ^ 2 * (2 * m + 2 * n + 2) = (n + 1) * (n + m + 2) * (n + m + 1) := by
      zify [hmn]; ring
    have hnat : (m + 1) ^ 2 * ((n + 2 * m + 3) * (n.choose (m + 1) * (n + m + 1).choose (m + 1)) +
        (2 * m + 2 * n + 2) * (n.choose m * (n + m).choose m)) =
      (m + 1) ^ 2 * ((n + 1) * ((n + 1).choose (m + 1) * (n + m + 2).choose (m + 1))) := by
      calc
        (m + 1) ^ 2 * ((n + 2 * m + 3) * (n.choose (m + 1) * (n + m + 1).choose (m + 1)) +
            (2 * m + 2 * n + 2) * (n.choose m * (n + m).choose m))
            = (n + 2 * m + 3) * (((m + 1) * n.choose (m + 1)) *
                ((m + 1) * (n + m + 1).choose (m + 1))) +
              (m + 1) ^ 2 * (2 * m + 2 * n + 2) * (n.choose m * (n + m).choose m) := by ring
        _ = (n + 2 * m + 3) * (((n - m) * n.choose m) * ((n + m + 1) * (n + m).choose m)) +
              (m + 1) ^ 2 * (2 * m + 2 * n + 2) * (n.choose m * (n + m).choose m) := by rw [h1, h2]
        _ = ((n + 2 * m + 3) * (n - m) * (n + m + 1) +
              (m + 1) ^ 2 * (2 * m + 2 * n + 2)) * (n.choose m * (n + m).choose m) := by ring
        _ = (n + 1) * (n + m + 2) * ((n + m + 1) * (n + m).choose m) * n.choose m := by
            rw [hpoly]; ring
        _ = (n + 1) * (n + m + 2) * ((n + 1) * (n + m + 1).choose m) * n.choose m := by rw [← h5]
        _ = (n + 1) * (((m + 1) * (n + 1).choose (m + 1)) *
              ((m + 1) * (n + m + 2).choose (m + 1))) := by rw [h3, h4]; ring
        _ = (m + 1) ^ 2 * ((n + 1) * ((n + 1).choose (m + 1) * (n + m + 2).choose (m + 1))) := by
            ring
    have hnat' := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m + 1) ^ 2) hnat
    have hs1 : (n + (m + 1)).choose n = (n + m + 1).choose (m + 1) := by
      rw [show n + (m + 1) = n + m + 1 by omega]
      simpa [show n + m + 1 - (m + 1) = n by omega] using
        Nat.choose_symm (by omega : m + 1 ≤ n + m + 1)
    have hs2 : (n + m).choose n = (n + m).choose m := by
      simpa [show n + m - m = n by omega] using Nat.choose_symm (by omega : m ≤ n + m)
    have hs3 : (n + 1 + (m + 1)).choose (n + 1) = (n + m + 2).choose (m + 1) := by
      rw [show n + 1 + (m + 1) = n + m + 2 by omega]
      simpa [show n + m + 2 - (m + 1) = n + 1 by omega] using
        Nat.choose_symm (by omega : m + 1 ≤ n + m + 2)
    rw [hs1, hs2, hs3]
    have hint : (((n + 2 * m + 3) * (n.choose (m + 1) * (n + m + 1).choose (m + 1)) +
        (2 * m + 2 * n + 2) * (n.choose m * (n + m).choose m) : ℕ) : ℤ) =
        (((n + 1) * ((n + 1).choose (m + 1) * (n + m + 2).choose (m + 1)) : ℕ) : ℤ) := by
      exact_mod_cast hnat'
    rw [pow_succ (-1 : ℤ) m]; push_cast at hint ⊢
    linear_combination (-1 : ℤ) ^ m * (-hint)
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m + 1), Nat.choose_eq_zero_of_lt hnm,
      Nat.choose_eq_zero_of_lt (by omega : n + 1 < m + 1)]; simp

private lemma shiftedLegendre_deriv_recurrence (n : ℕ) :
    2 * (Polynomial.X - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.shiftedLegendre n) +
      Polynomial.C ((n + 1 : ℕ) : ℤ) * (1 - 2 * Polynomial.X) * Polynomial.shiftedLegendre n -
      Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.shiftedLegendre (n + 1) = 0 := by
  ext k
  have hX (q : ℤ[X]) : (Polynomial.X * q).coeff k = if 1 ≤ k then q.coeff (k - 1) else 0 := by
    rw [← pow_one (Polynomial.X : ℤ[X]), Polynomial.coeff_X_pow_mul']
  simp only [sub_mul, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_zero, Polynomial.coeff_C_mul, Polynomial.coeff_ofNat_mul, hX,
    Polynomial.coeff_X_pow_mul']
  rcases k with _ | m
  · simp [Polynomial.coeff_shiftedLegendre]
  · simp only [show 1 ≤ m + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
      Polynomial.coeff_derivative]
    have hrec := coeff_shiftedLegendre_recurrence n m
    rcases m with _ | r
    · have h2 : ¬(2 ≤ 1) := by omega
      simp only [zero_add, CharP.cast_eq_zero, mul_zero, h2, ↓reduceIte] at hrec ⊢
      push_cast at hrec ⊢; linear_combination hrec
    · have h2 : 2 ≤ r + 1 + 1 := by omega
      have hsub : r + 1 + 1 - 2 = r := by omega
      simp only [h2, ↓reduceIte, hsub] at hrec ⊢
      push_cast at hrec ⊢; linear_combination hrec

private lemma legendre_deriv_recurrence (l : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (Polynomial.derivative (Polynomial.legendre l)).eval x =
      ((l : ℝ) + 1) * x * (Polynomial.legendre l).eval x -
        ((l : ℝ) + 1) * (Polynomial.legendre (l + 1)).eval x := by
  set q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq : Polynomial.derivative q = Polynomial.C (-1 / 2 : ℝ) := by
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, mul_neg_one, ← Polynomial.C_neg, neg_div]
  have hd1 : Polynomial.derivative (Polynomial.legendre l) =
      Polynomial.C (-1 / 2 : ℝ) *
        (Polynomial.derivative ((Polynomial.shiftedLegendre l).map (algebraMap ℤ ℝ))).comp q := by
    rw [Polynomial.legendre_def, Polynomial.derivative_comp, hq]
  have hqt : q.eval x = (1 - x) / 2 := by
    simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]; ring
  have heval1 : Polynomial.aeval ((1 - x) / 2)
      (Polynomial.derivative (Polynomial.shiftedLegendre l)) =
      -2 * (Polynomial.derivative (Polynomial.legendre l)).eval x := by
    have h := congr_arg (Polynomial.eval x) hd1
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, hqt,
      Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at h
    linarith [h]
  have hrec := congr_arg (Polynomial.aeval ((1 - x) / 2)) (shiftedLegendre_deriv_recurrence l)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_natCast,
    Polynomial.aeval_X, map_zero, Nat.cast_add, Nat.cast_one] at hrec
  rw [← Polynomial.legendre_eval l x, ← Polynomial.legendre_eval (l + 1) x, heval1] at hrec
  linear_combination -hrec

@[expose] public section

/-- Exact bridge between the factorization-generated Legendre functions `genLegendre l` and
canonical `Polynomial.legendre l`: `genLegendre l θ = l! * P_l(cos θ)`. -/
theorem genLegendre_eq_factorial_mul_legendre (l : ℕ) (θ : ℝ) :
    genLegendre l θ = ((l.factorial : ℝ) * (Polynomial.legendre l).eval (Real.cos θ) : ℂ) := by
  induction l generalizing θ with
  | zero => simp
  | succ k ih =>
    have hfun : genLegendre k =
        fun t ↦ ((k.factorial : ℝ) * (Polynomial.legendre k).eval (Real.cos t) : ℂ) :=
      funext ih
    have hp : HasDerivAt (fun t : ℝ ↦ (Polynomial.legendre k).eval (Real.cos t))
        ((Polynomial.derivative (Polynomial.legendre k)).eval (Real.cos θ) * (-Real.sin θ)) θ :=
      ((Polynomial.legendre k).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ ((k.factorial : ℝ) * (Polynomial.legendre k).eval (Real.cos t) : ℂ))
        (-((k.factorial : ℝ) : ℂ) * (Real.sin θ : ℂ) *
          (((Polynomial.derivative (Polynomial.legendre k)).eval (Real.cos θ) : ℝ) : ℂ)) θ := by
      have hd0 := (hp.const_mul (k.factorial : ℝ)).ofReal_comp
      simp_rw [Complex.ofReal_mul] at hd0
      refine hd0.congr_deriv ?_
      simp only [Complex.ofReal_neg]
      ring
    have hrecR : (1 - Real.cos θ ^ 2) *
        Polynomial.eval (Real.cos θ) (Polynomial.derivative (Polynomial.legendre k)) =
        ((k : ℝ) + 1) * Real.cos θ * Polynomial.eval (Real.cos θ) (Polynomial.legendre k) -
          ((k : ℝ) + 1) * Polynomial.eval (Real.cos θ) (Polynomial.legendre (k + 1)) :=
      legendre_deriv_recurrence k (Real.cos θ)
    have hrec := congr_arg Complex.ofReal hrecR
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_cos] at hrec
    have hpyth : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq (θ : ℂ)
    rw [genLegendre_succ, thetaLadderPlusOp_def, hfun, hderiv.deriv, Nat.factorial_succ]
    push_cast
    linear_combination -((k.factorial : ℝ) : ℂ) *
      (hrec + (((Polynomial.derivative (Polynomial.legendre k)).eval (Real.cos θ) : ℝ) : ℂ) * hpyth)

/-- Exact bridge between the factorization-generated associated Legendre functions
`genAssocLegendre l m` and canonical Condon–Shortley `Real.assocLegendre l m (cos θ)` on
`θ ∈ (0, π)`: `genAssocLegendre l m θ = l! * P_l^m(cos θ)`. -/
theorem genAssocLegendre_eq_factorial_mul_assocLegendre (l m : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    genAssocLegendre l m θ =
      ((l.factorial : ℝ) * Real.assocLegendre l (m : ℤ) (Real.cos θ) : ℂ) := by
  induction m generalizing θ with
  | zero =>
    rw [genAssocLegendre_zero, genLegendre_eq_factorial_mul_legendre, Int.ofNat_zero,
      Real.assocLegendre_zero_right]
  | succ k ih =>
    have hev : genAssocLegendre l k =ᶠ[𝓝 θ]
        fun t ↦ ((l.factorial : ℝ) * Real.assocLegendre l (k : ℤ) (Real.cos t) : ℂ) := by
      filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
      exact ih ht
    have hd_real := Real.hasDerivAt_assocLegendre_cos (n := l) (m := (k : ℤ)) (by omega) hθ
    have hd_complex : HasDerivAt
        (fun t : ℝ ↦ ((l.factorial : ℝ) * Real.assocLegendre l (k : ℤ) (Real.cos t) : ℂ))
        (((l.factorial : ℝ) : ℂ) *
          ((k : ℂ) * ((Real.cos θ : ℂ) / (Real.sin θ : ℂ)) *
              (Real.assocLegendre l (k : ℤ) (Real.cos θ) : ℂ) +
            (Real.assocLegendre l ((k : ℤ) + 1) (Real.cos θ) : ℂ))) θ := by
      have hd0 := (hd_real.const_mul (l.factorial : ℝ)).ofReal_comp
      simp_rw [Complex.ofReal_mul] at hd0
      refine hd0.congr_deriv ?_
      push_cast
      ring
    rw [genAssocLegendre_succ, thetaShiftPlusOp_def, hev.deriv_eq, hev.eq_of_nhds,
      hd_complex.deriv, Nat.cast_add, Nat.cast_one]
    push_cast
    ring

/-- Exact bridge between the factorization-generated spherical harmonics `genSphericalHarmonic l m`
and canonical normalized `SphericalHarmonic.sphericalHarmonic l m φ θ` on `θ ∈ (0, π)` for
`m ≤ l` (accounting for the swapped polar/azimuthal argument order `(θ, φ)` vs `(φ, θ)`). -/
theorem genSphericalHarmonic_eq_sphericalHarmonic (l m : ℕ) (hm : m ≤ l) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (φ : ℝ) :
    genSphericalHarmonic l m θ φ =
      (((l.factorial : ℝ) / SphericalHarmonic.normFactor l (m : ℤ) : ℝ) : ℂ) *
        SphericalHarmonic.sphericalHarmonic l (m : ℤ) φ θ := by
  have hnorm : SphericalHarmonic.normFactor l (m : ℤ) ≠ 0 :=
    (SphericalHarmonic.normFactor_pos (by rw [abs_le]; omega)).ne'
  rw [genSphericalHarmonic_eq_sep, genAssocLegendre_eq_factorial_mul_assocLegendre l m hθ,
    SphericalHarmonic.sphericalHarmonic_def, phiEigen_def]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hnorm]

/-! ### 2. Section 2 generated-state actions and general non-vanishing -/

private lemma iterate_derivative_natDegree_eq_C (p : ℝ[X]) :
    Polynomial.derivative^[p.natDegree] p =
      Polynomial.C (p.leadingCoeff * (p.natDegree.factorial : ℝ)) := by
  ext k
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_C]
  rcases k with _ | k
  · simp only [↓reduceIte, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    rw [mul_comm]; rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1 + p.natDegree),
      smul_zero]

/-- Explicit closed form of the top-order (`m = l`) generated associated Legendre function on
`θ ∈ (0, π)`: `genAssocLegendre l l θ = (-1)^l * (l!)^2 * leadingCoeff(P_l) * sin(θ)^l`. -/
theorem genAssocLegendre_self_eq_sin_pow (l : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    genAssocLegendre l l θ =
      (-1 : ℂ) ^ l * ((l.factorial : ℂ) ^ 2 * ((Polynomial.legendre l).leadingCoeff : ℂ)) *
        (Real.sin θ : ℂ) ^ l := by
  have htop : ((Polynomial.derivative^[l]) (Polynomial.legendre l)).eval (Real.cos θ) =
      (Polynomial.legendre l).leadingCoeff * (l.factorial : ℝ) := by
    have hdeg := iterate_derivative_natDegree_eq_C (Polynomial.legendre l)
    rw [Polynomial.natDegree_legendre] at hdeg
    rw [hdeg, Polynomial.eval_C]
  rw [genAssocLegendre_eq_factorial_mul_assocLegendre l l hθ,
    Real.assocLegendre_cos l (l : ℤ) (Set.Ioo_subset_Icc_self hθ),
    Int.natAbs_natCast, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg l) h), htop]
  push_cast
  ring

/-- Non-vanishing of `genAssocLegendre l l θ` everywhere on `θ ∈ (0, π)`. -/
theorem genAssocLegendre_self_ne_zero (l : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    genAssocLegendre l l θ ≠ 0 := by
  rw [genAssocLegendre_self_eq_sin_pow l hθ]
  have hfac : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hlead : ((Polynomial.legendre l).leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero l))
  have hsin : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hθ).ne'
  exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero l (by norm_num)) (mul_ne_zero (pow_ne_zero 2 hfac) hlead))
    (pow_ne_zero l hsin)

/-- Highest-weight annihilation `Σ^+_{θ,l+1} P_l^l = 0` on `(0, π)` (TeX `\label{dtheta2}`,
line 313). -/
theorem thetaShiftPlusOp_genAssocLegendre_self (l : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    thetaShiftPlusOp ((l : ℂ) + 1) (genAssocLegendre l l) θ = 0 := by
  set c : ℂ := (-1 : ℂ) ^ l * ((l.factorial : ℂ) ^ 2 * ((Polynomial.legendre l).leadingCoeff : ℂ))
  have hev : genAssocLegendre l l =ᶠ[𝓝 θ] fun t ↦ c * (Real.sin t : ℂ) ^ l := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact genAssocLegendre_self_eq_sin_pow l ht
  rw [thetaShiftPlusOp_def, hev.deriv_eq, hev.eq_of_nhds, deriv_const_mul_field]
  have h0 := thetaShiftPlusOp_sin_pow l (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [thetaShiftPlusOp_def] at h0
  linear_combination c * h0

/-- Lowest-weight ladder annihilation `Λ^-_{l,θ} P_l^l = 0` on `(0, π)` (TeX line 412). -/
theorem thetaLadderMinusOp_genAssocLegendre_self (l : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    thetaLadderMinusOp (l : ℂ) (genAssocLegendre l l) θ = 0 := by
  set c : ℂ := (-1 : ℂ) ^ l * ((l.factorial : ℂ) ^ 2 * ((Polynomial.legendre l).leadingCoeff : ℂ))
  have hev : genAssocLegendre l l =ᶠ[𝓝 θ] fun t ↦ c * (Real.sin t : ℂ) ^ l := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    exact genAssocLegendre_self_eq_sin_pow l ht
  rw [thetaLadderMinusOp_def, hev.deriv_eq, hev.eq_of_nhds, deriv_const_mul_field]
  have h0 := thetaLadderMinusOp_sin_pow l θ
  rw [thetaLadderMinusOp_def] at h0
  linear_combination c * h0

private lemma contDiffAt_top_genAssocLegendre (l m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (genAssocLegendre l m) θ := by
  induction m with
  | zero =>
    have h0 : genAssocLegendre l 0 = genLegendre l := funext fun t ↦ genAssocLegendre_zero l t
    rw [h0]
    exact (contDiff_genLegendre l).contDiffAt
  | succ k ih =>
    have hf : genAssocLegendre l (k + 1) =
        fun t ↦ deriv (genAssocLegendre l k) t -
          (k : ℂ) * ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * genAssocLegendre l k t := by
      funext t; rw [genAssocLegendre_succ, thetaShiftPlusOp_def]; ring
    rw [hf]
    have hcot : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ (Real.cos t : ℂ) / (Real.sin t : ℂ)) θ := by
      have hreal : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun t : ℝ ↦ Real.cos t / Real.sin t) θ :=
        Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin
      have hcomp := Complex.ofRealCLM.contDiff.comp_contDiffAt θ hreal
      convert hcomp using 1
      ext t; simp [Complex.ofReal_div]
    exact (ih.derivWithin (by simp)).sub ((contDiffAt_const.mul hcot).mul ih)

/-- Downward shift action on generated associated Legendre functions (TeX `\label{dtheta}`,
line 276): `Σ^-_{θ,m+1} P_l^{m+1} = (l - m)(l + m + 1) P_l^m` away from `sin θ = 0`. -/
theorem thetaShiftMinusOp_genAssocLegendre_succ (l m : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    thetaShiftMinusOp ((m : ℂ) + 1) (genAssocLegendre l (m + 1)) θ =
      ((l : ℂ) - m) * ((l : ℂ) + m + 1) * genAssocLegendre l m θ := by
  have hC2 : ContDiffAt ℝ 2 (genAssocLegendre l m) θ :=
    (contDiffAt_top_genAssocLegendre l m hsin).of_le (by simp)
  have hsucc : genAssocLegendre l (m + 1) =
      thetaShiftPlusOp ((m : ℂ) + 1) (genAssocLegendre l m) :=
    funext fun t ↦ genAssocLegendre_succ l m t
  rw [hsucc, thetaShiftMinusOp_comp_thetaShiftPlusOp ((m : ℂ) + 1) hsin hC2,
    add_sub_cancel_right, lSqReducedOp_genAssocLegendre l m hsin]
  ring

/-- Downward ladder action on generated Legendre functions (TeX line 410):
`Λ^-_{l+1,θ} P_{l+1} = (l + 1)^2 P_l` away from `sin θ = 0`. -/
theorem thetaLadderMinusOp_genLegendre_succ (l : ℕ) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    thetaLadderMinusOp ((l : ℂ) + 1) (genLegendre (l + 1)) θ =
      ((l : ℂ) + 1) ^ 2 * genLegendre l θ := by
  have hC2 : ContDiffAt ℝ 2 (genLegendre l) θ :=
    ((contDiff_genLegendre l).of_le (by simp)).contDiffAt
  have hfac := thetaLadderMinusOp_comp_thetaLadderPlusOp ((l : ℂ) + 1) hC2
  rw [add_sub_cancel_right] at hfac
  have haux := (thetaAuxOp_eq_iff_lSqReducedOp (l : ℂ) 0 (genLegendre l) hsin).mpr
    (by simpa using lSqReducedOp_genLegendre l hsin)
  have hsucc : genLegendre (l + 1) = thetaLadderPlusOp ((l : ℂ) + 1) (genLegendre l) :=
    funext fun t ↦ genLegendre_succ l t
  rw [hsucc]
  linear_combination hfac + haux

/-- General non-vanishing of `genSphericalHarmonic l m` for ALL `0 ≤ m ≤ l`: there exists
`θ ∈ (0, π)` such that `genSphericalHarmonic l m θ 0 ≠ 0`. -/
theorem exists_genSphericalHarmonic_ne_zero (l m : ℕ) (hm : m ≤ l) :
    ∃ θ ∈ Set.Ioo 0 Real.pi, genSphericalHarmonic l m θ 0 ≠ 0 := by
  set q : ℝ[X] := Polynomial.derivative^[m] (Polynomial.legendre l)
  have hq_ne : q ≠ 0 := by
    intro hq0
    have hc := congr_arg (fun p : ℝ[X] ↦ p.coeff (l - m)) hq0
    rw [Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hm, Polynomial.coeff_zero,
      nsmul_eq_mul] at hc
    have hdesc : ((l.descFactorial m : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hm).ne'
    have hdeg := Polynomial.natDegree_legendre l
    have hlead : (Polynomial.legendre l).coeff (Polynomial.legendre l).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.legendre_ne_zero l)
    rw [hdeg] at hlead
    exact mul_ne_zero hdesc hlead hc
  have hinf : (Set.Ioo (-1 : ℝ) 1 \ (q.roots.toFinset : Set ℝ)).Infinite :=
    (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).sdiff (Finset.finite_toSet _)
  obtain ⟨x, hx_ioo, hx_not_root⟩ := hinf.nonempty
  have hq_eval : q.eval x ≠ 0 := by
    intro hev
    apply hx_not_root
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
    exact hev
  have hθ : Real.arccos x ∈ Set.Ioo 0 Real.pi :=
    ⟨Real.arccos_pos.mpr hx_ioo.2, Real.arccos_lt_pi.mpr hx_ioo.1⟩
  refine ⟨Real.arccos x, hθ, ?_⟩
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx_ioo.1.le hx_ioo.2.le
  rw [genSphericalHarmonic_eq_sep, genAssocLegendre_eq_factorial_mul_assocLegendre l m hθ,
    Real.assocLegendre_cos l (m : ℤ) (Set.Ioo_subset_Icc_self hθ), Int.natAbs_natCast,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg m) h), hcos,
    phiEigen_apply_zero, mul_one]
  have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hsin : Real.sin (Real.arccos x) ^ m ≠ 0 :=
    pow_ne_zero m (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hm1 : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)
  have hprod := mul_ne_zero hfac (mul_ne_zero (mul_ne_zero hm1 hsin) hq_eval)
  simpa using Complex.ofReal_ne_zero.mpr hprod

/-! ### 3. Section 3 & 4 3D ladder/symmetry theorems and odd HO tower -/

private lemma hoLadderPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderPlusOp ω l (fun u ↦ c * R u) r = c * hoLadderPlusOp ω l R r := by
  have hA : hoAPlusOp ω (l + 1) (fun u ↦ c * R u) = fun u ↦ c * hoAPlusOp ω (l + 1) R u := by
    funext u; rw [hoAPlusOp_def, hoAPlusOp_def, deriv_const_mul_field]; ring
  rw [hoLadderPlusOp_apply, hoLadderPlusOp_apply, hoBMinusOp_def, hoBMinusOp_def, hA,
    deriv_const_mul_field]; ring

private lemma hoLadderMinusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoLadderMinusOp ω l (fun u ↦ c * R u) r = c * hoLadderMinusOp ω l R r := by
  have hA : hoAMinusOp ω l (fun u ↦ c * R u) = fun u ↦ c * hoAMinusOp ω l R u := by
    funext u; rw [hoAMinusOp_def, hoAMinusOp_def, deriv_const_mul_field]; ring
  rw [hoLadderMinusOp_apply, hoLadderMinusOp_apply, hoBPlusOp_def, hoBPlusOp_def, hA,
    deriv_const_mul_field]; ring

private lemma hoLadderPlusOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoLadderPlusOp ω l f r = hoLadderPlusOp ω l g r := by
  have hA : hoAPlusOp ω (l + 1) f =ᶠ[𝓝 r] hoAPlusOp ω (l + 1) g := by
    filter_upwards [h.eventually_nhds, h.deriv.eventually_nhds] with u hu hdu
    rw [hoAPlusOp_def, hoAPlusOp_def, hdu.self_of_nhds, hu.self_of_nhds]
  rw [hoLadderPlusOp_apply, hoLadderPlusOp_apply, hoBMinusOp_def, hoBMinusOp_def,
    hA.deriv_eq, hA.eq_of_nhds]

private lemma hoLadderMinusOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoLadderMinusOp ω l f r = hoLadderMinusOp ω l g r := by
  have hA : hoAMinusOp ω l f =ᶠ[𝓝 r] hoAMinusOp ω l g := by
    filter_upwards [h.eventually_nhds, h.deriv.eventually_nhds] with u hu hdu
    rw [hoAMinusOp_def, hoAMinusOp_def, hdu.self_of_nhds, hu.self_of_nhds]
  rw [hoLadderMinusOp_apply, hoLadderMinusOp_apply, hoBPlusOp_def, hoBPlusOp_def,
    hA.deriv_eq, hA.eq_of_nhds]

private lemma contDiffAt_top_ofReal_div (c : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (fun x : ℝ ↦ c / (x : ℂ)) r := by
  have hinv : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ ((x⁻¹ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.inv hr)
  simpa [div_eq_mul_inv, Complex.ofReal_inv] using contDiffAt_const.mul hinv

private lemma contDiffAt_top_hoLadderPlusOp (ω : ℝ) (l : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ ⊤ R r) :
    ContDiffAt ℝ ⊤ (hoLadderPlusOp ω l R) r := by
  have hx : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hA : ContDiffAt ℝ ⊤ (fun x ↦ hoAPlusOp ω (l + 1) R x) r := by
    have hfn : (fun x ↦ hoAPlusOp ω (l + 1) R x) =
        fun x ↦ -deriv R x + ((l + 1 - 1) / (x : ℂ) + ((ω : ℂ) / 2) * (x : ℂ)) * R x :=
      funext fun x ↦ hoAPlusOp_def ω (l + 1) R x
    rw [hfn]
    exact (hR.derivWithin (by simp)).neg.add
      (((contDiffAt_top_ofReal_div _ hr).add (contDiffAt_const.mul hx)).mul hR)
  have hLfn : hoLadderPlusOp ω l R =
      fun x ↦ deriv (hoAPlusOp ω (l + 1) R) x +
        ((l + 1 + 1) / (x : ℂ) - ((ω : ℂ) / 2) * (x : ℂ)) * hoAPlusOp ω (l + 1) R x := by
    funext x; rw [hoLadderPlusOp_apply, hoBMinusOp_def]
  rw [hLfn]
  exact (hA.derivWithin (by simp)).add
    (((contDiffAt_top_ofReal_div _ hr).sub (contDiffAt_const.mul hx)).mul hA)

private lemma contDiffAt_top_hoShiftPlusOp (ω : ℝ) (l : ℂ) {R : ℝ → ℂ} {r : ℝ}
    (hr : r ≠ 0) (hR : ContDiffAt ℝ ⊤ R r) :
    ContDiffAt ℝ ⊤ (hoShiftPlusOp ω l R) r := by
  have hx : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (x : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hA : ContDiffAt ℝ ⊤ (fun x ↦ hoAPlusOp ω (l - 1) R x) r := by
    have hfn : (fun x ↦ hoAPlusOp ω (l - 1) R x) =
        fun x ↦ -deriv R x + ((l - 1 - 1) / (x : ℂ) + ((ω : ℂ) / 2) * (x : ℂ)) * R x :=
      funext fun x ↦ hoAPlusOp_def ω (l - 1) R x
    rw [hfn]
    exact (hR.derivWithin (by simp)).neg.add
      (((contDiffAt_top_ofReal_div _ hr).add (contDiffAt_const.mul hx)).mul hR)
  have hSfn : hoShiftPlusOp ω l R =
      fun x ↦ -deriv (hoAPlusOp ω (l - 1) R) x +
        ((l - 1) / (x : ℂ) - ((ω : ℂ) / 2) * (x : ℂ)) * hoAPlusOp ω (l - 1) R x := by
    funext x; rw [hoShiftPlusOp_apply, hoBPlusOp_def]
  rw [hSfn]
  exact (hA.derivWithin (by simp)).neg.add
    (((contDiffAt_top_ofReal_div _ hr).sub (contDiffAt_const.mul hx)).mul hA)

private lemma hoShiftPlusOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoShiftPlusOp ω l (fun u ↦ c * R u) r = c * hoShiftPlusOp ω l R r := by
  have hA : hoAPlusOp ω (l - 1) (fun u ↦ c * R u) = fun u ↦ c * hoAPlusOp ω (l - 1) R u := by
    funext u; rw [hoAPlusOp_def, hoAPlusOp_def, deriv_const_mul_field]; ring
  rw [hoShiftPlusOp_apply, hoShiftPlusOp_apply, hoBPlusOp_def, hoBPlusOp_def, hA,
    deriv_const_mul_field]; ring

private lemma hoShiftPlusOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoShiftPlusOp ω l f r = hoShiftPlusOp ω l g r := by
  have hA : hoAPlusOp ω (l - 1) f =ᶠ[𝓝 r] hoAPlusOp ω (l - 1) g := by
    filter_upwards [h.eventually_nhds, h.deriv.eventually_nhds] with u hu hdu
    rw [hoAPlusOp_def, hoAPlusOp_def, hdu.self_of_nhds, hu.self_of_nhds]
  rw [hoShiftPlusOp_apply, hoShiftPlusOp_apply, hoBPlusOp_def, hoBPlusOp_def,
    hA.deriv_eq, hA.eq_of_nhds]

private lemma hoRadialOp_const_mul (ω : ℝ) (l c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    hoRadialOp ω l (fun u ↦ c * R u) r = c * hoRadialOp ω l R r := by
  have hd : deriv (fun u ↦ c * R u) = fun u ↦ c * deriv R u :=
    funext fun u ↦ deriv_const_mul_field c
  rw [hoRadialOp_def, hoRadialOp_def, radialCentralOp_def, radialCentralOp_def, hd,
    deriv_const_mul_field]; ring

private lemma hoRadialOp_congr {ω : ℝ} {l : ℂ} {f g : ℝ → ℂ} {r : ℝ} (h : f =ᶠ[𝓝 r] g) :
    hoRadialOp ω l f r = hoRadialOp ω l g r := by
  rw [hoRadialOp_def, hoRadialOp_def, radialCentralOp_def, radialCentralOp_def,
    h.deriv.deriv_eq, h.deriv_eq, h.eq_of_nhds]

private lemma hoLadderOp_eigen_of_comm (ω : ℝ) (l : ℂ) (m : ℤ) {L : (ℝ → ℂ) → ℝ → ℂ}
    {L3D : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ} {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ) (E' : ℂ)
    (hL3D : ∀ u t p, L3D (sepWave R P m) u t p = sepWave (L R) P m u t p)
    (hR' : hoRadialOp ω l (L R) r = E' * L R r)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := L3D (sepWave R P m)
    hoHamiltonian3DOp ω Ψ' r θ φ = E' * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : L3D (sepWave R P m) = sepWave (L R) P m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hL3D u t p
  dsimp only; rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [hoHamiltonian3DOp_def, centralHamiltonian3DOp_sepWave (hoPotential ω) l m _ _ φ hPeig,
      ← hoRadialOp_def, hR', sepWave_def]; ring
  · rw [lSq3DOp_sepWave, hPeig, sepWave_def]; ring

/-- 3D harmonic oscillator raising ladder theorem: `hoLadderPlus3DOp ω l` shifts the energy
eigenvalue `E ↦ E + 2 ω` while preserving `l(l + 1)` and `m` (TeX line 614). -/
theorem hoLadderPlus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := hoLadderPlus3DOp ω l (sepWave R P m)
    hoHamiltonian3DOp ω Ψ' r θ φ = (E + 2 * (ω : ℂ)) * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hcomm := comm_hoRadialOp_hoLadderPlusOp (ω := ω) (l := l) hr hR
  rw [hoLadderPlusOp_congr hReig, hoLadderPlusOp_const_mul] at hcomm
  exact hoLadderOp_eigen_of_comm ω l m φ (E + 2 * (ω : ℂ))
    (hoLadderPlus3DOp_sepWave ω l R P m) (by linear_combination hcomm) hPeig

/-- 3D harmonic oscillator lowering ladder theorem: `hoLadderMinus3DOp ω l` shifts the energy
eigenvalue `E ↦ E - 2 ω` while preserving `l(l + 1)` and `m` (TeX line 614). -/
theorem hoLadderMinus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ) {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := hoLadderMinus3DOp ω l (sepWave R P m)
    hoHamiltonian3DOp ω Ψ' r θ φ = (E - 2 * (ω : ℂ)) * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hcomm := comm_hoRadialOp_hoLadderMinusOp (ω := ω) (l := l) hr hR
  rw [hoLadderMinusOp_congr hReig, hoLadderMinusOp_const_mul] at hcomm
  exact hoLadderOp_eigen_of_comm ω l m φ (E - 2 * (ω : ℂ))
    (hoLadderMinus3DOp_sepWave ω l R P m) (by linear_combination hcomm) hPeig

/-- Algebraic dependence of the reverse symmetry product `S^+_{r,l,θ} S^-_{r,l,θ}` on the
involutive eigenvalues `(E, l, m)` for the 3D harmonic oscillator (TeX line 603). -/
theorem hoSymPlus3DOp_comp_hoSymMinus3DOp_eigen (ω : ℝ) (E l : ℂ) (m : ℤ)
    {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hR : ContDiffAt ℝ 4 R r)
    (hReig : ∀ᶠ u in 𝓝 r, hoRadialOp ω l R u = E * R u)
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ)
    (hPeig : ∀ᶠ t in 𝓝 θ, lSqReducedOp (m : ℂ) P t = l * (l + 1) * P t) :
    hoSymPlus3DOp ω l (hoSymMinus3DOp ω l (sepWave R P m)) r θ φ =
      (E ^ 2 - ((ω : ℂ) / 2 * (2 * l - 1)) ^ 2) *
        ((l ^ 2 - (m : ℂ) ^ 2) * ((l - 1) ^ 2 - (m : ℂ) ^ 2)) *
        sepWave R P m r θ φ := by
  have hminus : hoSymMinus3DOp ω l (sepWave R P m) =
      sepWave (hoShiftMinusOp ω l R) (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P)) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hoSymMinus3DOp_sepWave ω l R P m u t p
  have hl2 : (l - 2) + 2 = l := by ring
  have hl1 : (l - 2) + 1 = l - 1 := by ring
  rw [hminus, ← hl2, hoSymPlus3DOp_sepWave, hl2, hl1, sepWave_def, sepWave_def]
  have hrad : hoShiftPlusOp ω l (hoShiftMinusOp ω l R) r =
      (E ^ 2 - ((ω : ℂ) / 2 * (2 * l - 1)) ^ 2) * R r := by
    rw [hoShiftPlusOp_comp_hoShiftMinusOp hr hR, hoRadialOp_congr hReig, hoRadialOp_const_mul,
      hReig.self_of_nhds]; ring
  have hsin_ev : ∀ᶠ t in 𝓝 θ, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hsin
  have hQ_C3 : ContDiffAt ℝ 3 (fun t ↦ thetaLadderMinusOp l P t) θ := by
    have hfn : (fun t ↦ thetaLadderMinusOp l P t) =
        fun t ↦ -(Real.sin t : ℂ) * deriv P t + l * (Real.cos t : ℂ) * P t :=
      funext fun t ↦ thetaLadderMinusOp_def l P t
    rw [hfn]
    have hsinC : ContDiffAt ℝ 3 (fun t : ℝ ↦ (Real.sin t : ℂ)) θ :=
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).contDiffAt
    have hcosC : ContDiffAt ℝ 3 (fun t : ℝ ↦ (Real.cos t : ℂ)) θ :=
      (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).contDiffAt
    exact (hsinC.neg.mul (hP.derivWithin (by norm_num))).add
      ((contDiffAt_const.mul hcosC).mul (hP.of_le (by norm_num)))
  have hQ_eig : ∀ᶠ t in 𝓝 θ,
      lSqReducedOp (m : ℂ) (thetaLadderMinusOp l P) t = (l - 1) * l * thetaLadderMinusOp l P t := by
    filter_upwards [hsin_ev, hP.eventually (by simp), hPeig.eventually_nhds] with t ht hPt hEt
    exact (lSqReducedOp_thetaLadderMinusOp_of_eigen l (m : ℂ) ht
      (hPt.of_le (by norm_num)) hEt).1
  have hmid_ev :
      thetaLadderPlusOp (l - 1) (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P)) =ᶠ[𝓝 θ]
        fun t ↦ ((l - 1) ^ 2 - (m : ℂ) ^ 2) * thetaLadderMinusOp l P t := by
    filter_upwards [hsin_ev, hQ_C3.eventually (by simp), hQ_eig] with t ht hQt hEt
    have hfac := thetaLadderPlusOp_comp_thetaLadderMinusOp (l - 1) (hQt.of_le (by norm_num))
    have haux := (thetaAuxOp_eq_iff_lSqReducedOp (l - 1) (m : ℂ)
      (thetaLadderMinusOp l P) ht).mpr (by simpa [sub_add_cancel] using hEt)
    linear_combination hfac + haux
  have h0 : thetaLadderPlusOp l (thetaLadderMinusOp l P) θ = (l ^ 2 - (m : ℂ) ^ 2) * P θ := by
    have hfac0 := thetaLadderPlusOp_comp_thetaLadderMinusOp l (hP.of_le (by norm_num))
    have haux0 := (thetaAuxOp_eq_iff_lSqReducedOp l (m : ℂ) P hsin).mpr hPeig.self_of_nhds
    linear_combination hfac0 + haux0
  rw [thetaLadderPlusOp_def] at h0
  have hpol :
      thetaLadderPlusOp l (thetaLadderPlusOp (l - 1)
        (thetaLadderMinusOp (l - 1) (thetaLadderMinusOp l P))) θ =
        ((l ^ 2 - (m : ℂ) ^ 2) * ((l - 1) ^ 2 - (m : ℂ) ^ 2)) * P θ := by
    rw [thetaLadderPlusOp_def, hmid_ev.deriv_eq, hmid_ev.eq_of_nhds, deriv_const_mul_field]
    linear_combination ((l - 1) ^ 2 - (m : ℂ) ^ 2) * h0
  rw [hrad, hpol]; ring

/-- Odd-sector `l = 1` radial HO eigenstate tower `R_{2n+1}^1` generated recursively from
`hoMaxAngState ω 1` by iterated application of `hoLadderPlusOp ω 1`. -/
noncomputable def hoOddRadialState (ω : ℝ) : ℕ → ℝ → ℂ
  | 0 => hoMaxAngState ω 1
  | n + 1 => hoLadderPlusOp ω 1 (hoOddRadialState ω n)

/-- Definitional expansion of `hoOddRadialState`. -/
theorem hoOddRadialState_def (ω : ℝ) (n : ℕ) : hoOddRadialState ω n =
    match n with | 0 => hoMaxAngState ω 1 | m + 1 => hoLadderPlusOp ω 1 (hoOddRadialState ω m) := by
  cases n <;> rfl

/-- Base case `n = 0` of `hoOddRadialState`. -/
@[simp] theorem hoOddRadialState_zero (ω : ℝ) : hoOddRadialState ω 0 = hoMaxAngState ω 1 := rfl

/-- Recursive step of `hoOddRadialState`. -/
@[simp] theorem hoOddRadialState_succ (ω : ℝ) (n : ℕ) :
    hoOddRadialState ω (n + 1) = hoLadderPlusOp ω 1 (hoOddRadialState ω n) := rfl

private lemma contDiffAt_hoOddRadialState (ω : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (hoOddRadialState ω n) r := by
  induction n with
  | zero => exact (contDiff_hoMaxAngState ω 1).contDiffAt
  | succ m ih => exact contDiffAt_top_hoLadderPlusOp ω 1 hr ih

private lemma hoRadialOp_hoOddRadialState (ω : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoRadialOp ω 1 (hoOddRadialState ω n) r = hoEnergy ω (2 * n + 1) * hoOddRadialState ω n r := by
  induction n generalizing r with
  | zero => simpa using hoRadialOp_hoMaxAngState ω 1 hr
  | succ m ih =>
    have hC4 : ContDiffAt ℝ 4 (hoOddRadialState ω m) r :=
      (contDiffAt_hoOddRadialState ω m hr).of_le (by simp)
    have hcomm := comm_hoRadialOp_hoLadderPlusOp (ω := ω) (l := 1) hr hC4
    have hev : hoRadialOp ω 1 (hoOddRadialState ω m) =ᶠ[𝓝 r]
        fun x ↦ hoEnergy ω (2 * m + 1) * hoOddRadialState ω m x := by
      filter_upwards [isOpen_ne.mem_nhds hr] with x hx; exact ih hx
    have hE : hoEnergy ω (2 * (m + 1) + 1) = hoEnergy ω (2 * m + 1) + 2 * (ω : ℂ) := by
      simp only [hoEnergy_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
    rw [hoOddRadialState_succ, hE]
    rw [hoLadderPlusOp_congr hev, hoLadderPlusOp_const_mul] at hcomm
    linear_combination hcomm

/-- Odd-sector radial HO eigenstates `R_{2n+1}^{2k+1}` generated from `hoOddRadialState ω n` by
iterated application of `hoShiftPlusOp ω (2 * (k + 1) + 1)`. -/
noncomputable def hoOddRadialAt (ω : ℝ) (n : ℕ) : ℕ → ℝ → ℂ
  | 0 => hoOddRadialState ω n
  | k + 1 => hoShiftPlusOp ω (2 * ((k : ℂ) + 1) + 1) (hoOddRadialAt ω n k)

/-- Base case `k = 0` of `hoOddRadialAt`. -/
@[simp] theorem hoOddRadialAt_zero (ω : ℝ) (n : ℕ) :
    hoOddRadialAt ω n 0 = hoOddRadialState ω n := rfl

/-- Recursive step of `hoOddRadialAt`. -/
@[simp] theorem hoOddRadialAt_succ (ω : ℝ) (n k : ℕ) :
    hoOddRadialAt ω n (k + 1) =
      hoShiftPlusOp ω (2 * ((k : ℂ) + 1) + 1) (hoOddRadialAt ω n k) := rfl

private lemma contDiffAt_hoOddRadialAt (ω : ℝ) (n k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ ⊤ (hoOddRadialAt ω n k) r := by
  induction k with
  | zero => exact contDiffAt_hoOddRadialState ω n hr
  | succ k ih => exact contDiffAt_top_hoShiftPlusOp ω (2 * ((k : ℂ) + 1) + 1) hr ih

private lemma hoRadialOp_hoOddRadialAt (ω : ℝ) (n k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    hoRadialOp ω ((2 * k + 1 : ℕ) : ℂ) (hoOddRadialAt ω n k) r =
      hoEnergy ω (2 * n + 1) * hoOddRadialAt ω n k r := by
  induction k generalizing r with
  | zero => simpa using hoRadialOp_hoOddRadialState ω n hr
  | succ k ih =>
    have hC4 : ContDiffAt ℝ 4 (hoOddRadialAt ω n k) r :=
      (contDiffAt_hoOddRadialAt ω n k hr).of_le (by simp)
    have hev : hoRadialOp ω ((2 * k + 1 : ℕ) : ℂ) (hoOddRadialAt ω n k) =ᶠ[𝓝 r]
        fun x ↦ hoEnergy ω (2 * n + 1) * hoOddRadialAt ω n k x := by
      filter_upwards [isOpen_ne.mem_nhds hr] with x hx; exact ih hx
    have hl : ((2 * (k + 1) + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℕ) : ℂ) + 2 := by push_cast; ring
    have hshift : 2 * ((k : ℂ) + 1) + 1 = ((2 * k + 1 : ℕ) : ℂ) + 2 := by push_cast; ring
    rw [hoOddRadialAt_succ, hl, hshift, ← intertwine_hoShiftPlusOp_hoRadialOp hr hC4,
      hoShiftPlusOp_congr hev, hoShiftPlusOp_const_mul]

/-- Generated odd-sector 3D harmonic oscillator eigenstates `Ψ_{2n+1, 2k+1, m}`
(TeX lines 622–625). -/
noncomputable def hoOddState3D (ω : ℝ) (n k m : ℕ) : ℝ → ℝ → ℝ → ℂ :=
  sepWave (hoOddRadialAt ω n k) (genAssocLegendre (2 * k + 1) m) (m : ℤ)

/-- Definitional expansion of `hoOddState3D`. -/
theorem hoOddState3D_def (ω : ℝ) (n k m : ℕ) (r θ φ : ℝ) :
    hoOddState3D ω n k m r θ φ =
      sepWave (hoOddRadialAt ω n k) (genAssocLegendre (2 * k + 1) m) (m : ℤ) r θ φ := rfl

/-- Every generated odd-sector 3D HO state `hoOddState3D ω n k m` is an eigenfunction of
`hoHamiltonian3DOp ω` with eigenvalue `hoEnergy ω (2 * n + 1)`. -/
theorem hoHamiltonian3DOp_hoOddState3D (ω : ℝ) (n k m : ℕ) {r θ : ℝ} (φ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    hoHamiltonian3DOp ω (hoOddState3D ω n k m) r θ φ =
      hoEnergy ω (2 * n + 1) * hoOddState3D ω n k m r θ φ := by
  have hP : lSqReducedOp ((m : ℤ) : ℂ) (genAssocLegendre (2 * k + 1) m) θ =
      ((2 * k + 1 : ℕ) : ℂ) * (((2 * k + 1 : ℕ) : ℂ) + 1) *
        genAssocLegendre (2 * k + 1) m θ := by
    simpa using lSqReducedOp_genAssocLegendre (2 * k + 1) m hsin
  rw [hoOddState3D, hoHamiltonian3DOp_def,
    centralHamiltonian3DOp_sepWave (hoPotential ω) ((2 * k + 1 : ℕ) : ℂ) (m : ℤ) _ _ φ hP,
    ← hoRadialOp_def, hoRadialOp_hoOddRadialAt ω n k hr, sepWave_def]; ring

/-- Every generated odd-sector 3D HO state `hoOddState3D ω n k m` is an eigenfunction of `lSq3DOp`
with eigenvalue `(2 k + 1)(2 k + 2)`. -/
theorem lSq3DOp_hoOddState3D (ω : ℝ) (n k m : ℕ) (r : ℝ) {θ : ℝ} (φ : ℝ)
    (hsin : Real.sin θ ≠ 0) :
    lSq3DOp (hoOddState3D ω n k m) r θ φ =
      ((2 * k + 1 : ℕ) : ℂ) * (((2 * k + 1 : ℕ) : ℂ) + 1) *
        hoOddState3D ω n k m r θ φ := by
  have hP := lSqReducedOp_genAssocLegendre (2 * k + 1) m hsin
  rw [hoOddState3D, lSq3DOp_sepWave]; simp only [Int.cast_natCast]; rw [hP, sepWave_def]; ring

/-- Every generated odd-sector 3D HO state `hoOddState3D ω n k m` is an eigenfunction of `lz3DOp`
with eigenvalue `m`. -/
theorem lz3DOp_hoOddState3D (ω : ℝ) (n k m : ℕ) (r θ φ : ℝ) :
    lz3DOp (hoOddState3D ω n k m) r θ φ = (m : ℂ) * hoOddState3D ω n k m r θ φ := by
  rw [hoOddState3D, lz3DOp_sepWave]; simp

private lemma kcLadderMinusOp_const_mul (k : ℝ) (n : ℕ) (c : ℂ) (R : ℝ → ℂ) (r : ℝ) :
    kcLadderMinusOp k n (fun u ↦ c * R u) r = c * kcLadderMinusOp k n R r := by
  rw [kcLadderMinusOp_apply, kcLadderMinusOp_apply, dilationOp_apply, dilationOp_apply,
    deriv_const_mul_field]; ring

private lemma kcLadderMinusOp_congr_nhds (k : ℝ) (n : ℕ) {f g : ℝ → ℂ} {r : ℝ}
    (h : f =ᶠ[𝓝 (((n : ℝ) + 1) / (n : ℝ) * r)] g) :
    kcLadderMinusOp k n f r = kcLadderMinusOp k n g r := by
  rw [kcLadderMinusOp_apply, kcLadderMinusOp_apply, dilationOp_apply, dilationOp_apply,
    h.deriv_eq, h.eq_of_nhds]

/-- Energy-lowering action and eigenspace commutator of $\hat{\Lambda}^-_{r,n}$ (TeX line 730):
if $n \ge 1$, $r \neq 0$, $R$ is globally $C^3$, and $\hat{H}_\ell R(x) = E_n R(x)$ for all
$x \neq 0$, then $\hat{H}_\ell(\hat{\Lambda}^-_{r,n} R)(r) = E_{n-1}(\hat{\Lambda}^-_{r,n} R)(r)$
and $[\hat{H}_\ell, \hat{\Lambda}^-_{r,n}] R(r) = (E_{n-1} - E_n)\hat{\Lambda}^-_{r,n} R(r)$. -/
theorem comm_kcRadialOp_kcLadderMinusOp_on_eigen (k : ℝ) (l : ℂ) {n : ℕ} {R : ℝ → ℂ} {r : ℝ}
    (hn : 1 ≤ n) (hr : r ≠ 0) (hR : ContDiff ℝ 3 R)
    (heig : ∀ x ≠ 0, kcRadialOp k l R x = kcEnergy k n * R x) :
    kcRadialOp k l (kcLadderMinusOp k n R) r = kcEnergy k (n - 1) * kcLadderMinusOp k n R r ∧
      kcRadialOp k l (kcLadderMinusOp k n R) r - kcLadderMinusOp k n (kcRadialOp k l R) r =
        (kcEnergy k (n - 1) - kcEnergy k n) * kcLadderMinusOp k n R r := by
  set r₁ : ℝ := ((n : ℝ) + 1) / (n : ℝ) * r
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr₁ : r₁ ≠ 0 := mul_ne_zero (div_ne_zero (by positivity) hnR) hr
  have h1 : kcRadialOp k l (kcLadderMinusOp k n R) r =
      kcEnergy k (n - 1) * kcLadderMinusOp k n R r := by
    rw [← kcAuxOp_eq_iff_kcRadialOp k l (n - 1) _ hr,
      ← intertwine_kcLadderMinusOp_kcAuxOp k hn hR.contDiffAt]
    have hev_aux : kcAuxOp k n R =ᶠ[𝓝 r₁] fun x ↦ -(l * (l + 1)) * R x := by
      filter_upwards [eventually_ne_nhds hr₁] with x hx
      exact (kcAuxOp_eq_iff_kcRadialOp k l n R hx).mpr (heig x hx)
    rw [kcLadderMinusOp_congr_nhds k n hev_aux, kcLadderMinusOp_const_mul]
  refine ⟨h1, ?_⟩
  have hev_rad : kcRadialOp k l R =ᶠ[𝓝 r₁] fun x ↦ kcEnergy k n * R x := by
    filter_upwards [eventually_ne_nhds hr₁] with x hx; exact heig x hx
  rw [h1, kcLadderMinusOp_congr_nhds k n hev_rad, kcLadderMinusOp_const_mul]; ring

/-- Regular pre-dilation lowering factor annihilating the KC ground state `kcCircularState k 0`
at `n = 0` (repaired TeX line 760):
`r * deriv (kcCircularState k 0) r + (k / 2) * r * kcCircularState k 0 r = 0`. -/
theorem kcLadderMinusCore_kcCircularState_zero (k : ℝ) (r : ℝ) :
    (r : ℂ) * deriv (kcCircularState k 0) r +
      ((k : ℂ) / 2) * (r : ℂ) * kcCircularState k 0 r = 0 := by
  have hfn : kcCircularState k 0 = fun y : ℝ ↦ Complex.exp (-((k : ℂ) / 2) * (y : ℂ)) :=
    funext fun y ↦ kcCircularState_zero_index k y
  have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-((k : ℂ) / 2) * (y : ℂ)))
      (-((k : ℂ) / 2) * Complex.exp (-((k : ℂ) / 2) * (r : ℂ))) r := by
    have harg : HasDerivAt (fun y : ℝ ↦ -((k : ℂ) / 2) * (y : ℂ)) (-((k : ℂ) / 2)) r := by
      simpa using hof.const_mul (-((k : ℂ) / 2))
    simpa [mul_comm] using harg.cexp
  rw [hfn, hexp.deriv]; ring

/-- Nonvanishing witness for the 3D KC ground state at `(r, θ, φ) = (1, π / 4, 0)`. -/
theorem kcGround3D_ne_zero (k : ℝ) :
    kcGround3D k 1 (Real.pi / 4) 0 ≠ 0 := by
  rw [kcGround3D_def, sepWave_def, kcCircularState_zero_index, genLegendre_zero,
    phiEigen_apply_zero, mul_one, mul_one]
  exact Complex.exp_ne_zero _

/-! ### 4. Quantum source-discrepancy counterexamples (standard Lean axioms) -/

private lemma hasDerivAt_exp_neg_half_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-((1 : ℂ) / 2) * (y : ℂ) ^ 2))
      (-(x : ℂ) * Complex.exp (-((1 : ℂ) / 2) * (x : ℂ) ^ 2)) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2) (2 * (x : ℂ)) x := by
    simpa using (hasDerivAt_pow 2 (x : ℂ)).comp_ofReal
  have harg : HasDerivAt (fun y : ℝ ↦ -((1 : ℂ) / 2) * (y : ℂ) ^ 2) (-(x : ℂ)) x := by
    convert hsq.const_mul (-((1 : ℂ) / 2)) using 1; ring
  simpa [mul_comm] using harg.cexp

/-- Counterexample disproving the seed index `Ψ_{n,0,0}` on line 630 of `KC_HO_17may23.tex`
(where `Ψ_{2n,2ℓ,0}` is written starting from `Ψ_{n,0,0}` rather than `Ψ_{2n,0,0}`): for
`ω = 2` and `n = 1`, `hoEnergy 2 2 = 7 ≠ 5 = hoEnergy 2 1`, and `hoEvenState3D 2 1 0 0` is an
eigenstate with energy `hoEnergy 2 2` rather than `hoEnergy 2 1`. -/
theorem not_hoEvenState_seed_eq_line630 :
    hoEnergy 2 2 ≠ hoEnergy 2 1 ∧
      hoHamiltonian3DOp 2 (hoEvenState3D 2 1 0 0) 1 (Real.pi / 4) 0 ≠
        hoEnergy 2 1 * hoEvenState3D 2 1 0 0 1 (Real.pi / 4) 0 := by
  have hE : hoEnergy 2 2 ≠ hoEnergy 2 1 := by rw [hoEnergy_def, hoEnergy_def]; norm_num
  have hsin : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have heig := hoHamiltonian3DOp_hoEvenState3D 2 1 0 0 0 one_ne_zero hsin
  have hne : hoEvenState3D 2 1 0 0 1 (Real.pi / 4) 0 ≠ 0 := by
    have hR0 : hoMaxAngState 2 0 =
        fun x : ℝ ↦ Complex.exp (-((1 : ℂ) / 2) * (x : ℂ) ^ 2) := by
      ext x; rw [hoMaxAngState_def]; norm_num
    have hA : hoAPlusOp 2 1 (hoMaxAngState 2 0) =
        fun x : ℝ ↦ 2 * (x : ℂ) * Complex.exp (-((1 : ℂ) / 2) * (x : ℂ) ^ 2) := by
      ext x; rw [hoAPlusOp_def, hR0, (hasDerivAt_exp_neg_half_sq x).deriv]; push_cast; ring
    have hdA : deriv (hoAPlusOp 2 1 (hoMaxAngState 2 0)) 1 = 0 := by
      have hof : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 1 := (hasDerivAt_id (1 : ℝ)).ofReal_comp
      have hprod := (hof.const_mul (2 : ℂ)).fun_mul (hasDerivAt_exp_neg_half_sq 1)
      rw [hA, hprod.deriv]; norm_num
    have hval : hoEvenState3D 2 1 0 0 1 (Real.pi / 4) 0 =
        2 * Complex.exp (-((1 : ℂ) / 2)) := by
      rw [hoEvenState3D_def, sepWave_def, hoEvenRadialAt_zero, hoEvenRadialState_succ,
        hoEvenRadialState_zero, hoLadderPlusOp_apply, hoBMinusOp_def,
        show (0 : ℂ) + 1 = 1 by ring, hdA, hA]
      simp only [Nat.mul_zero, genAssocLegendre_zero, genLegendre_zero, phiEigen_apply_zero]
      norm_num
    rw [hval]; exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  refine ⟨hE, ?_⟩
  rw [heig, show (2 * 1 : ℕ) = 2 by norm_num]
  exact fun heq ↦ hE (mul_right_cancel₀ hne heq)

/-- Counterexample disproving the reduced index `m = 0` in the raising angular shift on the
ground state (TeX line 759, `\Lpp{\theta, 0, \varphi} \Psi_0 = 0`): evaluating
`thetaShiftPlusOp 0 (fun _ ↦ 1)` at `θ = π / 4` yields `1 ≠ 0` (the true reduced index
for `m = 0 → 1` is `m + 1 = 1`). -/
theorem not_thetaShiftPlusOp_zero_const :
    thetaShiftPlusOp 0 (fun _ ↦ (1 : ℂ)) (Real.pi / 4) = 1 ∧
      thetaShiftPlusOp 0 (fun _ ↦ (1 : ℂ)) (Real.pi / 4) ≠ 0 := by
  have hcot : (Real.cos (Real.pi / 4) : ℂ) / (Real.sin (Real.pi / 4) : ℂ) = 1 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (Complex.ofReal_ne_zero.mpr (by positivity))
  have hval : thetaShiftPlusOp 0 (fun _ ↦ (1 : ℂ)) (Real.pi / 4) = 1 := by
    rw [thetaShiftPlusOp_def, deriv_const, hcot]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ### 5. General 3D quantum commutators and 3D Kepler–Coulomb ladder actions -/

private lemma centralHamiltonian3DOp_sepWave_general (V : ℝ → ℂ) (R P : ℝ → ℂ) (m : ℤ)
    (r θ φ : ℝ) :
    centralHamiltonian3DOp V (sepWave R P m) r θ φ =
      ((-deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r) * P θ +
        (1 / (r : ℂ) ^ 2) * R r * lSqReducedOp (m : ℂ) P θ) * phiEigen m φ := by
  have hd1 : ∀ t : ℝ, deriv (fun u ↦ sepWave R P m u θ φ) t =
      deriv R t * (P θ * phiEigen m φ) := by
    intro t
    have hfn : (fun u ↦ sepWave R P m u θ φ) = fun u ↦ (P θ * phiEigen m φ) * R u := by
      funext u; rw [sepWave_def]; ring
    rw [hfn, deriv_const_mul_field]; ring
  have hd2 : deriv (fun t ↦ deriv (fun u ↦ sepWave R P m u θ φ) t) r =
      deriv (deriv R) r * (P θ * phiEigen m φ) := by
    have hfn : (fun t ↦ deriv (fun u ↦ sepWave R P m u θ φ) t) =
        fun t ↦ (P θ * phiEigen m φ) * deriv R t := by
      funext t; rw [hd1 t]; ring
    rw [hfn, deriv_const_mul_field]; ring
  rw [centralHamiltonian3DOp_def, hd2, hd1 r, lSq3DOp_sepWave, sepWave_def]
  ring

private lemma contDiffAt_lSqReducedOp (m : ℂ) {P : ℝ → ℂ} {θ : ℝ} {n : ℕ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ (n + 2 : ℕ) P θ) :
    ContDiffAt ℝ (n : ℕ) (lSqReducedOp m P) θ := by
  have hfn : lSqReducedOp m P = fun t ↦
      -deriv (deriv P) t - ((Real.cos t : ℂ) / (Real.sin t : ℂ)) * deriv P t +
        (m ^ 2 / (Real.sin t : ℂ) ^ 2) * P t := by
    funext t; exact lSqReducedOp_def m P t
  rw [hfn]
  have hcot : ContDiffAt ℝ (n : ℕ) (fun t : ℝ ↦ (Real.cos t : ℂ) / (Real.sin t : ℂ)) θ := by
    have hreal : ContDiffAt ℝ (n : ℕ) (fun t : ℝ ↦ Real.cos t / Real.sin t) θ :=
      (Real.contDiff_cos.contDiffAt.div Real.contDiff_sin.contDiffAt hsin).of_le le_top
    have hcomp := Complex.ofRealCLM.contDiff.comp_contDiffAt θ hreal
    convert hcomp using 1
    ext t; simp [Complex.ofReal_div]
  have hinv_sin2 : ContDiffAt ℝ (n : ℕ) (fun t : ℝ ↦ m ^ 2 / (Real.sin t : ℂ) ^ 2) θ := by
    have hreal : ContDiffAt ℝ (n : ℕ) (fun t : ℝ ↦ (Real.sin t ^ 2)⁻¹) θ :=
      ((Real.contDiff_sin.pow 2).contDiffAt.inv (pow_ne_zero 2 hsin)).of_le le_top
    have hcomp := Complex.ofRealCLM.contDiff.comp_contDiffAt θ hreal
    convert (contDiffAt_const (c := m ^ 2)).mul hcomp using 1
    ext t; simp [div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_pow]
  have hdP : ContDiffAt ℝ (n + 1 : ℕ) (deriv P) θ := by
    have hP' : ContDiffAt ℝ (((n + 1 : ℕ) : WithTop ℕ∞) + 1) P θ := by
      convert hP using 2; norm_cast
    exact hP'.derivWithin (by simp)
  have hddP : ContDiffAt ℝ (n : ℕ) (deriv (deriv P)) θ := by
    have hdP' : ContDiffAt ℝ (((n : ℕ) : WithTop ℕ∞) + 1) (deriv P) θ := by
      convert hdP using 2; norm_cast
    exact hdP'.derivWithin (by simp)
  have hdPn : ContDiffAt ℝ (n : ℕ) (deriv P) θ :=
    hdP.of_le (by exact_mod_cast Nat.le_succ n)
  have hPn : ContDiffAt ℝ (n : ℕ) P θ :=
    hP.of_le (by exact_mod_cast Nat.le_add_right n 2)
  exact (hddP.neg.sub (hcot.mul hdPn)).add (hinv_sin2.mul hPn)

private lemma lSqReducedOp_add_const_mul (m c₁ c₂ : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ) :
    lSqReducedOp m (fun t ↦ c₁ * f t + c₂ * g t) θ =
      c₁ * lSqReducedOp m f θ + c₂ * lSqReducedOp m g θ := by
  have hd_ev : deriv (fun t ↦ c₁ * f t + c₂ * g t) =ᶠ[𝓝 θ]
      fun t ↦ c₁ * deriv f t + c₂ * deriv g t := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with t hft hgt
    rw [deriv_fun_add ((hft.differentiableAt (by simp)).const_mul c₁)
      ((hgt.differentiableAt (by simp)).const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field]
  have hdf : DifferentiableAt ℝ (deriv f) θ :=
    (hf.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv f) θ).differentiableAt (by simp)
  have hdg : DifferentiableAt ℝ (deriv g) θ :=
    (hg.derivWithin (by norm_num) : ContDiffAt ℝ 1 (deriv g) θ).differentiableAt (by simp)
  have hdd : deriv (deriv (fun t ↦ c₁ * f t + c₂ * g t)) θ =
      c₁ * deriv (deriv f) θ + c₂ * deriv (deriv g) θ := by
    rw [hd_ev.deriv_eq, deriv_fun_add (hdf.const_mul c₁) (hdg.const_mul c₂),
      deriv_const_mul_field, deriv_const_mul_field]
  rw [lSqReducedOp_def, lSqReducedOp_def, lSqReducedOp_def, hdd, hd_ev.eq_of_nhds]
  ring

private lemma thetaShiftPlusOp_add_const_mul (m c₁ c₂ : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaShiftPlusOp m (fun t ↦ c₁ * f t + c₂ * g t) θ =
      c₁ * thetaShiftPlusOp m f θ + c₂ * thetaShiftPlusOp m g θ := by
  rw [thetaShiftPlusOp_def, thetaShiftPlusOp_def, thetaShiftPlusOp_def,
    deriv_fun_add (hf.const_mul c₁) (hg.const_mul c₂),
    deriv_const_mul_field, deriv_const_mul_field]
  ring

private lemma thetaShiftMinusOp_add_const_mul (m c₁ c₂ : ℂ) {f g : ℝ → ℂ} {θ : ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    thetaShiftMinusOp m (fun t ↦ c₁ * f t + c₂ * g t) θ =
      c₁ * thetaShiftMinusOp m f θ + c₂ * thetaShiftMinusOp m g θ := by
  rw [thetaShiftMinusOp_def, thetaShiftMinusOp_def, thetaShiftMinusOp_def,
    deriv_fun_add (hf.const_mul c₁) (hg.const_mul c₂),
    deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Unconditional commutation `[H, L^2] = 0` on general separated wavefunctions `sepWave R P m`
without any polar eigenfunction assumption. -/
theorem comm_centralHamiltonian3DOp_lSq3DOp_sepWave_general (V : ℝ → ℂ) (R P : ℝ → ℂ) (m : ℤ)
    {r θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 4 P θ) :
    centralHamiltonian3DOp V (lSq3DOp (sepWave R P m)) r θ φ -
      lSq3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ = 0 := by
  set c₁ : ℂ := -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r
  set c₂ : ℂ := (1 / (r : ℂ) ^ 2) * R r
  have hL : lSq3DOp (sepWave R P m) = sepWave R (lSqReducedOp (m : ℂ) P) m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ lSq3DOp_sepWave R P m u t p
  have hHr : centralHamiltonian3DOp V (sepWave R P m) r =
      fun t p ↦ (c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) * phiEigen m p :=
    funext fun t ↦ funext fun p ↦ centralHamiltonian3DOp_sepWave_general V R P m r t p
  have hLP2 : ContDiffAt ℝ 2 (lSqReducedOp (m : ℂ) P) θ :=
    contDiffAt_lSqReducedOp (m : ℂ) (n := 2) hsin hP
  rw [hL, centralHamiltonian3DOp_sepWave_general, lSq3DOp_def, hHr, lSqAngularOp_sep,
    lSqReducedOp_add_const_mul (m : ℂ) c₁ c₂ (hP.of_le (by norm_num)) hLP2]
  ring

/-- 3D angular raising symmetry commutation `[H, L^+_{θ,φ}] = 0` on separated wavefunctions. -/
theorem comm_centralHamiltonian3DOp_angSymPlus3DOp_sepWave (V : ℝ → ℂ) (R P : ℝ → ℂ) (m : ℤ)
    {r θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    centralHamiltonian3DOp V (angSymPlus3DOp (sepWave R P m)) r θ φ -
      angSymPlus3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ = 0 := by
  set c₁ : ℂ := -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r
  set c₂ : ℂ := (1 / (r : ℂ) ^ 2) * R r
  have hA : angSymPlus3DOp (sepWave R P m) =
      sepWave R (thetaShiftPlusOp ((m : ℂ) + 1) P) (m + 1) :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ angSymPlus3DOp_sepWave R P m u t p
  have hHr : centralHamiltonian3DOp V (sepWave R P m) r =
      fun t p ↦ (c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) * phiEigen m p :=
    funext fun t ↦ funext fun p ↦ centralHamiltonian3DOp_sepWave_general V R P m r t p
  have hLP_diff : DifferentiableAt ℝ (lSqReducedOp (m : ℂ) P) θ :=
    (contDiffAt_lSqReducedOp (m : ℂ) (n := 1) hsin hP).differentiableAt (by simp)
  have hsep : angSymPlusOp (fun t p ↦ (c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) * phiEigen m p)
      θ φ = thetaShiftPlusOp ((m : ℂ) + 1) (fun t ↦ c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) θ *
        phiEigen (m + 1) φ := by
    have h := angSymPlusOp_sep (m + 1) (fun t ↦ c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) θ φ
    simpa [add_sub_cancel_right, Int.cast_add, Int.cast_one] using h
  have hinter : lSqReducedOp ((m : ℂ) + 1) (thetaShiftPlusOp ((m : ℂ) + 1) P) θ =
      thetaShiftPlusOp ((m : ℂ) + 1) (lSqReducedOp (m : ℂ) P) θ := by
    simpa [add_sub_cancel_right] using
      intertwine_lSqReducedOp_thetaShiftPlusOp ((m : ℂ) + 1) hsin hP
  rw [hA, centralHamiltonian3DOp_sepWave_general, angSymPlus3DOp_def, hHr, hsep,
    thetaShiftPlusOp_add_const_mul ((m : ℂ) + 1) c₁ c₂ (hP.differentiableAt (by simp)) hLP_diff]
  simp only [Int.cast_add, Int.cast_one]
  rw [hinter]
  ring

/-- 3D angular lowering symmetry commutation `[H, L^-_{θ,φ}] = 0` on separated wavefunctions. -/
theorem comm_centralHamiltonian3DOp_angSymMinus3DOp_sepWave (V : ℝ → ℂ) (R P : ℝ → ℂ) (m : ℤ)
    {r θ : ℝ} (φ : ℝ) (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ) :
    centralHamiltonian3DOp V (angSymMinus3DOp (sepWave R P m)) r θ φ -
      angSymMinus3DOp (centralHamiltonian3DOp V (sepWave R P m)) r θ φ = 0 := by
  set c₁ : ℂ := -deriv (deriv R) r - (2 / (r : ℂ)) * deriv R r + V r * R r
  set c₂ : ℂ := (1 / (r : ℂ) ^ 2) * R r
  have hA : angSymMinus3DOp (sepWave R P m) =
      sepWave R (thetaShiftMinusOp (m : ℂ) P) (m - 1) :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ angSymMinus3DOp_sepWave R P m u t p
  have hHr : centralHamiltonian3DOp V (sepWave R P m) r =
      fun t p ↦ (c₁ * P t + c₂ * lSqReducedOp (m : ℂ) P t) * phiEigen m p :=
    funext fun t ↦ funext fun p ↦ centralHamiltonian3DOp_sepWave_general V R P m r t p
  have hLP_diff : DifferentiableAt ℝ (lSqReducedOp (m : ℂ) P) θ :=
    (contDiffAt_lSqReducedOp (m : ℂ) (n := 1) hsin hP).differentiableAt (by simp)
  have hinter := intertwine_thetaShiftMinusOp_lSqReducedOp (m : ℂ) hsin hP
  rw [hA, centralHamiltonian3DOp_sepWave_general, angSymMinus3DOp_def, hHr, angSymMinusOp_sep,
    thetaShiftMinusOp_add_const_mul (m : ℂ) c₁ c₂ (hP.differentiableAt (by simp)) hLP_diff]
  simp only [Int.cast_sub, Int.cast_one]
  rw [← hinter]
  ring

/-- Explicit on-shell commutator `[L_m^2, Λ^-_{ℓ,θ}] = -2 ℓ Λ^-_{ℓ,θ}` for the reduced angular
lowering ladder operator. -/
theorem comm_lSqReducedOp_thetaLadderMinusOp_of_eigen (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (heig : ∀ᶠ t in 𝓝 θ, lSqReducedOp m P t = l * (l + 1) * P t) :
    lSqReducedOp m (thetaLadderMinusOp l P) θ - thetaLadderMinusOp l (lSqReducedOp m P) θ =
      -(2 * l) * thetaLadderMinusOp l P θ := by
  have h := (lSqReducedOp_thetaLadderMinusOp_of_eigen l m hsin hP heig).2
  linear_combination h

/-- Explicit on-shell commutator `[L_m^2, Λ^+_{ℓ,θ}] = 2 ℓ Λ^+_{ℓ,θ}` for the reduced angular
raising ladder operator. -/
theorem comm_lSqReducedOp_thetaLadderPlusOp_of_eigen (l m : ℂ) {P : ℝ → ℂ} {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hP : ContDiffAt ℝ 3 P θ)
    (heig : ∀ᶠ t in 𝓝 θ, lSqReducedOp m P t = (l - 1) * l * P t) :
    lSqReducedOp m (thetaLadderPlusOp l P) θ - thetaLadderPlusOp l (lSqReducedOp m P) θ =
      2 * l * thetaLadderPlusOp l P θ :=
  (lSqReducedOp_thetaLadderPlusOp_of_eigen l m hsin hP heig).2

/-- 3D Kepler–Coulomb radial raising ladder operator `Λ^+_{r,n}` acting on wavefunctions
`Ψ(r, θ, φ)`. -/
noncomputable def kcLadderPlus3DOp (k : ℝ) (n : ℕ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  kcLadderPlusOp k n (fun u ↦ Ψ u θ φ) r

/-- Definitional expansion of `kcLadderPlus3DOp`. -/
theorem kcLadderPlus3DOp_def (k : ℝ) (n : ℕ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    kcLadderPlus3DOp k n Ψ r θ φ = kcLadderPlusOp k n (fun u ↦ Ψ u θ φ) r := rfl

/-- 3D Kepler–Coulomb radial lowering ladder operator `Λ^-_{r,n}` acting on wavefunctions
`Ψ(r, θ, φ)`. -/
noncomputable def kcLadderMinus3DOp (k : ℝ) (n : ℕ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) : ℂ :=
  kcLadderMinusOp k n (fun u ↦ Ψ u θ φ) r

/-- Definitional expansion of `kcLadderMinus3DOp`. -/
theorem kcLadderMinus3DOp_def (k : ℝ) (n : ℕ) (Ψ : ℝ → ℝ → ℝ → ℂ) (r θ φ : ℝ) :
    kcLadderMinus3DOp k n Ψ r θ φ = kcLadderMinusOp k n (fun u ↦ Ψ u θ φ) r := rfl

/-- Action of `kcLadderPlus3DOp` on a separated wavefunction `sepWave R P m`. -/
theorem kcLadderPlus3DOp_sepWave (k : ℝ) (n : ℕ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    kcLadderPlus3DOp k n (sepWave R P m) r θ φ =
      sepWave (kcLadderPlusOp k n R) P m r θ φ := by
  have hdil : dilationOp ((n : ℝ) / ((n : ℝ) + 1)) (fun u ↦ sepWave R P m u θ φ) =
      fun u ↦ (P θ * phiEigen m φ) * dilationOp ((n : ℝ) / ((n : ℝ) + 1)) R u := by
    funext u; rw [dilationOp_apply, dilationOp_apply, sepWave_def]; ring
  rw [kcLadderPlus3DOp_def, kcLadderPlusOp_apply, sepWave_def, kcLadderPlusOp_apply, hdil,
    deriv_const_mul_field]
  ring

/-- Action of `kcLadderMinus3DOp` on a separated wavefunction `sepWave R P m`. -/
theorem kcLadderMinus3DOp_sepWave (k : ℝ) (n : ℕ) (R P : ℝ → ℂ) (m : ℤ) (r θ φ : ℝ) :
    kcLadderMinus3DOp k n (sepWave R P m) r θ φ =
      sepWave (kcLadderMinusOp k n R) P m r θ φ := by
  have hfn : (fun u ↦ sepWave R P m u θ φ) = fun u ↦ (P θ * phiEigen m φ) * R u := by
    funext u; rw [sepWave_def]; ring
  rw [kcLadderMinus3DOp_def, hfn, kcLadderMinusOp_const_mul, sepWave_def]
  ring

private lemma kcLadderOp_eigen_of_radial (k : ℝ) (l : ℂ) (m : ℤ) {L : (ℝ → ℂ) → ℝ → ℂ}
    {L3D : (ℝ → ℝ → ℝ → ℂ) → ℝ → ℝ → ℝ → ℂ} {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ) (E' : ℂ)
    (hL3D : ∀ u t p, L3D (sepWave R P m) u t p = sepWave (L R) P m u t p)
    (hR' : kcRadialOp k l (L R) r = E' * L R r)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := L3D (sepWave R P m)
    kcHamiltonian3DOp k Ψ' r θ φ = E' * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ := by
  have hΨ' : L3D (sepWave R P m) = sepWave (L R) P m :=
    funext fun u ↦ funext fun t ↦ funext fun p ↦ hL3D u t p
  have hrad : radialCentralOp (fun u ↦ -((k : ℂ) / (u : ℂ))) l (L R) r =
      kcRadialOp k l (L R) r := by
    rw [radialCentralOp_def, kcRadialOp_apply]; ring
  dsimp only; rw [hΨ']
  refine ⟨?_, ?_, lz3DOp_sepWave _ _ _ _ _ _⟩
  · rw [kcHamiltonian3DOp_def,
      centralHamiltonian3DOp_sepWave (fun u ↦ -((k : ℂ) / (u : ℂ))) l m _ _ φ hPeig,
      hrad, hR', sepWave_def]
    ring
  · rw [lSq3DOp_sepWave, hPeig, sepWave_def]; ring

/-- 3D Kepler–Coulomb raising ladder theorem: `kcLadderPlus3DOp k n` maps an eigenstate of
energy `kcEnergy k (n - 1)` to a simultaneous eigenstate of `kcHamiltonian3DOp k`, `lSq3DOp`,
and `lz3DOp` with eigenvalues `(kcEnergy k n, l(l + 1), m)`. -/
theorem kcLadderPlus3DOp_eigen (k : ℝ) (l : ℂ) (m : ℤ) {n : ℕ} {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hn : 1 ≤ n) (hr : r ≠ 0) (hR : ContDiff ℝ 3 R)
    (hReig : ∀ x ≠ 0, kcRadialOp k l R x = kcEnergy k (n - 1) * R x)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := kcLadderPlus3DOp k n (sepWave R P m)
    kcHamiltonian3DOp k Ψ' r θ φ = kcEnergy k n * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ :=
  kcLadderOp_eigen_of_radial k l m φ (kcEnergy k n) (kcLadderPlus3DOp_sepWave k n R P m)
    (comm_kcRadialOp_kcLadderPlusOp_on_eigen k l hn hr hR hReig).1 hPeig

/-- 3D Kepler–Coulomb lowering ladder theorem: `kcLadderMinus3DOp k n` maps an eigenstate of
energy `kcEnergy k n` to a simultaneous eigenstate of `kcHamiltonian3DOp k`, `lSq3DOp`,
and `lz3DOp` with eigenvalues `(kcEnergy k (n - 1), l(l + 1), m)`. -/
theorem kcLadderMinus3DOp_eigen (k : ℝ) (l : ℂ) (m : ℤ) {n : ℕ} {R P : ℝ → ℂ} {r θ : ℝ} (φ : ℝ)
    (hn : 1 ≤ n) (hr : r ≠ 0) (hR : ContDiff ℝ 3 R)
    (hReig : ∀ x ≠ 0, kcRadialOp k l R x = kcEnergy k n * R x)
    (hPeig : lSqReducedOp (m : ℂ) P θ = l * (l + 1) * P θ) :
    let Ψ' := kcLadderMinus3DOp k n (sepWave R P m)
    kcHamiltonian3DOp k Ψ' r θ φ = kcEnergy k (n - 1) * Ψ' r θ φ ∧
      lSq3DOp Ψ' r θ φ = l * (l + 1) * Ψ' r θ φ ∧
      lz3DOp Ψ' r θ φ = (m : ℂ) * Ψ' r θ φ :=
  kcLadderOp_eigen_of_radial k l m φ (kcEnergy k (n - 1)) (kcLadderMinus3DOp_sepWave k n R P m)
    (comm_kcRadialOp_kcLadderMinusOp_on_eigen k l hn hr hR hReig).1 hPeig

end

end Papers.arxiv_2305_10147
