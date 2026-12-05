module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jinbing Chen and Dmitry E. Pelinovsky, "Rogue waves arising on the standing periodic waves in
   the Ablowitz-Ladik equation", arXiv:2303.17052 (v1), https://arxiv.org/abs/2303.17052v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2303_17052.BandEndpoints
public import Papers.arxiv_2303_17052.DispersionAndRoots
public import Papers.arxiv_2303_17052.LaxPair
public import Papers.arxiv_2303_17052.NonperiodicSolutions
public import Papers.arxiv_2303_17052.SpectralStability
public import Papers.arxiv_2303_17052.StandingWaves
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Sqrt

/-!
# Simplified Nonperiodic $\theta$-System (Lemma `\ref{lem-clear-expressions}`)

Formalizes Lemma `\ref{lem-clear-expressions}` (`ALwaves.tex` Section 5,
`\eqref{theta-1-1}`--`\eqref{theta-2-6}`) and constructs the linear-in-$t$ nonperiodic second
Lax solution $\theta_n(t) = \Theta_n + i t$ with $\Theta_0 = 0$:

* Exact reduction $\dot{\theta}_n = i$ (`thetaTimeDeriv = I`) for all eight dnoidal and all eight
  cnoidal band-endpoint roots (`thetaTimeDeriv_eq_I_dnoidal_all`,
  `thetaTimeDeriv_eq_I_cnoidal_all`).
* Explicit spatial difference formulas `\eqref{theta-1-1}` (dnoidal,
  `thetaSpatialStep_dnoidal_all`) and `\eqref{theta-2-7}` (cnoidal,
  `thetaSpatialStep_cnoidal_all`) with denominator `thetaGamma` ($\Gamma_n$) and
  `thetaGamma_re_pos_cnoidal` ($\mathrm{Re}(\Gamma_n) > 0$).
* Telescoping spatial antiderivative `thetaSpatialPrefix` and
  `exists_theta_linear_in_t_of_thetaTimeDeriv_eq_I` realizing $\theta_n(t) = \Theta_n + i t$ as a
  globally unbounded separated Lax solution.

## Main declarations

* `Papers.arxiv_2303_17052.thetaGamma`: denominator $\Gamma_n$ in `\eqref{theta-2-7}`.
* `Papers.arxiv_2303_17052.thetaTimeDeriv_eq_I_dnoidal_all`,
  `Papers.arxiv_2303_17052.thetaSpatialStep_dnoidal_all`: Lemma `\ref{lem-clear-expressions}`
  for all eight dnoidal roots (`\eqref{theta-1-1}`).
* `Papers.arxiv_2303_17052.thetaTimeDeriv_eq_I_cnoidal_all`,
  `Papers.arxiv_2303_17052.thetaGamma_re_pos_cnoidal`,
  `Papers.arxiv_2303_17052.thetaSpatialStep_cnoidal_all`: Lemma `\ref{lem-clear-expressions}`
  for all eight cnoidal roots (`\eqref{theta-2-7}`).
* `Papers.arxiv_2303_17052.thetaSpatialPrefix`,
  `Papers.arxiv_2303_17052.exists_theta_linear_in_t_of_thetaTimeDeriv_eq_I`: global separated
  second solution with $\theta_n(t) = \Theta_n + i t$.

## Source correspondence

* `ALwaves.tex` Section 5 (`\label{lem-clear-expressions}`, `\eqref{theta-1-1}`,
  `\eqref{theta-2-7}`, `\eqref{theta-2-6}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_17052

open Complex Real Filter TauCeti.Real
open scoped ComplexOrder

/-! ### Auxiliary polynomial factoring -/

private theorem normSq_add_mul_thetaDelta_factor (u lam1 p q : ℂ) :
    ((normSq p : ℂ) + (normSq q : ℂ)) * thetaDelta u lam1 p q =
      ((normSq lam1 : ℂ) ^ 2 + (normSq lam1 : ℂ) * (normSq u : ℂ)) *
        (p ^ 2 * starRingEnd ℂ p ^ 2) +
      (1 + (normSq lam1 : ℂ) * (normSq u : ℂ)) *
        (q ^ 2 * starRingEnd ℂ q ^ 2) +
      (((normSq lam1 : ℂ) ^ 2 + (normSq lam1 : ℂ) * (normSq u : ℂ)) +
        (1 + (normSq lam1 : ℂ) * (normSq u : ℂ))) *
        ((p * q) * (starRingEnd ℂ p * starRingEnd ℂ q)) +
      ((normSq lam1 : ℂ) - 1) * (starRingEnd ℂ lam1 * u) *
        ((p * q) * starRingEnd ℂ p ^ 2 + q ^ 2 * (starRingEnd ℂ p * starRingEnd ℂ q)) +
      ((normSq lam1 : ℂ) - 1) * (lam1 * starRingEnd ℂ u) *
        (p ^ 2 * (starRingEnd ℂ p * starRingEnd ℂ q) + (p * q) * starRingEnd ℂ q ^ 2) := by
  rw [thetaDelta_def]
  have hns_p : (normSq p : ℂ) = p * starRingEnd ℂ p := (mul_conj p).symm
  have hns_q : (normSq q : ℂ) = q * starRingEnd ℂ q := (mul_conj q).symm
  rw [hns_p, hns_q]
  ring

private theorem normSq_add_sq_factor (p q : ℂ) :
    ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 =
      p ^ 2 * starRingEnd ℂ p ^ 2 + q ^ 2 * starRingEnd ℂ q ^ 2 +
        2 * (p * q) * (starRingEnd ℂ p * starRingEnd ℂ q) := by
  have hns_p : (normSq p : ℂ) = p * starRingEnd ℂ p := (mul_conj p).symm
  have hns_q : (normSq q : ℂ) = q * starRingEnd ℂ q := (mul_conj q).symm
  rw [hns_p, hns_q]
  ring

private theorem normSq_add_ne_zero_of_pos_or {p q : ℂ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := by
  have hpos : 0 < normSq p + normSq q := by
    rcases hpq with hp | hq
    · linarith [normSq_pos.2 hp, normSq_nonneg q]
    · linarith [normSq_nonneg p, normSq_pos.2 hq]
  exact_mod_cast hpos.ne'

/-! ### Simplified spatial and temporal $\theta$-equations: dnoidal case -/

private theorem thetaTimeDeriv_eq_I_of_real_sq_eigen {u um1 : ℝ} {ω r : ℝ} {σ1 : ℤ} {F1 : ℝ}
    {p q : ℂ} (hr : r ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_nn : 0 ≤ F1)
    (hω : (ω : ℂ) = 1 / 2 * ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) +
      (σ1 : ℂ) * (Real.sqrt F1 : ℂ))
    (hF1_eq : (F1 : ℂ) = 2 * (ω : ℂ) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)
    (hp2 : p ^ 2 = (r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = (r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ)) :
    thetaTimeDeriv (u : ℂ) (um1 : ℂ) (r : ℂ) p q = I := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hD_ne : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := normSq_add_ne_zero_of_pos_or hpq
  have hnl : (normSq (r : ℂ) : ℂ) = (r : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  have hnl_ne : (normSq (r : ℂ) : ℂ) ≠ 0 := by rw [hnl]; exact pow_ne_zero 2 hrc
  have hconj_p2 : starRingEnd ℂ p ^ 2 = (r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hp2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_q2 : starRingEnd ℂ q ^ 2 = (r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hq2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_pq : starRingEnd ℂ p * starRingEnd ℂ q =
      (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hpq_eq
    simpa only [map_mul, map_sub, map_intCast, conj_ofReal] using hc
  have hσ2 : (σ1 : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsF1_sq : (Real.sqrt F1 : ℂ) ^ 2 = (F1 : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hF1_nn]
  have hF1_sub : (F1 : ℂ) =
      ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2 + 2 * (σ1 : ℂ) * (Real.sqrt F1 : ℂ)) * (u : ℂ) * (um1 : ℂ) -
        (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2 := by
    rw [hF1_eq, hω]; ring
  have hsig_eq : ((r : ℂ) ^ 2 - 1) * thetaSigma (u : ℂ) (um1 : ℂ) (r : ℂ) p q =
      (r : ℂ) ^ 2 * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
    rw [thetaSigma_def, normSq_add_sq_factor, hp2, hq2, hpq_eq, hconj_p2, hconj_q2, hconj_pq]
    simp only [conj_ofReal]
    have hpow : ((σ1 : ℂ) * (Real.sqrt F1 : ℂ)) ^ 2 = (F1 : ℂ) := by
      rw [mul_pow, hσ2, one_mul, hsF1_sq]
    have hdiff : ((r : ℂ) ^ 2 - 1) *
        (((r : ℂ) * (u : ℂ) + (r : ℂ) * (um1 : ℂ)) *
            ((r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ)) +
          ((r : ℂ) * (u : ℂ) + (r : ℂ) * (um1 : ℂ)) *
            ((r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ)) -
          (1 + (normSq (r : ℂ) : ℂ)⁻¹) * ((r : ℂ) ^ 2 - (r : ℂ) ^ 2) *
            ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ))) -
        (r : ℂ) ^ 2 *
          (((r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ)) *
              ((r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ)) +
            ((r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ)) *
              ((r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ)) +
            2 * ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ)) *
              ((σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ))) = 0 := by
      calc ((r : ℂ) ^ 2 - 1) * _ - (r : ℂ) ^ 2 * _
          = -2 * (r : ℂ) ^ 2 * (((σ1 : ℂ) * (Real.sqrt F1 : ℂ)) ^ 2 -
              (((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2 +
                2 * (σ1 : ℂ) * (Real.sqrt F1 : ℂ)) * (u : ℂ) * (um1 : ℂ) -
                (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)) := by
              field_simp [hrc]; ring
        _ = 0 := by rw [hpow, ← hF1_sub]; ring
    linear_combination hdiff
  rw [thetaTimeDeriv_def, div_eq_iff (mul_ne_zero hnl_ne (pow_ne_zero 2 hD_ne)), hnl]
  calc I * ((r : ℂ) ^ 2 - 1) * thetaSigma (u : ℂ) (um1 : ℂ) (r : ℂ) p q
      = I * (((r : ℂ) ^ 2 - 1) * thetaSigma (u : ℂ) (um1 : ℂ) (r : ℂ) p q) := by ring
    _ = I * ((r : ℂ) ^ 2 * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2) := by rw [hsig_eq]

private theorem thetaSpatialStep_eq_dnoidal_of_real_sq_eigen {u um1 : ℝ} {ω r : ℝ} {σ1 : ℤ}
    {F1 : ℝ} {p q : ℂ} (hr : r ≠ 0) (hr1 : r ^ 2 ≠ 1) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_nn : 0 ≤ F1)
    (hden_dn : (F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (u : ℂ) ^ 2 + (u : ℂ) ^ 4 ≠ 0)
    (hω : (ω : ℂ) = 1 / 2 * ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) +
      (σ1 : ℂ) * (Real.sqrt F1 : ℂ))
    (hF1_eq : (F1 : ℂ) = 2 * (ω : ℂ) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)
    (hp2 : p ^ 2 = (r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = (r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ)) :
    thetaSpatialStep (u : ℂ) (r : ℂ) p q =
      (((r : ℂ) + (r : ℂ)⁻¹) * ((normSq (u : ℂ) : ℂ) - (σ1 : ℂ) * (Real.sqrt F1 : ℂ))) /
        (((r : ℂ) - (r : ℂ)⁻¹) *
          ((F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (normSq (u : ℂ) : ℂ) +
            (normSq (u : ℂ) : ℂ) ^ 2)) := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr
  have hD_ne : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := normSq_add_ne_zero_of_pos_or hpq
  have hDel_ne : thetaDelta (u : ℂ) (r : ℂ) p q ≠ 0 := thetaDelta_ne_zero hrc hpq
  have hr_sub_ne : (r : ℂ) - (r : ℂ)⁻¹ ≠ 0 := by
    intro h0
    have h1 : (r : ℂ) ^ 2 - 1 = 0 := by
      have hmul := congrArg ((r : ℂ) * ·) h0
      rw [mul_sub, mul_inv_cancel₀ hrc, mul_zero] at hmul; linear_combination hmul
    exact hr1 (ofReal_inj.1 (by simpa [sub_eq_zero] using h1))
  have hns_r : (normSq (r : ℂ) : ℂ) = (r : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  have hns_u : (normSq (u : ℂ) : ℂ) = (u : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  have hconj_p2 : starRingEnd ℂ p ^ 2 = (r : ℂ) * (u : ℂ) - (r : ℂ)⁻¹ * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hp2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_q2 : starRingEnd ℂ q ^ 2 = (r : ℂ) * (um1 : ℂ) - (r : ℂ)⁻¹ * (u : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hq2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_pq : starRingEnd ℂ p * starRingEnd ℂ q =
      (σ1 : ℂ) * (Real.sqrt F1 : ℂ) - (u : ℂ) * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hpq_eq
    simpa only [map_mul, map_sub, map_intCast, conj_ofReal] using hc
  have hσ2 : (σ1 : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsF1_sq : (Real.sqrt F1 : ℂ) ^ 2 = (F1 : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hF1_nn]
  have hF1_sub : (F1 : ℂ) =
      ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2 + 2 * (σ1 : ℂ) * (Real.sqrt F1 : ℂ)) * (u : ℂ) * (um1 : ℂ) -
        (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2 := by
    rw [hF1_eq, hω]; ring
  rw [thetaSpatialStep_def, mul_assoc _ (starRingEnd ℂ p) (starRingEnd ℂ q),
    hns_u, show ((u : ℂ) ^ 2) ^ 2 = (u : ℂ) ^ 4 by ring]
  rw [div_eq_div_iff (mul_ne_zero hD_ne hDel_ne) (mul_ne_zero hr_sub_ne hden_dn)]
  rw [mul_assoc, normSq_add_mul_thetaDelta_factor, hp2, hq2, hpq_eq, hconj_p2, hconj_q2, hconj_pq,
    hns_r, hns_u]
  simp only [conj_ofReal]
  rw [hω]
  set sF : ℂ := (Real.sqrt F1 : ℂ)
  set σ : ℂ := (σ1 : ℂ)
  set K : ℂ :=
    ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2
  set M : ℂ := 2 * σ * (u : ℂ) * (um1 : ℂ)
  have hsF_sq_M : sF ^ 2 = M * sF + K := by
    dsimp only [M, K, sF, σ]; rw [hsF1_sq, hF1_sub]; ring
  have hsF_cu_M : sF ^ 3 = (M ^ 2 + K) * sF + M * K := by
    calc sF ^ 3 = sF * sF ^ 2 := by ring
      _ = sF * (M * sF + K) := by rw [hsF_sq_M]
      _ = M * sF ^ 2 + K * sF := by ring
      _ = M * (M * sF + K) + K * sF := by rw [hsF_sq_M]
      _ = (M ^ 2 + K) * sF + M * K := by ring
  rw [hF1_sub]
  apply sub_eq_zero.1
  field_simp [hrc]
  ring_nf
  simp only [hsF_cu_M, hsF_sq_M]
  dsimp only [M, K, σ]
  rcases hσ with rfl | rfl <;> (field_simp [hrc]; push_cast; ring)

private theorem dnoidal_sq_eigen_setup {α k r : ℝ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hαK : α < legendreK k)
    (hr_mem : r ∈ ([dnoidalRoot1 α k, -dnoidalRoot1 α k, (dnoidalRoot1 α k)⁻¹,
        -(dnoidalRoot1 α k)⁻¹,
      dnoidalRoot2 α k, -dnoidalRoot2 α k, (dnoidalRoot2 α k)⁻¹,
        -(dnoidalRoot2 α k)⁻¹] : List ℝ))
    (hσ : (r = dnoidalRoot1 α k ∨ r = -dnoidalRoot1 α k ∨ r = (dnoidalRoot1 α k)⁻¹ ∨
        r = -(dnoidalRoot1 α k)⁻¹ → σ1 = -1) ∧
      (r = dnoidalRoot2 α k ∨ r = -dnoidalRoot2 α k ∨ r = (dnoidalRoot2 α k)⁻¹ ∨
        r = -(dnoidalRoot2 α k)⁻¹ → σ1 = 1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let ω : ℝ := dnoidalFreq α k
    let F1 : ℝ := conservedF1 U ω 0
    r ≠ 0 ∧ r ^ 2 ≠ 1 ∧ (σ1 = 1 ∨ σ1 = -1) ∧ 0 ≤ F1 ∧
    ((conservedF1 U ω 0 : ℂ)).sqrt = (Real.sqrt F1 : ℂ) ∧
    (canonicalStaticEigenP U ω (r : ℂ) σ1 n ≠ 0 ∨
      canonicalStaticEigenQ U ω (r : ℂ) σ1 n ≠ 0) ∧
    ((ω : ℂ) = 1 / 2 * ((r : ℂ) ^ 2 + (r : ℂ)⁻¹ ^ 2) + (σ1 : ℂ) * (Real.sqrt F1 : ℂ)) ∧
    ((F1 : ℂ) = 2 * (ω : ℂ) * (dnoidalProfile α k n : ℂ) * (dnoidalProfile α k (n - 1) : ℂ) -
      (dnoidalProfile α k n : ℂ) ^ 2 - (dnoidalProfile α k (n - 1) : ℂ) ^ 2 -
      (dnoidalProfile α k n : ℂ) ^ 2 * (dnoidalProfile α k (n - 1) : ℂ) ^ 2) ∧
    (canonicalStaticEigenP U ω (r : ℂ) σ1 n ^ 2 =
      (r : ℂ) * (dnoidalProfile α k n : ℂ) - (r : ℂ)⁻¹ * (dnoidalProfile α k (n - 1) : ℂ)) ∧
    (canonicalStaticEigenQ U ω (r : ℂ) σ1 n ^ 2 =
      (r : ℂ) * (dnoidalProfile α k (n - 1) : ℂ) - (r : ℂ)⁻¹ * (dnoidalProfile α k n : ℂ)) ∧
    (canonicalStaticEigenP U ω (r : ℂ) σ1 n * canonicalStaticEigenQ U ω (r : ℂ) σ1 n =
      (σ1 : ℂ) * (Real.sqrt F1 : ℂ) -
        (dnoidalProfile α k n : ℂ) * (dnoidalProfile α k (n - 1) : ℂ)) := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
  set ω : ℝ := dnoidalFreq α k
  set F1 : ℝ := conservedF1 U ω 0
  obtain ⟨hr, hr1, hσ_val, hω_val, hnondeg⟩ :=
    dnoidalEndpoints_branch_data hk0 hk1 hα0 hαK hr_mem hσ
  have hprof := isStandingWaveProfile_dnoidal hk0 hk1 hα0 hαK
  have hF0 := conservedF0_dnoidal α k 0
  have hF1_nn : 0 ≤ F1 := by
    dsimp only [F1]; rw [conservedF1_dnoidal hk0 hk1 hα0 hαK 0]
    exact mul_nonneg (by nlinarith) (by positivity)
  have hr_sF : ((F1 : ℂ)).sqrt = ((Real.sqrt F1 : ℝ) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.2 hF1_nn), ofReal_re]
  have hspec := (canonicalStaticEigen_spec hprof hF0 (ofReal_ne_zero.2 hr) hσ_val hω_val).2 n
  have hpos_ns := canonicalStaticEigen_normSq_add_pos hprof hF0 (ofReal_ne_zero.2 hr) hσ_val
    hω_val hnondeg n
  have hpq : canonicalStaticEigenP U ω (r : ℂ) σ1 n ≠ 0 ∨
      canonicalStaticEigenQ U ω (r : ℂ) σ1 n ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2, map_zero, add_zero] at hpos_ns; exact lt_irrefl _ hpos_ns
  have hF1_c : (F1 : ℂ) =
      2 * (ω : ℂ) * (dnoidalProfile α k n : ℂ) * (dnoidalProfile α k (n - 1) : ℂ) -
        (dnoidalProfile α k n : ℂ) ^ 2 - (dnoidalProfile α k (n - 1) : ℂ) ^ 2 -
        (dnoidalProfile α k n : ℂ) ^ 2 * (dnoidalProfile α k (n - 1) : ℂ) ^ 2 := by
    dsimp only [F1, ω]
    rw [← conservedF1_eq hprof n 0, coe_conservedF1]
    simp only [normSq_ofReal, conj_ofReal, ← ofReal_mul, ← sq]
    push_cast; ring
  rw [hr_sF] at hω_val
  refine ⟨hr, hr1, hσ_val, hF1_nn, hr_sF, hpq, hω_val, hF1_c, hspec.1, ?_, ?_⟩
  · simpa only [conj_ofReal] using hspec.2.1
  · have h := hspec.2.2; rw [hr_sF] at h
    simp only [conj_ofReal] at h; linear_combination h

/-- Temporal $\theta$-derivative in the dnoidal case: for all eight dnoidal band-endpoint roots
$\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}$, the canonical
static separated Lax eigenfunction yields $\dot{\theta}_n = i$ (`thetaTimeDeriv = I`) at every
lattice site $n \in \mathbb{Z}$. -/
theorem thetaTimeDeriv_eq_I_dnoidal_all {α k r : ℝ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hαK : α < legendreK k)
    (hr_mem : r ∈ ([dnoidalRoot1 α k, -dnoidalRoot1 α k, (dnoidalRoot1 α k)⁻¹,
        -(dnoidalRoot1 α k)⁻¹,
      dnoidalRoot2 α k, -dnoidalRoot2 α k, (dnoidalRoot2 α k)⁻¹,
        -(dnoidalRoot2 α k)⁻¹] : List ℝ))
    (hσ : (r = dnoidalRoot1 α k ∨ r = -dnoidalRoot1 α k ∨ r = (dnoidalRoot1 α k)⁻¹ ∨
        r = -(dnoidalRoot1 α k)⁻¹ → σ1 = -1) ∧
      (r = dnoidalRoot2 α k ∨ r = -dnoidalRoot2 α k ∨ r = (dnoidalRoot2 α k)⁻¹ ∨
        r = -(dnoidalRoot2 α k)⁻¹ → σ1 = 1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let ω : ℝ := dnoidalFreq α k
    thetaTimeDeriv (U n) (U (n - 1)) (r : ℂ)
      (canonicalStaticEigenP U ω (r : ℂ) σ1 n)
      (canonicalStaticEigenQ U ω (r : ℂ) σ1 n) = I := by
  obtain ⟨hr, _, hσ_val, hF1_nn, _, hpq, hω_val, hF1_c, hp2, hq2, hpq_eq⟩ :=
    dnoidal_sq_eigen_setup hk0 hk1 hα0 hαK hr_mem hσ n
  exact thetaTimeDeriv_eq_I_of_real_sq_eigen hr hpq hσ_val hF1_nn hω_val hF1_c hp2 hq2 hpq_eq

/-- Spatial $\theta$-difference step in the dnoidal case: for all eight dnoidal band-endpoint
roots $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \lambda_2, \pm \lambda_2^{-1}\}$, the spatial
step reduces to the closed-form real rational expression with strictly positive denominator. -/
theorem thetaSpatialStep_dnoidal_all {α k r : ℝ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hαK : α < legendreK k)
    (hr_mem : r ∈ ([dnoidalRoot1 α k, -dnoidalRoot1 α k, (dnoidalRoot1 α k)⁻¹,
        -(dnoidalRoot1 α k)⁻¹,
      dnoidalRoot2 α k, -dnoidalRoot2 α k, (dnoidalRoot2 α k)⁻¹,
        -(dnoidalRoot2 α k)⁻¹] : List ℝ))
    (hσ : (r = dnoidalRoot1 α k ∨ r = -dnoidalRoot1 α k ∨ r = (dnoidalRoot1 α k)⁻¹ ∨
        r = -(dnoidalRoot1 α k)⁻¹ → σ1 = -1) ∧
      (r = dnoidalRoot2 α k ∨ r = -dnoidalRoot2 α k ∨ r = (dnoidalRoot2 α k)⁻¹ ∨
        r = -(dnoidalRoot2 α k)⁻¹ → σ1 = 1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
    let ω : ℝ := dnoidalFreq α k
    let F1 : ℝ := conservedF1 U ω 0
    0 < F1 + 2 * (1 + ω) * normSq (U n) + normSq (U n) ^ 2 ∧
    thetaSpatialStep (U n) (r : ℂ)
        (canonicalStaticEigenP U ω (r : ℂ) σ1 n)
        (canonicalStaticEigenQ U ω (r : ℂ) σ1 n) =
      (((r : ℂ) + (r : ℂ)⁻¹) * ((normSq (U n) : ℂ) - (σ1 : ℂ) * ((F1 : ℂ)).sqrt)) /
        (((r : ℂ) - (r : ℂ)⁻¹) *
          ((F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (normSq (U n) : ℂ) + (normSq (U n) : ℂ) ^ 2)) ∧
    (thetaSpatialStep (U n) (r : ℂ)
        (canonicalStaticEigenP U ω (r : ℂ) σ1 n)
        (canonicalStaticEigenQ U ω (r : ℂ) σ1 n)).im = 0 := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (dnoidalProfile α k m : ℂ)
  set ω : ℝ := dnoidalFreq α k
  set F1 : ℝ := conservedF1 U ω 0
  obtain ⟨hr, hr1, hσ_val, hF1_nn, hr_sF, hpq, hω_val, hF1_c, hp2, hq2, hpq_eq⟩ :=
    dnoidal_sq_eigen_setup hk0 hk1 hα0 hαK hr_mem hσ n
  have hω_pos : 0 < ω := by
    obtain ⟨_, _, hcn0, _, _, _⟩ := jacobiElliptic_bounds_Ioo_legendreK hk0 hk1 hα0 hαK
    have hdn_pos : 0 < jacobiDn k α := jacobiDn_pos (by nlinarith) α
    dsimp only [ω]; rw [dnoidalFreq_def]; positivity
  have hUn_pos : 0 < dnoidalProfile α k n := dnoidalProfile_pos hk0 hk1 hα0 hαK n
  have hden_pos : 0 < F1 + 2 * (1 + ω) * normSq (U n) + normSq (U n) ^ 2 := by
    have hns : normSq (U n) = dnoidalProfile α k n ^ 2 := by simp [U, normSq_ofReal, sq]
    rw [hns]
    have hu2 : 0 < dnoidalProfile α k n ^ 2 := sq_pos_of_pos hUn_pos
    nlinarith [sq_nonneg (dnoidalProfile α k n ^ 2)]
  have hden_c_ne : (F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (dnoidalProfile α k n : ℂ) ^ 2 +
      (dnoidalProfile α k n : ℂ) ^ 4 ≠ 0 := by
    have hcast : ((F1 + 2 * (1 + ω) * normSq (U n) + normSq (U n) ^ 2 : ℝ) : ℂ) =
        (F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (dnoidalProfile α k n : ℂ) ^ 2 +
          (dnoidalProfile α k n : ℂ) ^ 4 := by
      simp only [U, normSq_ofReal, ← sq]; push_cast; ring
    rw [← hcast]
    exact ofReal_ne_zero.2 hden_pos.ne'
  have hstep := thetaSpatialStep_eq_dnoidal_of_real_sq_eigen hr hr1 hpq hσ_val hF1_nn hden_c_ne
    hω_val hF1_c hp2 hq2 hpq_eq
  rw [hr_sF]
  refine ⟨hden_pos, hstep, ?_⟩
  rw [hstep]
  have hreal_rhs :
      (((r : ℂ) + (r : ℂ)⁻¹) * ((normSq (U n) : ℂ) - (σ1 : ℂ) * (Real.sqrt F1 : ℂ))) /
        (((r : ℂ) - (r : ℂ)⁻¹) *
          ((F1 : ℂ) + 2 * (1 + (ω : ℂ)) * (normSq (U n) : ℂ) + (normSq (U n) : ℂ) ^ 2)) =
      ((((r + r⁻¹) * (normSq (U n) - (σ1 : ℝ) * Real.sqrt F1)) /
        ((r - r⁻¹) * (F1 + 2 * (1 + ω) * normSq (U n) + normSq (U n) ^ 2)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_rhs, ofReal_im]

/-! ### Simplified spatial and temporal $\theta$-equations: cnoidal case -/

/-- Auxiliary denominator $\Gamma_n$ for the cnoidal spatial $\theta$-difference step. -/
noncomputable def thetaGamma (u um1 lam1 : ℂ) (F1 : ℝ) : ℂ :=
  (normSq u : ℂ) * ((normSq lam1 : ℂ) ^ 2 + (normSq lam1 : ℂ)⁻¹ ^ 2 +
      2 * (normSq um1 : ℂ) - 2 * (normSq u : ℂ)) +
    2 * (normSq um1 : ℂ) +
    ((normSq lam1 : ℂ) + (normSq lam1 : ℂ)⁻¹) *
      ((normSq u : ℂ) ^ 2 - (F1 : ℂ) -
        starRingEnd ℂ lam1 * lam1⁻¹ * starRingEnd ℂ u * um1 -
        lam1 * (starRingEnd ℂ lam1)⁻¹ * u * starRingEnd ℂ um1)

theorem thetaGamma_def (u um1 lam1 : ℂ) (F1 : ℝ) :
    thetaGamma u um1 lam1 F1 =
      (normSq u : ℂ) * ((normSq lam1 : ℂ) ^ 2 + (normSq lam1 : ℂ)⁻¹ ^ 2 +
          2 * (normSq um1 : ℂ) - 2 * (normSq u : ℂ)) +
        2 * (normSq um1 : ℂ) +
        ((normSq lam1 : ℂ) + (normSq lam1 : ℂ)⁻¹) *
          ((normSq u : ℂ) ^ 2 - (F1 : ℂ) -
            starRingEnd ℂ lam1 * lam1⁻¹ * starRingEnd ℂ u * um1 -
            lam1 * (starRingEnd ℂ lam1)⁻¹ * u * starRingEnd ℂ um1) := by
  rfl

private theorem imag_sq_conj_relations {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ} {F1 : ℝ}
    {u um1 : ℝ} {p q : ℂ} (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_np : F1 ≤ 0)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt)
    (hp2 : p ^ 2 = lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * ((F1 : ℂ)).sqrt - (u : ℂ) * (um1 : ℂ)) :
    starRingEnd ℂ ((F1 : ℂ)).sqrt = -((F1 : ℂ)).sqrt ∧
    ((ω : ℂ) = 1 / 2 * (starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) -
      (σ1 : ℂ) * ((F1 : ℂ)).sqrt) ∧
    (starRingEnd ℂ p ^ 2 =
      starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) ∧
    (starRingEnd ℂ q ^ 2 =
      starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ)) ∧
    (starRingEnd ℂ p * starRingEnd ℂ q =
      -((σ1 : ℂ) * ((F1 : ℂ)).sqrt) - (u : ℂ) * (um1 : ℂ)) ∧
    ((σ1 : ℂ) * ((F1 : ℂ)).sqrt) ^ 2 = (F1 : ℂ) := by
  have hsF1_conj : starRingEnd ℂ ((F1 : ℂ)).sqrt = -((F1 : ℂ)).sqrt := by
    have hnn : (0 : ℂ) ≤ ((-F1 : ℝ) : ℂ) := Complex.zero_le_real.2 (neg_nonneg.2 hF1_np)
    have hsq_val : ((F1 : ℂ)).sqrt = I * ((Real.sqrt (-F1) : ℝ) : ℂ) := by
      rw [show (F1 : ℂ) = -((-F1 : ℝ) : ℂ) by push_cast; ring,
        Complex.sqrt_neg_of_nonneg hnn, Complex.sqrt_of_nonneg hnn, ofReal_re]
    rw [hsq_val, map_mul, conj_I, conj_ofReal]; ring
  have hω_conj : (ω : ℂ) = 1 / 2 * (starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) -
      (σ1 : ℂ) * ((F1 : ℂ)).sqrt := by
    have hc := congrArg (starRingEnd ℂ) hω
    simp only [conj_ofReal, map_add, map_mul, map_div₀, map_one, map_ofNat, map_pow, map_inv₀,
      map_intCast, hsF1_conj] at hc
    linear_combination hc
  have hconj_p2 : starRingEnd ℂ p ^ 2 =
      starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hp2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_q2 : starRingEnd ℂ q ^ 2 =
      starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hq2
    simpa only [map_pow, map_sub, map_mul, map_inv₀, conj_ofReal] using hc
  have hconj_pq : starRingEnd ℂ p * starRingEnd ℂ q =
      -((σ1 : ℂ) * ((F1 : ℂ)).sqrt) - (u : ℂ) * (um1 : ℂ) := by
    have hc := congrArg (starRingEnd ℂ) hpq_eq
    simp only [map_mul, map_sub, map_intCast, conj_ofReal, hsF1_conj] at hc
    linear_combination hc
  have hσ2 : (σ1 : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsF1_sq : ((σ1 : ℂ) * ((F1 : ℂ)).sqrt) ^ 2 = (F1 : ℂ) := by
    rw [mul_pow, hσ2, one_mul, Complex.sq_sqrt]
  exact ⟨hsF1_conj, hω_conj, hconj_p2, hconj_q2, hconj_pq, hsF1_sq⟩

private theorem thetaTimeDeriv_eq_I_of_imag_sq_eigen {u um1 : ℝ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    {F1 : ℝ} {p q : ℂ} (hlam : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_np : F1 ≤ 0)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt)
    (hF1_eq : (F1 : ℂ) = 2 * (ω : ℂ) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)
    (hp2 : p ^ 2 = lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * ((F1 : ℂ)).sqrt - (u : ℂ) * (um1 : ℂ)) :
    thetaTimeDeriv (u : ℂ) (um1 : ℂ) lam1 p q = I := by
  have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hD_ne : (normSq p : ℂ) + (normSq q : ℂ) ≠ 0 := normSq_add_ne_zero_of_pos_or hpq
  have hnl : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := (mul_conj lam1).symm
  have hnl_ne : (normSq lam1 : ℂ) ≠ 0 := by exact_mod_cast (normSq_pos.2 hlam).ne'
  obtain ⟨_, hω_conj, hconj_p2, hconj_q2, hconj_pq, hsF1_sq⟩ :=
    imag_sq_conj_relations hσ hF1_np hω hp2 hq2 hpq_eq
  set S : ℂ :=
    -(1 / 4 : ℂ) * (lam1 ^ 2 + lam1⁻¹ ^ 2 - starRingEnd ℂ lam1 ^ 2 - (starRingEnd ℂ lam1)⁻¹ ^ 2)
  set F1_expr : ℂ :=
    1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) *
      (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2
  have hsF_lin : (σ1 : ℂ) * ((F1 : ℂ)).sqrt = S := by
    dsimp only [S]
    linear_combination -(1 / 2 : ℂ) * hω + (1 / 2 : ℂ) * hω_conj
  have hω_lin : 2 * (ω : ℂ) =
      1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) := by
    linear_combination hω + hω_conj
  have hF1_sub : (F1 : ℂ) = F1_expr := by
    dsimp only [F1_expr]
    rw [hF1_eq, hω_lin]
  have hF1_sq_id : F1_expr = S ^ 2 := by
    rw [← hF1_sub, ← hsF_lin, hsF1_sq]
  have hsig_eq : ((normSq lam1 : ℂ) - 1) * thetaSigma (u : ℂ) (um1 : ℂ) lam1 p q =
      (normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2 := by
    rw [thetaSigma_def, mul_assoc _ (starRingEnd ℂ p) (starRingEnd ℂ q), normSq_add_sq_factor,
      hp2, hq2, hpq_eq, hconj_p2, hconj_q2, hconj_pq, hnl]
    simp only [conj_ofReal]
    rw [hsF_lin]
    apply sub_eq_zero.1
    calc (lam1 * starRingEnd ℂ lam1 - 1) *
            ((lam1 * (u : ℂ) + starRingEnd ℂ lam1 * (um1 : ℂ)) *
                (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) +
              (starRingEnd ℂ lam1 * (u : ℂ) + lam1 * (um1 : ℂ)) *
                (starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ)) -
              (1 + (lam1 * starRingEnd ℂ lam1)⁻¹) * (lam1 ^ 2 - starRingEnd ℂ lam1 ^ 2) *
                (-S - (u : ℂ) * (um1 : ℂ))) -
          lam1 * starRingEnd ℂ lam1 *
            ((lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ)) *
                (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) +
              (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
                (starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ)) +
              2 * (S - (u : ℂ) * (um1 : ℂ)) * (-S - (u : ℂ) * (um1 : ℂ)))
        = 2 * lam1 * starRingEnd ℂ lam1 * (F1_expr - S ^ 2) := by
          dsimp only [S, F1_expr]; field_simp [hlam, hcl]; ring
      _ = 0 := by rw [hF1_sq_id, sub_self, mul_zero]
  rw [thetaTimeDeriv_def, div_eq_iff (mul_ne_zero hnl_ne (pow_ne_zero 2 hD_ne))]
  calc I * ((normSq lam1 : ℂ) - 1) * thetaSigma (u : ℂ) (um1 : ℂ) lam1 p q
      = I * (((normSq lam1 : ℂ) - 1) * thetaSigma (u : ℂ) (um1 : ℂ) lam1 p q) := by ring
    _ = I * ((normSq lam1 : ℂ) * ((normSq p : ℂ) + (normSq q : ℂ)) ^ 2) := by rw [hsig_eq]

private theorem normSq_add_mul_thetaDelta_eq_cnoidal {u um1 : ℝ} {ω : ℝ} {lam1 : ℂ} {σ1 : ℤ}
    {F1 : ℝ} {p q : ℂ} (hlam : lam1 ≠ 0) (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_np : F1 ≤ 0)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt)
    (hF1_eq : (F1 : ℂ) = 2 * (ω : ℂ) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)
    (hp2 : p ^ 2 = lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * ((F1 : ℂ)).sqrt - (u : ℂ) * (um1 : ℂ)) :
    ((normSq p : ℂ) + (normSq q : ℂ)) * thetaDelta (u : ℂ) lam1 p q =
      (normSq lam1 : ℂ) * thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 := by
  have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hnl : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := (mul_conj lam1).symm
  have hns_u : (normSq (u : ℂ) : ℂ) = (u : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  have hns_um1 : (normSq (um1 : ℂ) : ℂ) = (um1 : ℂ) ^ 2 := by rw [normSq_ofReal, ofReal_mul, sq]
  obtain ⟨_, hω_conj, hconj_p2, hconj_q2, hconj_pq, hsF1_sq⟩ :=
    imag_sq_conj_relations hσ hF1_np hω hp2 hq2 hpq_eq
  set S : ℂ :=
    -(1 / 4 : ℂ) * (lam1 ^ 2 + lam1⁻¹ ^ 2 - starRingEnd ℂ lam1 ^ 2 - (starRingEnd ℂ lam1)⁻¹ ^ 2)
  set F1_expr : ℂ :=
    1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) *
      (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2
  have hω_lin : 2 * (ω : ℂ) =
      1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2 + starRingEnd ℂ lam1 ^ 2 + (starRingEnd ℂ lam1)⁻¹ ^ 2) := by
    linear_combination hω + hω_conj
  have hsF_lin : (σ1 : ℂ) * ((F1 : ℂ)).sqrt = S := by
    dsimp only [S]
    linear_combination -(1 / 2 : ℂ) * hω + (1 / 2 : ℂ) * hω_conj
  have hF1_sub : (F1 : ℂ) = F1_expr := by
    dsimp only [F1_expr]
    rw [hF1_eq, hω_lin]
  have hF1_sq_id : F1_expr = S ^ 2 := by
    rw [← hF1_sub, ← hsF_lin, hsF1_sq]
  rw [normSq_add_mul_thetaDelta_factor, thetaGamma_def, hp2, hq2, hpq_eq, hconj_p2, hconj_q2,
    hconj_pq, hnl, hns_u, hns_um1]
  simp only [conj_ofReal]
  rw [hsF_lin, hF1_sub]
  apply sub_eq_zero.1
  calc (((lam1 * starRingEnd ℂ lam1) ^ 2 + lam1 * starRingEnd ℂ lam1 * (u : ℂ) ^ 2) *
          ((lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ)) *
            (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ))) +
        (1 + lam1 * starRingEnd ℂ lam1 * (u : ℂ) ^ 2) *
          ((lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) *
            (starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ))) +
        (((lam1 * starRingEnd ℂ lam1) ^ 2 + lam1 * starRingEnd ℂ lam1 * (u : ℂ) ^ 2) +
          (1 + lam1 * starRingEnd ℂ lam1 * (u : ℂ) ^ 2)) *
          ((S - (u : ℂ) * (um1 : ℂ)) * (-S - (u : ℂ) * (um1 : ℂ))) +
        (lam1 * starRingEnd ℂ lam1 - 1) * (starRingEnd ℂ lam1 * (u : ℂ)) *
          ((S - (u : ℂ) * (um1 : ℂ)) *
              (starRingEnd ℂ lam1 * (u : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (um1 : ℂ)) +
            (lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ)) * (-S - (u : ℂ) * (um1 : ℂ))) +
        (lam1 * starRingEnd ℂ lam1 - 1) * (lam1 * (u : ℂ)) *
          ((lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ)) * (-S - (u : ℂ) * (um1 : ℂ)) +
            (S - (u : ℂ) * (um1 : ℂ)) *
              (starRingEnd ℂ lam1 * (um1 : ℂ) - (starRingEnd ℂ lam1)⁻¹ * (u : ℂ)))) -
      lam1 * starRingEnd ℂ lam1 *
        ((u : ℂ) ^ 2 * ((lam1 * starRingEnd ℂ lam1) ^ 2 + (lam1 * starRingEnd ℂ lam1)⁻¹ ^ 2 +
            2 * (um1 : ℂ) ^ 2 - 2 * (u : ℂ) ^ 2) +
          2 * (um1 : ℂ) ^ 2 +
          (lam1 * starRingEnd ℂ lam1 + (lam1 * starRingEnd ℂ lam1)⁻¹) *
            (((u : ℂ) ^ 2) ^ 2 - F1_expr -
              starRingEnd ℂ lam1 * lam1⁻¹ * (u : ℂ) * (um1 : ℂ) -
              lam1 * (starRingEnd ℂ lam1)⁻¹ * (u : ℂ) * (um1 : ℂ)))
      = (lam1 ^ 2 * starRingEnd ℂ lam1 ^ 2 - 2 * lam1 * starRingEnd ℂ lam1 * (u : ℂ) ^ 2 + 1) *
          (F1_expr - S ^ 2) := by
        dsimp only [S, F1_expr]; field_simp [hlam, hcl]; ring
    _ = 0 := by rw [hF1_sq_id, sub_self, mul_zero]

private theorem thetaSpatialStep_eq_cnoidal_of_imag_sq_eigen {u um1 : ℝ} {ω : ℝ} {lam1 : ℂ}
    {σ1 : ℤ} {F1 : ℝ} {p q : ℂ} (hlam : lam1 ≠ 0) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hσ : σ1 = 1 ∨ σ1 = -1) (hF1_np : F1 ≤ 0)
    (hω : (ω : ℂ) = 1 / 2 * (lam1 ^ 2 + lam1⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt)
    (hF1_eq : (F1 : ℂ) = 2 * (ω : ℂ) * (u : ℂ) * (um1 : ℂ) -
      (u : ℂ) ^ 2 - (um1 : ℂ) ^ 2 - (u : ℂ) ^ 2 * (um1 : ℂ) ^ 2)
    (hp2 : p ^ 2 = lam1 * (u : ℂ) - lam1⁻¹ * (um1 : ℂ))
    (hq2 : q ^ 2 = lam1 * (um1 : ℂ) - lam1⁻¹ * (u : ℂ))
    (hpq_eq : p * q = (σ1 : ℂ) * ((F1 : ℂ)).sqrt - (u : ℂ) * (um1 : ℂ)) :
    0 < (thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1).re ∧
    thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 ≠ 0 ∧
    thetaSpatialStep (u : ℂ) lam1 p q =
      (((normSq lam1 : ℂ) - 1) * (starRingEnd ℂ lam1 * lam1⁻¹ + (starRingEnd ℂ lam1)⁻¹ ^ 2) *
          (normSq (u : ℂ) : ℂ) +
        (σ1 : ℂ) * ((F1 : ℂ)).sqrt * ((normSq lam1 : ℂ) - (normSq lam1 : ℂ)⁻¹)) /
        thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 := by
  have hcl : starRingEnd ℂ lam1 ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hlam
  have hnl : (normSq lam1 : ℂ) = lam1 * starRingEnd ℂ lam1 := (mul_conj lam1).symm
  have hnl_pos : 0 < normSq lam1 := normSq_pos.2 hlam
  have hnl_ne : (normSq lam1 : ℂ) ≠ 0 := by exact_mod_cast hnl_pos.ne'
  have hD_pos : 0 < normSq p + normSq q := by
    rcases hpq with hp | hq
    · linarith [normSq_pos.2 hp, normSq_nonneg q]
    · linarith [normSq_nonneg p, normSq_pos.2 hq]
  have hden_eq := normSq_add_mul_thetaDelta_eq_cnoidal hlam hσ hF1_np hω hF1_eq hp2 hq2 hpq_eq
  have hDel_re_pos : 0 < (thetaDelta (u : ℂ) lam1 p q).re := thetaDelta_re_pos hlam hpq
  have hGam_re_pos : 0 < (thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1).re := by
    have hmul : (((normSq p + normSq q) / normSq lam1 : ℝ) : ℂ) * thetaDelta (u : ℂ) lam1 p q =
        thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 := by
      have h1 : (((normSq p + normSq q : ℝ) : ℂ)) * thetaDelta (u : ℂ) lam1 p q =
          (normSq lam1 : ℂ) * thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 := by
        push_cast; exact hden_eq
      rw [ofReal_div, div_mul_eq_mul_div, h1, mul_div_cancel_left₀ _ hnl_ne]
    rw [← hmul, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    exact mul_pos (div_pos hD_pos hnl_pos) hDel_re_pos
  have hGam_ne : thetaGamma (u : ℂ) (um1 : ℂ) lam1 F1 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_re] at hGam_re_pos; exact lt_irrefl 0 hGam_re_pos
  refine ⟨hGam_re_pos, hGam_ne, ?_⟩
  obtain ⟨_, hω_conj, hconj_p2, hconj_q2, hconj_pq, _⟩ :=
    imag_sq_conj_relations hσ hF1_np hω hp2 hq2 hpq_eq
  have hsF_lin : (σ1 : ℂ) * ((F1 : ℂ)).sqrt =
      -(1 / 4 : ℂ) * (lam1 ^ 2 + lam1⁻¹ ^ 2 - starRingEnd ℂ lam1 ^ 2 -
        (starRingEnd ℂ lam1)⁻¹ ^ 2) := by
    linear_combination -(1 / 2 : ℂ) * hω + (1 / 2 : ℂ) * hω_conj
  have hnum_eq :
      ((normSq lam1 : ℂ) - 1) *
          (starRingEnd ℂ lam1 * (u : ℂ) * starRingEnd ℂ p ^ 2 -
            lam1 * starRingEnd ℂ (u : ℂ) * starRingEnd ℂ q ^ 2 -
            (1 + (normSq lam1 : ℂ)) * starRingEnd ℂ p * starRingEnd ℂ q) =
        (normSq lam1 : ℂ) *
          (((normSq lam1 : ℂ) - 1) *
              (starRingEnd ℂ lam1 * lam1⁻¹ + (starRingEnd ℂ lam1)⁻¹ ^ 2) * (normSq (u : ℂ) : ℂ) +
            (σ1 : ℂ) * ((F1 : ℂ)).sqrt * ((normSq lam1 : ℂ) - (normSq lam1 : ℂ)⁻¹)) := by
    rw [mul_assoc _ (starRingEnd ℂ p) (starRingEnd ℂ q), hconj_p2, hconj_q2, hconj_pq, hnl,
      normSq_ofReal, ofReal_mul, ← sq]
    simp only [conj_ofReal]
    rw [hsF_lin]
    field_simp [hlam, hcl]
    ring
  rw [thetaSpatialStep_def, hnum_eq, hden_eq, mul_div_mul_left _ _ hnl_ne]

private theorem cnoidal_sq_eigen_setup {α k : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hα2K : α < 2 * legendreK k)
    (hlam_mem : lam ∈ ([cnoidalRoot α k, -cnoidalRoot α k, (cnoidalRoot α k)⁻¹,
        -(cnoidalRoot α k)⁻¹,
      starRingEnd ℂ (cnoidalRoot α k), -starRingEnd ℂ (cnoidalRoot α k),
      (starRingEnd ℂ (cnoidalRoot α k))⁻¹, -(starRingEnd ℂ (cnoidalRoot α k))⁻¹] : List ℂ))
    (hσ : (lam = cnoidalRoot α k ∨ lam = -cnoidalRoot α k ∨ lam = (cnoidalRoot α k)⁻¹ ∨
        lam = -(cnoidalRoot α k)⁻¹ → σ1 = 1) ∧
      (lam = starRingEnd ℂ (cnoidalRoot α k) ∨ lam = -starRingEnd ℂ (cnoidalRoot α k) ∨
        lam = (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ∨
        lam = -(starRingEnd ℂ (cnoidalRoot α k))⁻¹ → σ1 = -1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    let F1 : ℝ := conservedF1 U ω 0
    lam ≠ 0 ∧ (σ1 = 1 ∨ σ1 = -1) ∧ F1 ≤ 0 ∧
    (canonicalStaticEigenP U ω lam σ1 n ≠ 0 ∨
      canonicalStaticEigenQ U ω lam σ1 n ≠ 0) ∧
    ((ω : ℂ) = 1 / 2 * (lam ^ 2 + lam⁻¹ ^ 2) + (σ1 : ℂ) * ((F1 : ℂ)).sqrt) ∧
    ((F1 : ℂ) = 2 * (ω : ℂ) * (cnoidalProfile α k n : ℂ) * (cnoidalProfile α k (n - 1) : ℂ) -
      (cnoidalProfile α k n : ℂ) ^ 2 - (cnoidalProfile α k (n - 1) : ℂ) ^ 2 -
      (cnoidalProfile α k n : ℂ) ^ 2 * (cnoidalProfile α k (n - 1) : ℂ) ^ 2) ∧
    (canonicalStaticEigenP U ω lam σ1 n ^ 2 =
      lam * (cnoidalProfile α k n : ℂ) - lam⁻¹ * (cnoidalProfile α k (n - 1) : ℂ)) ∧
    (canonicalStaticEigenQ U ω lam σ1 n ^ 2 =
      lam * (cnoidalProfile α k (n - 1) : ℂ) - lam⁻¹ * (cnoidalProfile α k n : ℂ)) ∧
    (canonicalStaticEigenP U ω lam σ1 n * canonicalStaticEigenQ U ω lam σ1 n =
      (σ1 : ℂ) * ((F1 : ℂ)).sqrt -
        (cnoidalProfile α k n : ℂ) * (cnoidalProfile α k (n - 1) : ℂ)) := by
  dsimp only
  set U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
  set ω : ℝ := cnoidalFreq α k
  set F1 : ℝ := conservedF1 U ω 0
  obtain ⟨hlam_ne, _, hσ_val, hω_val, hnondeg⟩ :=
    cnoidalEndpoints_branch_data hk0 hk1 hα0 hα2K hlam_mem hσ
  have hprof := isStandingWaveProfile_cnoidal hk1 hk0.le hα0 hα2K
  have hF0 := conservedF0_cnoidal α k 0
  have hF1_np : F1 ≤ 0 := by
    dsimp only [F1]; rw [conservedF1_cnoidal hk1 hk0.le hα0 hα2K 0]
    have h1mk2 : 0 ≤ 1 - k ^ 2 := by nlinarith
    have h1 : 0 ≤ k ^ 2 * (1 - k ^ 2) * (jacobiSn k α / jacobiDn k α) ^ 4 := by positivity
    linarith
  have hspec := (canonicalStaticEigen_spec hprof hF0 hlam_ne hσ_val hω_val).2 n
  have hpos_ns := canonicalStaticEigen_normSq_add_pos hprof hF0 hlam_ne hσ_val hω_val hnondeg n
  have hpq : canonicalStaticEigenP U ω lam σ1 n ≠ 0 ∨
      canonicalStaticEigenQ U ω lam σ1 n ≠ 0 := by
    by_contra h; push Not at h
    rw [h.1, h.2, map_zero, add_zero] at hpos_ns; exact lt_irrefl _ hpos_ns
  have hF1_c : (F1 : ℂ) =
      2 * (ω : ℂ) * (cnoidalProfile α k n : ℂ) * (cnoidalProfile α k (n - 1) : ℂ) -
        (cnoidalProfile α k n : ℂ) ^ 2 - (cnoidalProfile α k (n - 1) : ℂ) ^ 2 -
        (cnoidalProfile α k n : ℂ) ^ 2 * (cnoidalProfile α k (n - 1) : ℂ) ^ 2 := by
    dsimp only [F1, ω]
    rw [← conservedF1_eq hprof n 0, coe_conservedF1]
    simp only [normSq_ofReal, conj_ofReal, ← ofReal_mul, ← sq]
    push_cast; ring
  refine ⟨hlam_ne, hσ_val, hF1_np, hpq, hω_val, hF1_c, hspec.1, ?_, ?_⟩
  · simpa only [conj_ofReal] using hspec.2.1
  · have h := hspec.2.2; simp only [conj_ofReal] at h; linear_combination h

/-- Lemma `\ref{lem-clear-expressions}` (time derivative, cnoidal case): for all eight cnoidal
band-endpoint roots $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1,
\pm \bar{\lambda}_1^{-1}\}$, the canonical static separated Lax eigenfunction yields
$\dot{\theta}_n = i$ (`thetaTimeDeriv = I`) at every lattice site $n \in \mathbb{Z}$. -/
theorem thetaTimeDeriv_eq_I_cnoidal_all {α k : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hα2K : α < 2 * legendreK k)
    (hlam_mem : lam ∈ ([cnoidalRoot α k, -cnoidalRoot α k, (cnoidalRoot α k)⁻¹,
        -(cnoidalRoot α k)⁻¹,
      starRingEnd ℂ (cnoidalRoot α k), -starRingEnd ℂ (cnoidalRoot α k),
      (starRingEnd ℂ (cnoidalRoot α k))⁻¹, -(starRingEnd ℂ (cnoidalRoot α k))⁻¹] : List ℂ))
    (hσ : (lam = cnoidalRoot α k ∨ lam = -cnoidalRoot α k ∨ lam = (cnoidalRoot α k)⁻¹ ∨
        lam = -(cnoidalRoot α k)⁻¹ → σ1 = 1) ∧
      (lam = starRingEnd ℂ (cnoidalRoot α k) ∨ lam = -starRingEnd ℂ (cnoidalRoot α k) ∨
        lam = (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ∨
        lam = -(starRingEnd ℂ (cnoidalRoot α k))⁻¹ → σ1 = -1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    thetaTimeDeriv (U n) (U (n - 1)) lam
      (canonicalStaticEigenP U ω lam σ1 n)
      (canonicalStaticEigenQ U ω lam σ1 n) = I := by
  obtain ⟨hlam_ne, hσ_val, hF1_np, hpq, hω_val, hF1_c, hp2, hq2, hpq_eq⟩ :=
    cnoidal_sq_eigen_setup hk0 hk1 hα0 hα2K hlam_mem hσ n
  exact thetaTimeDeriv_eq_I_of_imag_sq_eigen hlam_ne hpq hσ_val hF1_np hω_val hF1_c
    hp2 hq2 hpq_eq

/-- Positivity of $\mathrm{Re}(\Gamma_n)$ and nonvanishing of $\Gamma_n$ for all eight cnoidal
band-endpoint roots. -/
theorem thetaGamma_re_pos_cnoidal {α k : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hα2K : α < 2 * legendreK k)
    (hlam_mem : lam ∈ ([cnoidalRoot α k, -cnoidalRoot α k, (cnoidalRoot α k)⁻¹,
        -(cnoidalRoot α k)⁻¹,
      starRingEnd ℂ (cnoidalRoot α k), -starRingEnd ℂ (cnoidalRoot α k),
      (starRingEnd ℂ (cnoidalRoot α k))⁻¹, -(starRingEnd ℂ (cnoidalRoot α k))⁻¹] : List ℂ))
    (hσ : (lam = cnoidalRoot α k ∨ lam = -cnoidalRoot α k ∨ lam = (cnoidalRoot α k)⁻¹ ∨
        lam = -(cnoidalRoot α k)⁻¹ → σ1 = 1) ∧
      (lam = starRingEnd ℂ (cnoidalRoot α k) ∨ lam = -starRingEnd ℂ (cnoidalRoot α k) ∨
        lam = (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ∨
        lam = -(starRingEnd ℂ (cnoidalRoot α k))⁻¹ → σ1 = -1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    0 < (thetaGamma (U n) (U (n - 1)) lam (conservedF1 U ω 0)).re ∧
      thetaGamma (U n) (U (n - 1)) lam (conservedF1 U ω 0) ≠ 0 := by
  obtain ⟨hlam_ne, hσ_val, hF1_np, hpq, hω_val, hF1_c, hp2, hq2, hpq_eq⟩ :=
    cnoidal_sq_eigen_setup hk0 hk1 hα0 hα2K hlam_mem hσ n
  have hres := thetaSpatialStep_eq_cnoidal_of_imag_sq_eigen hlam_ne hpq hσ_val hF1_np hω_val
    hF1_c hp2 hq2 hpq_eq
  exact ⟨hres.1, hres.2.1⟩

/-- Lemma `\ref{lem-clear-expressions}` (spatial step `\eqref{theta-2-7}`, cnoidal case): for all
eight cnoidal band-endpoint roots $\{\pm \lambda_1, \pm \lambda_1^{-1}, \pm \bar{\lambda}_1,
\pm \bar{\lambda}_1^{-1}\}$, the spatial difference step satisfies `\eqref{theta-2-7}` (with
$\sigma_1 = +1$ for $\{\pm \lambda_1, \pm \lambda_1^{-1}\}$ matching `ALwaves.tex`
`\eqref{theta-2-7}` verbatim, and $\sigma_1 = -1$ for the conjugate quartet). -/
theorem thetaSpatialStep_cnoidal_all {α k : ℝ} {lam : ℂ} {σ1 : ℤ}
    (hk0 : 0 < k) (hk1 : k < 1) (hα0 : 0 < α) (hα2K : α < 2 * legendreK k)
    (hlam_mem : lam ∈ ([cnoidalRoot α k, -cnoidalRoot α k, (cnoidalRoot α k)⁻¹,
        -(cnoidalRoot α k)⁻¹,
      starRingEnd ℂ (cnoidalRoot α k), -starRingEnd ℂ (cnoidalRoot α k),
      (starRingEnd ℂ (cnoidalRoot α k))⁻¹, -(starRingEnd ℂ (cnoidalRoot α k))⁻¹] : List ℂ))
    (hσ : (lam = cnoidalRoot α k ∨ lam = -cnoidalRoot α k ∨ lam = (cnoidalRoot α k)⁻¹ ∨
        lam = -(cnoidalRoot α k)⁻¹ → σ1 = 1) ∧
      (lam = starRingEnd ℂ (cnoidalRoot α k) ∨ lam = -starRingEnd ℂ (cnoidalRoot α k) ∨
        lam = (starRingEnd ℂ (cnoidalRoot α k))⁻¹ ∨
        lam = -(starRingEnd ℂ (cnoidalRoot α k))⁻¹ → σ1 = -1))
    (n : ℤ) :
    let U : ℤ → ℂ := fun m ↦ (cnoidalProfile α k m : ℂ)
    let ω : ℝ := cnoidalFreq α k
    let F1 : ℝ := conservedF1 U ω 0
    thetaSpatialStep (U n) lam
        (canonicalStaticEigenP U ω lam σ1 n)
        (canonicalStaticEigenQ U ω lam σ1 n) =
      (((normSq lam : ℂ) - 1) * (starRingEnd ℂ lam * lam⁻¹ + (starRingEnd ℂ lam)⁻¹ ^ 2) *
          (normSq (U n) : ℂ) +
        (σ1 : ℂ) * ((F1 : ℂ)).sqrt * ((normSq lam : ℂ) - (normSq lam : ℂ)⁻¹)) /
        thetaGamma (U n) (U (n - 1)) lam F1 := by
  obtain ⟨hlam_ne, hσ_val, hF1_np, hpq, hω_val, hF1_c, hp2, hq2, hpq_eq⟩ :=
    cnoidal_sq_eigen_setup hk0 hk1 hα0 hα2K hlam_mem hσ n
  exact (thetaSpatialStep_eq_cnoidal_of_imag_sq_eigen hlam_ne hpq hσ_val hF1_np hω_val hF1_c
    hp2 hq2 hpq_eq).2.2

/-! ### Explicit $\theta_n(t) = \Theta_n + i t$ global nonperiodic second solution -/

/-- Telescoping spatial sum $\Theta_n$ from $\Theta_0 = 0$ solving $\Theta_{n+1} - \Theta_n =
\mathrm{step}(n)$ for all $n \in \mathbb{Z}$. -/
noncomputable def thetaSpatialPrefix (step : ℤ → ℂ) : ℤ → ℂ
  | Int.ofNat k => ∑ j ∈ Finset.range k, step (j : ℤ)
  | Int.negSucc k => -∑ j ∈ Finset.range (k + 1), step (-(j + 1 : ℤ))

@[simp]
theorem thetaSpatialPrefix_zero (step : ℤ → ℂ) : thetaSpatialPrefix step 0 = 0 := by
  simp [thetaSpatialPrefix]

theorem thetaSpatialPrefix_step (step : ℤ → ℂ) (n : ℤ) :
    thetaSpatialPrefix step (n + 1) - thetaSpatialPrefix step n = step n := by
  cases n with
  | ofNat k =>
    change (∑ j ∈ Finset.range (k + 1), step (j : ℤ)) -
      (∑ j ∈ Finset.range k, step (j : ℤ)) = step (k : ℤ)
    rw [Finset.sum_range_succ]
    ring
  | negSucc k =>
    cases k with
    | zero =>
      rw [show (Int.negSucc 0 : ℤ) + 1 = 0 by omega, thetaSpatialPrefix_zero]
      change 0 - (-∑ j ∈ Finset.range 1, step (-(j + 1 : ℤ))) = step (-1)
      simp
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      change (-∑ j ∈ Finset.range (m + 1), step (-(j + 1 : ℤ))) -
        (-∑ j ∈ Finset.range (m + 2), step (-(j + 1 : ℤ))) = step (Int.negSucc (m + 1))
      rw [Finset.sum_range_succ (n := m + 1)]
      have hidx : -(((m + 1 : ℕ) : ℤ) + 1) = Int.negSucc (m + 1) := by omega
      rw [hidx]
      ring

/-- Whenever a static separated Lax solution $(P, Q)$ satisfies $\dot{\theta}_n = i$ everywhere,
defining $\theta_n(t) = \Theta_n + i t$ with $\Theta_0 = 0$ and $\Theta_{n+1} - \Theta_n =
\mathrm{thetaSpatialStep}(U_n, \lambda_1, P_n, Q_n)$ produces a global separated Lax solution
$(\hat{P}_n(t), \hat{Q}_n(t))$ that is unbounded as $t \to \pm \infty$ at every site $n$. -/
theorem exists_theta_linear_in_t_of_thetaTimeDeriv_eq_I
    {U : ℤ → ℂ} {ω : ℝ} {lam1 : ℂ} {P Q : ℤ → ℂ}
    (hlam1 : lam1 ≠ 0) (hPQ : IsStaticSeparatedLaxSolution U ω lam1 P Q)
    (hnt : ∀ n : ℤ, P n ≠ 0 ∨ Q n ≠ 0)
    (hdth : ∀ n : ℤ, thetaTimeDeriv (U n) (U (n - 1)) lam1 (P n) (Q n) = I) :
    let Θ : ℤ → ℂ := thetaSpatialPrefix (fun n ↦ thetaSpatialStep (U n) lam1 (P n) (Q n))
    let θ : ℝ → ℤ → ℂ := fun t n ↦ Θ n + I * (t : ℂ)
    Θ 0 = 0 ∧
    (∀ n : ℤ, Θ (n + 1) - Θ n = thetaSpatialStep (U n) lam1 (P n) (Q n)) ∧
    IsSeparatedLaxSolution U ω lam1
      (secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) θ)
      (secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) θ) ∧
    (∀ n : ℤ,
      Tendsto (fun t : ℝ ↦
        max ‖secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) θ t n‖
            ‖secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) θ t n‖) atTop atTop ∧
      Tendsto (fun t : ℝ ↦
        max ‖secondLaxAnsatzP (fun _ ↦ P) (fun _ ↦ Q) θ t n‖
            ‖secondLaxAnsatzQ (fun _ ↦ P) (fun _ ↦ Q) θ t n‖) atBot atTop) := by
  dsimp only
  set Θ : ℤ → ℂ := thetaSpatialPrefix (fun n ↦ thetaSpatialStep (U n) lam1 (P n) (Q n))
  set θ : ℝ → ℤ → ℂ := fun t n ↦ Θ n + I * (t : ℂ)
  refine ⟨thetaSpatialPrefix_zero _, fun n ↦ thetaSpatialPrefix_step _ n, ?_, fun n ↦ ?_⟩
  · have hsepPQ : IsSeparatedLaxSolution U ω lam1 (fun _ ↦ P) (fun _ ↦ Q) :=
      (isSeparatedLaxSolution_const_iff U ω lam1 P Q).2 hPQ
    rw [isSeparatedLaxSolution_secondLaxAnsatz_iff hlam1 hsepPQ (fun _ ↦ hnt)]
    refine ⟨fun n t ↦ ?_, fun n t ↦ ?_⟩
    · dsimp only [θ]
      calc (Θ (n + 1) + I * (t : ℂ)) - (Θ n + I * (t : ℂ))
          = Θ (n + 1) - Θ n := by ring
        _ = thetaSpatialStep (U n) lam1 (P n) (Q n) := thetaSpatialPrefix_step _ n
    · rw [hdth n]
      have hd : HasDerivAt (fun s : ℝ ↦ Θ n + I * (s : ℂ)) (I * 1) t :=
        ((hasDerivAt_id t).ofReal_comp.const_mul I).const_add (Θ n)
      simpa only [mul_one] using hd
  · exact ⟨tendsto_norm_secondLaxAnsatz_atTop (hnt n),
      tendsto_norm_secondLaxAnsatz_atBot (hnt n)⟩

end Papers.arxiv_2303_17052

end
