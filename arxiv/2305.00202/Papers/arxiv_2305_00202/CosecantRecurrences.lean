module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jay Jorgenson, Anders Karlsson, Lejla
   Smajlović, "The resolvent kernel on the discrete circle and twisted cosecant sums",
   arXiv:2305.00202, https://arxiv.org/abs/2305.00202, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128454. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2305_00202.MainCosecantSecant

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Cosecant Linear Recurrences, Section 4 Examples, and Secant Generating Functions

Formalizes Corollary `\label{cor: recurrence even powers}`, Section 4 Examples 1–2, and
Section 1 secant generating functions (`lines 293–364`, `767–823`) of
Jorgenson–Karlsson–Smajlović (`arXiv:2305.00202`), including three statement discrepancies
disproved and repaired.

## Main declarations

* `not_twistedCosecRecCoeff_recurrence_binom`, `not_cosecRecCoeff_recurrence_binom`,
  `twistedCosecRecCoeff_recurrence`, `cosecRecCoeff_recurrence`.
* `sum_csc_sq_half_shift`, `sum_csc_sq_half_shift_eq`, `sum_csc_sq_third_root`,
  `not_sum_csc_sq_third_root_conj`, `sum_csc_pow_four_third_root`,
  `sum_csc_sq_cos_two_pi_div_three`, `sum_csc_pow_four_cos_two_pi_div_three`.
* `exists_pos_lt_cos_sq`, `hasSum_secGenRat`, `summable_norm_secGenRat`,
  `tendstoUniformlyOn_secGenRat`, `meromorphic_secGenRat`, `hasSum_untwistedSec_odd`,
  `hasSum_untwistedSec_even`, `not_untwistedSecSum_even_eq_untwistedCosecSum`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00202

noncomputable section

open Filter Metric Set
open scoped Polynomial Topology

/-! ### Private Helpers -/

private lemma half_not_int : ∀ k : ℤ, (k : ℝ) ≠ 1 / 2 := fun k hk ↦ by
  have h2 : 2 * k = 1 := by exact_mod_cast show 2 * (k : ℝ) = 1 by linarith
  omega

private lemma star_cexp_two_pi_I_mul_real (θ : ℝ) :
    star (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

private lemma hasFPowerSeriesAt_poly_eval (q : ℂ[X]) :
    HasFPowerSeriesAt (fun s : ℂ ↦ q.eval s)
      (FormalMultilinearSeries.ofScalars ℂ (fun k ↦ q.coeff k)) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine Filter.Eventually.of_forall fun z ↦ ?_
  simp_rw [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm (z ^ _)]
  rw [Polynomial.eval_eq_sum_range' (n := q.natDegree + 1) (by omega)]
  exact hasSum_sum_of_ne_finset_zero (s := Finset.range (q.natDegree + 1)) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk, zero_mul]

private lemma hasFPowerSeriesAt_ofScalars_congr {f : ℂ → ℂ} {c d : ℕ → ℂ} (h : ∀ k, c k = d k)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ d) 0 :=
  (funext h) ▸ hf

private lemma hasSum_at_zero (c : ℕ → ℂ) :
    HasSum (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) (c 0) := by
  simpa using hasSum_single (0 : ℕ) (f := fun n : ℕ ↦ c n * (0 : ℂ) ^ n) fun _ hn ↦ by
    rw [zero_pow hn, mul_zero]

private lemma sin_sq_add_shift_eq_cos_sq {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (j : ℕ) :
    Real.sin (Real.pi * ((j : ℝ) + (α - (m : ℝ) / 2)) / m) ^ 2 =
      Real.cos (Real.pi * ((j : ℝ) + α) / m) ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * ((j : ℝ) + (α - (m : ℝ) / 2)) / m =
    Real.pi * ((j : ℝ) + α) / m - Real.pi / 2 by field_simp [hm0]; ring,
    Real.sin_sub_pi_div_two, neg_sq]

private lemma mul_twistedCosecSum_zero {m : ℕ} (β : ℝ) (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (n : ℕ) :
    (m : ℂ) * twistedCosecSum m 0 β n = (cosecSumBasic m β (2 * n) : ℂ) := by
  by_cases hm : m = 0
  · subst hm; simp [twistedCosecSum_def, cosecSumBasic_def]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [twistedCosecSum_def, cosecSumBasic_def, twistDelta_of_not_int hβ, Finset.range_eq_Ico,
    ← mul_assoc, mul_inv_cancel₀ hm0, one_mul, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp


/-! ### Section 5: Corollary (`cor: recurrence even powers`) — Repaired & Disproofs -/

section RecurrenceRelations

/-- **Repaired twisted cosecant recurrence**:
Cauchy-product recurrence for `twistedCosecRecCoeff m r β` without the spurious binomial
coefficients. -/
theorem twistedCosecRecCoeff_recurrence {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {β : ℝ}
    (hβ : ∀ k : ℤ, (k : ℝ) ≠ β) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (chebTCoeffOneTilde m β (n - j) : ℂ) * twistedCosecRecCoeff m r β j =
      (chebUCoeffOne ((m : ℤ) - (remMod m r : ℤ) - 1) n : ℂ) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          (chebUCoeffOne ((remMod m r : ℤ) - 1) n : ℂ) := by
  let ℓ : ℕ := remMod m r
  let D_poly : ℂ[X] := Polynomial.taylor 1 (Polynomial.Chebyshev.T ℂ (m : ℤ)) -
    Polynomial.C (Complex.cos (2 * Real.pi * (β : ℂ)))
  let N_poly : ℂ[X] := Polynomial.taylor 1 (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)) +
    Polynomial.C (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ))) *
      Polynomial.taylor 1 (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1))
  let D : ℂ → ℂ := fun s ↦ D_poly.eval s
  let G : ℂ → ℂ := fun s ↦
    Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) * resolventRat m r β s
  have hD_coeff (k : ℕ) : D_poly.coeff k = (chebTCoeffOneTilde m β k : ℂ) := by
    cases k with
    | zero =>
      simp only [D_poly, Polynomial.coeff_sub, Polynomial.taylor_coeff_zero,
        Polynomial.coeff_C_zero, chebTCoeffOneTilde_zero]
      rw [show (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval 1 = 1 by
        rw [← Complex.cos_zero, Polynomial.Chebyshev.T_complex_cos, mul_zero, Complex.cos_zero]]
      push_cast; rfl
    | succ k =>
      simp only [D_poly, Polynomial.coeff_sub, Polynomial.coeff_C_succ, sub_zero,
        chebTCoeffOneTilde_succ, coeff_taylor_one_T_complex]
  have hN_coeff (k : ℕ) : N_poly.coeff k = (chebUCoeffOne ((m : ℤ) - (ℓ : ℤ) - 1) k : ℂ) +
      Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) * (chebUCoeffOne ((ℓ : ℤ) - 1) k : ℂ) := by
    simp only [N_poly, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_taylor_one_U_complex]
  have hD := hasFPowerSeriesAt_ofScalars_congr hD_coeff (hasFPowerSeriesAt_poly_eval D_poly)
  have hG := hasFPowerSeriesAt_cexp_mul_resolventRat_zero hm r hβ
  have hD0 : D 0 ≠ 0 := by
    rw [show D 0 = D_poly.coeff 0 from (Polynomial.coeff_zero_eq_eval_zero D_poly).symm, hD_coeff,
      chebTCoeffOneTilde_zero]
    exact Complex.ofReal_ne_zero.mpr (one_sub_cos_two_pi_mul_ne_zero hβ)
  have hDG_eq : (D * G) =ᶠ[𝓝 0] fun s ↦ N_poly.eval s := by
    filter_upwards [(Polynomial.continuous (p := D_poly)).continuousAt.eventually_ne hD0]
      with s hs
    have hD_eq : D s = (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
        Complex.cos (2 * Real.pi * (β : ℂ)) := by
      simp only [D, D_poly, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.taylor_eval]
    have hN_eq : N_poly.eval s = (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)).eval (s + 1) +
        Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
          (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)).eval (s + 1) := by
      simp only [N_poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.taylor_eval]
    have hce : Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) = 1 := by
      rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) +
        -2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ) = 0 by ring, Complex.exp_zero]
    have hprod : (D * G) s = (Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (β : ℂ) * (ℓ : ℂ) / (m : ℂ))) *
        (D s * (N_poly.eval s / D s)) := by
      change D s * (Complex.exp _ * resolventRat m r β s) = _
      rw [resolventRat_def, ← hD_eq, ← hN_eq]; ring
    rw [hprod, hce, one_mul, mul_div_cancel₀ _ hs]
  have hDG := (hasFPowerSeriesAt_poly_eval N_poly).congr hDG_eq.symm
  have hmul := hD.coeff_mul hG hDG n
  simp only [FormalMultilinearSeries.coeff_ofScalars, hN_coeff] at hmul
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (chebTCoeffOneTilde m β i : ℂ) * twistedCosecRecCoeff m r β j),
    ← Finset.sum_range_reflect (fun i ↦ (chebTCoeffOneTilde m β i : ℂ) *
      twistedCosecRecCoeff m r β (n - i)) (n + 1)] at hmul
  refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hmul.symm
  rw [Finset.mem_range] at hj
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ hj)]

/-- **Repaired untwisted cosecant recurrence**:
Cauchy-product recurrence for `cosecRecCoeff m r` without the spurious binomial coefficients. -/
theorem cosecRecCoeff_recurrence {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (chebTCoeffOne m (j + 1) : ℂ) * cosecRecCoeff m r (n - j) =
      (chebUCoeffOne ((m : ℤ) - (remMod m r : ℤ) - 1) (n + 1) : ℂ) +
        (chebUCoeffOne ((remMod m r : ℤ) - 1) (n + 1) : ℂ) -
        (chebTCoeffOne m (n + 2) : ℂ) / (m : ℂ) := by
  let ℓ : ℕ := remMod m r
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D_poly : ℂ[X] := Polynomial.taylor 1 (Polynomial.Chebyshev.T ℂ (m : ℤ)) - 1
  let Q_poly : ℂ[X] := D_poly.divX
  let N_poly : ℂ[X] := Polynomial.taylor 1 (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)) +
    Polynomial.taylor 1 (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1))
  let R_poly : ℂ[X] := (N_poly - Polynomial.C ((m : ℂ)⁻¹) * Q_poly).divX
  have hD0 : D_poly.coeff 0 = 0 := by
    simp only [D_poly, Polynomial.coeff_sub, Polynomial.taylor_coeff_zero,
      AddMonoidAlgebra.coeff_one_zero]
    rw [← Complex.cos_zero, Polynomial.Chebyshev.T_complex_cos, mul_zero,
      Complex.cos_zero, sub_self]
  have hXQ : Polynomial.X * Q_poly = D_poly := by
    have h := Polynomial.X_mul_divX_add D_poly; rwa [hD0, map_zero, add_zero] at h
  have hQ_coeff (k : ℕ) : Q_poly.coeff k = (chebTCoeffOne m (k + 1) : ℂ) := by
    simp only [Q_poly, Polynomial.coeff_divX, D_poly, Polynomial.coeff_sub,
      Polynomial.coeff_one, Nat.succ_ne_zero, ↓reduceIte, sub_zero, coeff_taylor_one_T_complex]
  have hN_coeff (k : ℕ) : N_poly.coeff k = (chebUCoeffOne ((m : ℤ) - (ℓ : ℤ) - 1) k : ℂ) +
      (chebUCoeffOne ((ℓ : ℤ) - 1) k : ℂ) := by
    simp only [N_poly, Polynomial.coeff_add, coeff_taylor_one_U_complex]
  have hDiff0 : (N_poly - Polynomial.C ((m : ℂ)⁻¹) * Q_poly).coeff 0 = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, hN_coeff 0, hQ_coeff 0]
    simp only [chebUCoeffOne_def, chebTCoeffOne_def, Finset.range_zero, Finset.prod_empty,
      Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, sq, zero_mul, sub_zero, zero_add]
    push_cast; field_simp [hm_ne]; ring
  have hXR : Polynomial.X * R_poly = N_poly - Polynomial.C ((m : ℂ)⁻¹) * Q_poly := by
    have h := Polynomial.X_mul_divX_add (N_poly - Polynomial.C ((m : ℂ)⁻¹) * Q_poly)
    rwa [hDiff0, map_zero, add_zero] at h
  have hR_coeff (k : ℕ) : R_poly.coeff k =
      (chebUCoeffOne ((m : ℤ) - (ℓ : ℤ) - 1) (k + 1) : ℂ) +
        (chebUCoeffOne ((ℓ : ℤ) - 1) (k + 1) : ℂ) - (chebTCoeffOne m (k + 2) : ℂ) / (m : ℂ) := by
    dsimp only [R_poly]
    rw [Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hN_coeff, hQ_coeff]
    ring
  let Q : ℂ → ℂ := fun s ↦ Q_poly.eval s
  let F : ℂ → ℂ := resolventSpectralUntwisted m r
  have hQ := hasFPowerSeriesAt_ofScalars_congr hQ_coeff (hasFPowerSeriesAt_poly_eval Q_poly)
  have hF := hasFPowerSeriesAt_resolventSpectralUntwisted_zero m r
  have hQF_ne : (Q * F) =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ R_poly.eval s := by
    have h_ev : ∀ᶠ s : ℂ in 𝓝[≠] 0,
        s ≠ 0 ∧ ∀ j ∈ Finset.Ico 1 m, s + (circleLaplacianEigenval m 0 j : ℂ) ≠ 0 :=
      Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds <|
        (Finset.eventually_all _).mpr fun j hj ↦ by
          rw [Finset.mem_Ico] at hj
          exact (continuousAt_id.add continuousAt_const).eventually_ne (by
            simp only [Pi.add_apply, id_eq, zero_add, Complex.ofReal_ne_zero]
            exact (circleLaplacianEigenval_zero_pos hj.1 hj.2).ne'))
    filter_upwards [h_ev] with s ⟨hs0, hs_pos⟩
    have hD_ne : D_poly.eval s ≠ 0 := by
      have hT : (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) -
          Complex.cos (2 * Real.pi * (0 : ℝ)) ≠ 0 := by
        refine mt (resolventRat_den_eq_zero_iff hm 0 s).mp ?_
        rintro ⟨j, hj, hzero⟩; rw [Finset.mem_range] at hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [show circleLaplacianEigenval m 0 0 = 0 by rw [circleLaplacianEigenval_def]; simp,
            Complex.ofReal_zero, add_zero] at hzero; exact hs0 hzero
        · exact hs_pos j (Finset.mem_Ico.mpr ⟨hj0, hj⟩) hzero
      simpa [D_poly, Polynomial.taylor_eval] using hT
    have hXQ_eval : s * Q_poly.eval s = D_poly.eval s := by
      simpa [Polynomial.eval_mul, Polynomial.eval_X] using congrArg (Polynomial.eval s) hXQ
    have hQ_ne : Q_poly.eval s ≠ 0 := fun hq0 ↦ hD_ne (by rw [← hXQ_eval, hq0, mul_zero])
    have hXR_eval : s * R_poly.eval s = N_poly.eval s - (m : ℂ)⁻¹ * Q_poly.eval s := by
      simpa [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_C] using
        congrArg (Polynomial.eval s) hXR
    have hrat := resolventRatUntwisted_eq_spectralSum hm r
      (by simpa [D_poly, Polynomial.taylor_eval] using hD_ne)
    change Q s * F s = R_poly.eval s
    rw [show F s = resolventSpectralUntwisted m r s from rfl, ← hrat, resolventRatUntwisted_def,
      ← show N_poly.eval s = (Polynomial.Chebyshev.U ℂ ((m : ℤ) - (ℓ : ℤ) - 1)).eval (s + 1) +
          (Polynomial.Chebyshev.U ℂ ((ℓ : ℤ) - 1)).eval (s + 1) by
        simp [N_poly, Polynomial.taylor_eval],
      ← show D_poly.eval s = (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval (s + 1) - 1 by
        simp [D_poly, Polynomial.taylor_eval], ← hXQ_eval]
    apply mul_left_cancel₀ hs0
    change s * (Q_poly.eval s * (N_poly.eval s / (s * Q_poly.eval s) - ((m : ℂ) * s)⁻¹)) = _
    rw [hXR_eval]; field_simp [hs0, hQ_ne, hm_ne]
  have hQF_zero : (Q * F) 0 = R_poly.eval 0 := tendsto_nhds_unique
    (((Polynomial.continuous (p := Q_poly)).continuousAt.mul
      (analyticAt_resolventSpectralUntwisted_zero m r).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds |>.congr' hQF_ne)
    ((Polynomial.continuous (p := R_poly)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hQF_eq : (Q * F) =ᶠ[𝓝 0] fun s ↦ R_poly.eval s := by
    rw [eventuallyEq_nhdsWithin_iff] at hQF_ne
    filter_upwards [hQF_ne] with s hs
    by_cases hs0 : s = 0
    · subst hs0; exact hQF_zero
    · exact hs hs0
  have hQF := (hasFPowerSeriesAt_poly_eval R_poly).congr hQF_eq.symm
  have hmul := hQ.coeff_mul hF hQF n
  simp only [FormalMultilinearSeries.coeff_ofScalars, hR_coeff] at hmul
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (chebTCoeffOne m (i + 1) : ℂ) * cosecRecCoeff m r j)] at hmul
  exact hmul.symm

/-- **Erratum #2 (twisted recurrence, `line 303`)**: disproves the source's spurious
$\binom{n}{j}$ binomial coefficient in `\label{cor: recurrence even powers}` under all standing
hypotheses (`1 < m`, `|r| < m`, `0 < β`, `β ∉ ℤ`), witnessed at `m = 3`, `r = 0`, `β = 1 / 2`,
`n = 2`. -/
theorem not_twistedCosecRecCoeff_recurrence_binom :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (r : ℤ), -(m : ℤ) < r → r < m → ∀ (β : ℝ), 0 < β →
      (∀ k : ℤ, (k : ℝ) ≠ β) → ∀ (n : ℕ),
      ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) * (chebTCoeffOneTilde m β (n - j) : ℂ) *
            twistedCosecRecCoeff m r β j =
        (chebUCoeffOne ((m : ℤ) - (remMod m r : ℤ) - 1) n : ℂ) +
          Complex.exp (2 * Real.pi * Complex.I * (β : ℂ)) *
            (chebUCoeffOne ((remMod m r : ℤ) - 1) n : ℂ)) := by
  intro h
  have hsub := (h 3 (by omega) 0 (by omega) (by omega) (1 / 2) (by norm_num) half_not_int 2).trans
    (twistedCosecRecCoeff_recurrence (m := 3) (by omega) 0 half_not_int 2).symm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsub
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by decide] at hsub
  have ha1 : (chebTCoeffOneTilde 3 (1 / 2) 1 : ℂ) = 9 := by
    rw [chebTCoeffOneTilde_succ, chebTCoeffOne_def]; norm_num [Finset.prod_range_one]
  have hsum1 : twistedCosecSum 3 0 (1 / 2) 2 = 11 := by
    rw [twistedCosecSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one]
    rw [show ((((0 : ℕ) : ℝ) + 1 / 2) * Real.pi / (3 : ℕ)) = Real.pi / 6 by push_cast; ring,
      show ((((1 : ℕ) : ℝ) + 1 / 2) * Real.pi / (3 : ℕ)) = Real.pi / 2 by push_cast; ring,
      show ((((2 : ℕ) : ℝ) + 1 / 2) * Real.pi / (3 : ℕ)) =
        Real.pi - Real.pi / 6 by push_cast; ring,
      Real.sin_pi_sub, Real.sin_pi_div_six, Real.sin_pi_div_two]
    norm_num
  have hrem0 : remMod 3 0 = 0 := remMod_of_lt (by omega : 0 < 3)
  have hc1 : twistedCosecRecCoeff 3 0 (1 / 2) 1 = -(11 / 4 : ℂ) := by
    rw [twistedCosecRecCoeff_def, hrem0, hsum1]; norm_num
  rw [ha1, hc1] at hsub
  have hz : (9 : ℂ) * -(11 / 4 : ℂ) = 0 := by linear_combination hsub
  norm_num at hz

/-- **Erratum #2 (untwisted recurrence, `line 313`)**: disproves the source's spurious
$\binom{n}{j}$ binomial coefficient in `\label{eq: recurrence rel beta=0}` under all standing
hypotheses (`1 < m`, `|r| < m`), witnessed at `m = 2`, `r = 0`, `n = 2`. -/
theorem not_cosecRecCoeff_recurrence_binom :
    ¬ (∀ (m : ℕ), 1 < m → ∀ (r : ℤ), -(m : ℤ) < r → r < m → ∀ (n : ℕ),
      ∑ j ∈ Finset.range (n + 1),
          (Nat.choose n j : ℂ) * (chebTCoeffOne m (j + 1) : ℂ) * cosecRecCoeff m r (n - j) =
        (chebUCoeffOne ((m : ℤ) - (remMod m r : ℤ) - 1) (n + 1) : ℂ) +
          (chebUCoeffOne ((remMod m r : ℤ) - 1) (n + 1) : ℂ) -
          (chebTCoeffOne m (n + 2) : ℂ) / (m : ℂ)) := by
  intro h
  have hsub := (h 2 (by omega) 0 (by omega) (by omega) 2).trans
    (cosecRecCoeff_recurrence (m := 2) (by omega) 0 2).symm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsub
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by decide] at hsub
  have ha2 : (chebTCoeffOne 2 2 : ℂ) = 2 := by
    rw [chebTCoeffOne_def, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
  have hc1 : cosecRecCoeff 2 0 1 = -(1 / 8 : ℂ) := by
    rw [cosecRecCoeff_def, untwistedCosecSum_def, show Finset.Ico 1 2 = {1} by decide,
      Finset.sum_singleton]
    norm_num [show ((1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [ha2, hc1] at hsub
  have hz : (2 : ℂ) * -(1 / 8 : ℂ) = 0 := by linear_combination hsub
  norm_num at hz

end RecurrenceRelations

/-! ### Section 6: Section 4 Examples & Exact Trigonometric Evaluations -/

section Examples

private lemma twistedCosecSum_half_zero {m : ℕ} (hm : 1 ≤ m) :
    twistedCosecSum m 0 (1 / 2) 1 = (m : ℂ) := by
  have hs0 : ∀ j ∈ Finset.range m,
      ‖(0 : ℂ)‖ < Real.sin (Real.pi * ((j : ℝ) + 1 / 2) / m) ^ 2 := fun j _ ↦ by
    rw [norm_zero]
    have hne : Real.sin (Real.pi * ((j : ℝ) + 1 / 2) / m) ≠ 0 := by
      rw [mul_comm Real.pi _]; exact sin_add_div_ne_zero hm half_not_int j
    positivity
  have hsum := hasSum_cosecGenRat hm 0 half_not_int hs0
  rw [(hasSum_at_zero (fun n ↦ twistedCosecSum m 0 (1 / 2) (n + 1))).unique hsum, cosecGenRat_def,
    mul_zero]
  have h0 := cexp_mul_resolventRat_zero (m := m) (ℓ := 0) hm half_not_int
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, zero_mul, add_zero,
    Nat.sub_zero] at h0
  rw [h0, show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = Real.pi by push_cast; ring, Complex.cos_pi]
  ring

/-- **Section 4 Example 1 (`line 778`)**: `cosecSumBasic m (1 / 2) 2 = m ^ 2` for `1 ≤ m`. -/
theorem sum_csc_sq_half_shift {m : ℕ} (hm : 1 ≤ m) :
    cosecSumBasic m (1 / 2) 2 = (m : ℝ) ^ 2 := by
  have hC := mul_twistedCosecSum_zero (m := m) (1 / 2) half_not_int 1
  rw [twistedCosecSum_half_zero hm, mul_one] at hC
  exact Complex.ofReal_injective (by rw [← hC]; push_cast; ring)

/-- Explicit sum form of **Section 4 Example 1 (`line 778`)**:
`∑_{j=0}^{m-1} csc^2((2j + 1) π / (2m)) = m^2` for `1 ≤ m`. -/
theorem sum_csc_sq_half_shift_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range m, (Real.sin ((2 * (j : ℝ) + 1) / (2 * (m : ℝ)) * Real.pi))⁻¹ ^ 2 =
      (m : ℝ) ^ 2 := by
  have h := sum_csc_sq_half_shift hm
  rw [cosecSumBasic_def, twistDelta_of_not_int half_not_int, ← Finset.range_eq_Ico] at h
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) h
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (2 * (j : ℝ) + 1) / (2 * (m : ℝ)) * Real.pi =
    ((j : ℝ) + 1 / 2) * Real.pi / m by field_simp [hm0]]

private lemma twistedCosecSum_third_root_one {k : ℕ} (hk : 1 ≤ k) :
    twistedCosecSum (3 * k) (k : ℤ) (1 / 2) 1 =
      (k : ℂ) * Complex.exp (-Real.pi * Complex.I / 3) := by
  have hs0 : ∀ j ∈ Finset.range (3 * k),
      ‖(0 : ℂ)‖ < Real.sin (Real.pi * ((j : ℝ) + 1 / 2) / ((3 * k : ℕ) : ℝ)) ^ 2 := fun j _ ↦ by
    rw [norm_zero]
    have hne : Real.sin (Real.pi * ((j : ℝ) + 1 / 2) / ((3 * k : ℕ) : ℝ)) ≠ 0 := by
      rw [mul_comm Real.pi _]; exact sin_add_div_ne_zero (by omega) half_not_int j
    positivity
  have hsum := hasSum_cosecGenRat (by omega : 1 ≤ 3 * k) (k : ℤ) half_not_int hs0
  rw [(hasSum_at_zero (fun n ↦ twistedCosecSum (3 * k) (k : ℤ) (1 / 2) (n + 1))).unique hsum,
    cosecGenRat_def, mul_zero]
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 := cexp_mul_resolventRat_zero (m := 3 * k) (ℓ := k) (by omega : k < 3 * k) half_not_int
  have hexp_shift : Complex.exp (Real.pi * Complex.I * (k : ℂ) / ((3 * k : ℕ) : ℂ)) =
      Complex.exp (Real.pi * Complex.I / 3) := by
    congr 1; push_cast; field_simp [hkC]
  rw [show 2 * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = Real.pi by push_cast; ring, Complex.cos_pi,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I, hexp_shift] at h0
  have hmul := congrArg (Complex.exp (-Real.pi * Complex.I / 3) * ·) h0
  rw [← mul_assoc, ← Complex.exp_add,
    show -Real.pi * Complex.I / 3 + Real.pi * Complex.I / 3 = 0 by ring,
    Complex.exp_zero, one_mul, show ((3 * k - k : ℕ) : ℂ) + (k : ℂ) * (-1) = (k : ℂ) by
      rw [Nat.cast_sub (by omega : k ≤ 3 * k)]; push_cast; ring] at hmul
  rw [hmul]; ring

private lemma sum_third_root_eq_mul_twistedCosecSum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.range (3 * k),
        (((Real.sin ((2 * (j : ℝ) + 1) / (6 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ (2 * n) *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j =
      ((3 * k : ℕ) : ℂ) * twistedCosecSum (3 * k) (k : ℤ) (1 / 2) n := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [twistedCosecSum_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_nat_mul,
    show (2 * (j : ℝ) + 1) / (6 * (k : ℝ)) * Real.pi =
      ((j : ℝ) + 1 / 2) * Real.pi / ((3 * k : ℕ) : ℝ) by push_cast; field_simp [hkR]; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (j : ℂ) / ((3 * k : ℕ) : ℂ) =
      (j : ℂ) * (2 * Real.pi * Complex.I / 3) by push_cast; field_simp [hkC]]

/-- **Section 1 & Section 4 Example 2 (`\label{eq: sum csc to 2 with 1/3}`, lines 324, 793)**:
for `1 ≤ k`, `∑_{j=0}^{3k-1} csc^2((2j+1)π/(6k)) e^{2π i j / 3} = 3 k^2 e^{-iπ/3}`. -/
theorem sum_csc_sq_third_root {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (3 * k),
        (((Real.sin ((2 * (j : ℝ) + 1) / (6 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j =
      3 * (k : ℂ) ^ 2 * Complex.exp (-Real.pi * Complex.I / 3) := by
  have h := sum_third_root_eq_mul_twistedCosecSum hk 1
  simp only [mul_one] at h
  rw [h, twistedCosecSum_third_root_one hk]; push_cast; ring

/-- **Erratum #3 (`line 324`)**: shows at `k = 1` that the
conjugate primitive third root of unity `ω = exp (-2πi / 3)` fails to give `3 k^2 e^{-iπ/3}`. -/
theorem not_sum_csc_sq_third_root_conj :
    ¬ (∀ (k : ℕ), 1 ≤ k → ∀ (ω : ℂ), IsPrimitiveRoot ω 3 →
      ∑ j ∈ Finset.range (3 * k),
          (((Real.sin ((2 * (j : ℝ) + 1) / (6 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
            ω ^ j =
        3 * (k : ℂ) ^ 2 * Complex.exp (-Real.pi * Complex.I / 3)) := by
  intro h
  have hω : IsPrimitiveRoot (Complex.exp (-2 * Real.pi * Complex.I / 3)) 3 := by
    have h2 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_of_coprime 2 (by decide)
    rwa [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I /
        ((3 : ℕ) : ℂ)) = -2 * Real.pi * Complex.I / 3 + ((1 : ℤ) : ℂ) *
        (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] at h2
  have h1 := h 1 le_rfl (Complex.exp (-2 * Real.pi * Complex.I / 3)) hω
  have hstar := congrArg star (sum_csc_sq_third_root (k := 1) le_rfl)
  have hconj : star (∑ j ∈ Finset.range (3 * 1),
      (((Real.sin ((2 * (j : ℝ) + 1) / (6 * ((1 : ℕ) : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
        (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j) =
      ∑ j ∈ Finset.range (3 * 1),
        (((Real.sin ((2 * (j : ℝ) + 1) / (6 * ((1 : ℕ) : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 2 *
          (Complex.exp (-2 * Real.pi * Complex.I / 3)) ^ j := by
    rw [Complex.star_def, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, map_pow, Complex.conj_ofReal, ← Complex.star_def,
      show 2 * (Real.pi : ℂ) * Complex.I / 3 =
        2 * Real.pi * Complex.I * (((1 / 3 : ℝ) : ℂ)) by push_cast; ring,
      star_cexp_two_pi_I_mul_real]
    congr 2; congr 1; push_cast; ring
  rw [hconj, h1] at hstar
  have him := congrArg Complex.im hstar
  rw [Nat.cast_one, one_pow, mul_one, Complex.star_def, map_mul, Complex.conj_ofNat,
    ← Complex.star_def,
    show -Real.pi * Complex.I / 3 =
      2 * Real.pi * Complex.I * (((-(1 / 6 : ℝ) : ℝ) : ℂ)) by push_cast; ring,
    star_cexp_two_pi_I_mul_real,
    show -2 * (Real.pi : ℂ) * Complex.I * (((-(1 / 6 : ℝ) : ℝ) : ℂ)) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * (((-(1 / 6 : ℝ) : ℝ) : ℂ)) =
      ((-Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring] at him
  simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re, zero_mul, add_zero, neg_div, Real.sin_neg,
    Real.sin_pi_div_three] at him
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma cheb_three_mul_evals (k : ℕ) :
    (chebTCoeffOne (3 * k) 1 : ℂ) = 9 * (k : ℂ) ^ 2 ∧
    (chebTCoeffOne (3 * k) 2 : ℂ) = 3 / 2 * (k : ℂ) ^ 2 * (9 * (k : ℂ) ^ 2 - 1) ∧
    (chebTCoeffOne (3 * k) 3 : ℂ) =
      (k : ℂ) ^ 2 * (9 * (k : ℂ) ^ 2 - 1) * (9 * (k : ℂ) ^ 2 - 4) / 10 ∧
    (chebUCoeffOne ((3 * k : ℕ) - (k : ℤ) - 1) 1 : ℂ) =
      2 * (k : ℂ) * (4 * (k : ℂ) ^ 2 - 1) / 3 ∧
    (chebUCoeffOne ((k : ℤ) - 1) 1 : ℂ) = (k : ℂ) * ((k : ℂ) ^ 2 - 1) / 3 ∧
    (chebUCoeffOne ((3 * k : ℕ) - (k : ℤ) - 1) 2 : ℂ) =
      (k : ℂ) * (4 * (k : ℂ) ^ 2 - 1) * (4 * (k : ℂ) ^ 2 - 4) / 15 ∧
    (chebUCoeffOne ((k : ℤ) - 1) 2 : ℂ) =
      (k : ℂ) * ((k : ℂ) ^ 2 - 1) * ((k : ℂ) ^ 2 - 4) / 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [chebTCoeffOne_def, chebUCoeffOne_def, Finset.prod_range_succ] <;> ring

/-- **Section 4 Example 2 (`line 800`)**: for `1 ≤ k`,
`∑_{j=0}^{3k-1} csc^4((2j+1)π/(6k)) e^{2π i j / 3} = k^2 (13 k^2 + 2) e^{-iπ/3}`. -/
theorem sum_csc_pow_four_third_root {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (3 * k),
        (((Real.sin ((2 * (j : ℝ) + 1) / (6 * (k : ℝ)) * Real.pi))⁻¹ : ℝ) : ℂ) ^ 4 *
          (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ j =
      (k : ℂ) ^ 2 * (13 * (k : ℂ) ^ 2 + 2) * Complex.exp (-Real.pi * Complex.I / 3) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := twistedCosecRecCoeff_recurrence (m := 3 * k) (by omega) (k : ℤ) half_not_int 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, remMod_of_lt (by omega : k < 3 * k)] at hrec
  obtain ⟨ha1, _, _, hb1, hb2, _, _⟩ := cheb_three_mul_evals k
  have ha0 : (chebTCoeffOneTilde (3 * k) (1 / 2) 0 : ℂ) = 2 := by
    rw [chebTCoeffOneTilde_zero, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    norm_num
  have hexp_k : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (k : ℂ) /
      ((3 * k : ℕ) : ℂ)) = Complex.exp (Real.pi * Complex.I / 3) := by
    congr 1; push_cast; field_simp [hkC]
  have hce : Complex.exp (Real.pi * Complex.I / 3) *
      Complex.exp (-Real.pi * Complex.I / 3) = 1 := by
    rw [← Complex.exp_add, show Real.pi * Complex.I / 3 + -Real.pi * Complex.I / 3 = 0 by ring,
      Complex.exp_zero]
  have hc0 : twistedCosecRecCoeff (3 * k) (k : ℤ) (1 / 2) 0 = (k : ℂ) / 2 := by
    rw [twistedCosecRecCoeff_def, remMod_of_lt (by omega : k < 3 * k),
      twistedCosecSum_third_root_one hk, hexp_k]
    calc _ = (Complex.exp (Real.pi * Complex.I / 3) * Complex.exp (-Real.pi * Complex.I / 3)) *
          ((k : ℂ) / 2) := by ring
      _ = (k : ℂ) / 2 := by rw [hce, one_mul]
  simp only [Nat.sub_zero, Nat.sub_self, chebTCoeffOneTilde_succ] at hrec
  rw [ha0, ha1, hb1, hb2, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I, hc0] at hrec
  have hc1 : twistedCosecRecCoeff (3 * k) (k : ℤ) (1 / 2) 1 =
      -(k : ℂ) * (13 * (k : ℂ) ^ 2 + 2) / 12 := by linear_combination hrec / 2
  rw [twistedCosecRecCoeff_def, remMod_of_lt (by omega : k < 3 * k), hexp_k] at hc1
  have hsum2 : twistedCosecSum (3 * k) (k : ℤ) (1 / 2) 2 =
      (k : ℂ) * (13 * (k : ℂ) ^ 2 + 2) / 3 * Complex.exp (-Real.pi * Complex.I / 3) := by
    have hmul := congrArg (-4 * Complex.exp (-Real.pi * Complex.I / 3) * ·) hc1
    rw [show -4 * Complex.exp (-Real.pi * Complex.I / 3) * (Complex.exp (Real.pi * Complex.I / 3) *
        (-1 : ℂ) ^ 1 * (2 : ℂ)⁻¹ ^ (1 + 1) * twistedCosecSum (3 * k) (k : ℤ) (1 / 2) (1 + 1)) =
        (Complex.exp (Real.pi * Complex.I / 3) * Complex.exp (-Real.pi * Complex.I / 3)) *
          twistedCosecSum (3 * k) (k : ℤ) (1 / 2) 2 by norm_num; ring, hce, one_mul] at hmul
    rw [hmul]; ring
  have h := sum_third_root_eq_mul_twistedCosecSum hk 2
  rw [show 2 * 2 = 4 by norm_num] at h
  rw [h, hsum2]; push_cast; ring

private lemma cosecRecCoeff_three_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    cosecRecCoeff (3 * k) (k : ℤ) 0 = -((3 * (k : ℂ) ^ 2 + 1) / (18 * (k : ℂ))) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec := cosecRecCoeff_recurrence (m := 3 * k) (by omega) (k : ℤ) 0
  rw [Finset.sum_range_one, remMod_of_lt (by omega : k < 3 * k)] at hrec
  obtain ⟨ha1, ha2, _, hb1, hb2, _, _⟩ := cheb_three_mul_evals k
  simp only [Nat.sub_zero, zero_add] at hrec
  rw [ha1, ha2, hb1, hb2] at hrec
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkC) : 9 * (k : ℂ) ^ 2 ≠ 0)
  rw [hrec]; push_cast; field_simp [hkC]; ring

private lemma sum_Ico_three_mul_cos_eq_re {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 (3 * k),
        (Real.sin ((j : ℝ) * Real.pi / (3 * (k : ℝ))))⁻¹ ^ (2 * n) *
          Real.cos (2 * Real.pi * (j : ℝ) / 3) =
      (((3 * k : ℕ) : ℂ) * untwistedCosecSum (3 * k) (k : ℤ) n).re := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [untwistedCosecSum_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    one_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (j : ℝ) * Real.pi / ((3 * k : ℕ) : ℝ) = (j : ℝ) * Real.pi / (3 * (k : ℝ)) by
      push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (j : ℂ) / ((3 * k : ℕ) : ℂ) =
      ((2 * Real.pi * (j : ℝ) / 3 : ℝ) : ℂ) * Complex.I by push_cast; field_simp [hkC],
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Section 4 Example 2 (`line 814`)**: for `1 ≤ k`,
`∑_{j=1}^{3k-1} csc^2(jπ/(3k)) cos(2π j / 3) = -k^2 - 1 / 3`. -/
theorem sum_csc_sq_cos_two_pi_div_three {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 (3 * k),
        (Real.sin ((j : ℝ) * Real.pi / (3 * (k : ℝ))))⁻¹ ^ 2 *
          Real.cos (2 * Real.pi * (j : ℝ) / 3) =
      -(k : ℝ) ^ 2 - 1 / 3 := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : untwistedCosecSum (3 * k) (k : ℤ) 1 = 2 * cosecRecCoeff (3 * k) (k : ℤ) 0 := by
    rw [cosecRecCoeff_def]; norm_num; ring
  have hsum1 : ((3 * k : ℕ) : ℂ) * untwistedCosecSum (3 * k) (k : ℤ) 1 =
      ((-(k : ℝ) ^ 2 - 1 / 3 : ℝ) : ℂ) := by
    rw [h2, cosecRecCoeff_three_mul_zero hk]; push_cast; field_simp [hkC]; ring
  have hre := sum_Ico_three_mul_cos_eq_re hk 1
  simp only [mul_one] at hre
  rw [hre, hsum1, Complex.ofReal_re]

/-- **Section 1 & Section 4 Example 2 (`\label{eq: sum csc to 4}`, lines 320, 817)**: for `1 ≤ k`,
`∑_{j=1}^{3k-1} csc^4(jπ/(3k)) cos(2π j / 3) = -(1 / 45) (39 k^4 + 30 k^2 + 11)`. -/
theorem sum_csc_pow_four_cos_two_pi_div_three {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 (3 * k),
        (Real.sin ((j : ℝ) * Real.pi / (3 * (k : ℝ))))⁻¹ ^ 4 *
          Real.cos (2 * Real.pi * (j : ℝ) / 3) =
      -(1 / 45 : ℝ) * (39 * (k : ℝ) ^ 4 + 30 * (k : ℝ) ^ 2 + 11) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrec1 := cosecRecCoeff_recurrence (m := 3 * k) (by omega) (k : ℤ) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, remMod_of_lt (by omega : k < 3 * k)] at hrec1
  obtain ⟨ha1, ha2, ha3, _, _, hb12, hb22⟩ := cheb_three_mul_evals k
  simp only [Nat.sub_zero, Nat.sub_self] at hrec1
  rw [ha1, ha2, ha3, hb12, hb22, cosecRecCoeff_three_mul_zero hk] at hrec1
  have hc1 : cosecRecCoeff (3 * k) (k : ℤ) 1 =
      (39 * (k : ℂ) ^ 4 + 30 * (k : ℂ) ^ 2 + 11) / (540 * (k : ℂ)) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hkC) : 9 * (k : ℂ) ^ 2 ≠ 0)
    have hlin : 9 * (k : ℂ) ^ 2 * cosecRecCoeff (3 * k) (k : ℤ) 1 =
        (k : ℂ) * (4 * (k : ℂ) ^ 2 - 1) * (4 * (k : ℂ) ^ 2 - 4) / 15 +
          (k : ℂ) * ((k : ℂ) ^ 2 - 1) * ((k : ℂ) ^ 2 - 4) / 30 -
          (k : ℂ) ^ 2 * (9 * (k : ℂ) ^ 2 - 1) * (9 * (k : ℂ) ^ 2 - 4) / 10 / ((3 * k : ℕ) : ℂ) -
          3 / 2 * (k : ℂ) ^ 2 * (9 * (k : ℂ) ^ 2 - 1) *
            -((3 * (k : ℂ) ^ 2 + 1) / (18 * (k : ℂ))) := by linear_combination hrec1
    rw [hlin]; push_cast; field_simp [hkC]; ring
  have h4 : untwistedCosecSum (3 * k) (k : ℤ) 2 = -4 * cosecRecCoeff (3 * k) (k : ℤ) 1 := by
    rw [cosecRecCoeff_def]; norm_num; ring
  have hsum2 : ((3 * k : ℕ) : ℂ) * untwistedCosecSum (3 * k) (k : ℤ) 2 =
      ((-(1 / 45 : ℝ) * (39 * (k : ℝ) ^ 4 + 30 * (k : ℝ) ^ 2 + 11) : ℝ) : ℂ) := by
    rw [h4, hc1]; push_cast; field_simp [hkC]; ring
  have hre := sum_Ico_three_mul_cos_eq_re hk 2
  rw [show 2 * 2 = 4 by norm_num] at hre
  rw [hre, hsum2, Complex.ofReal_re]

end Examples

/-! ### Section 7: Secant Generating Functions & Untwisted Secant Corollary -/

section SecantGenFuns

/-- Existence of a positive radius `ρ > 0` strictly below all `cos^2(π(j + α)/m)` for `1 ≤ m`
and `α - m / 2 ∉ ℤ`. -/
theorem exists_pos_lt_cos_sq {m : ℕ} (hm : 1 ≤ m) {α : ℝ}
    (hα : ∀ k : ℤ, (k : ℝ) ≠ α - (m : ℝ) / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ j ∈ Finset.range m, ρ < Real.cos (Real.pi * ((j : ℝ) + α) / m) ^ 2 := by
  simpa only [sin_sq_add_shift_eq_cos_sq hm] using exists_pos_lt_sin_sq hm hα

/-- **Twisted secant generating series** (`line 356`): for `1 ≤ m`, `α - m / 2 ∉ ℤ`, and
`‖s‖ < cos^2(π(j + α)/m)` for all `j < m`, the power series with coefficients
`twistedSecSum m r α (n + 1)` sums to `secGenRat m r α s`. -/
theorem hasSum_secGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (hα : ∀ k : ℤ, (k : ℝ) ≠ α - (m : ℝ) / 2) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < Real.cos (Real.pi * ((j : ℝ) + α) / m) ^ 2) :
    HasSum (fun n : ℕ ↦ twistedSecSum m r α (n + 1) * s ^ n) (secGenRat m r α s) := by
  simp_rw [twistedSecSum_eq_twistedCosecSum hm]; rw [secGenRat_eq_cosecGenRat hm]
  exact hasSum_cosecGenRat hm r hα fun j hj ↦ (sin_sq_add_shift_eq_cos_sq hm α j).symm ▸ hs j hj

/-- Absolute summability of the twisted secant generating series inside its disk of convergence
(`line 353`). -/
theorem summable_norm_secGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (hα : ∀ k : ℤ, (k : ℝ) ≠ α - (m : ℝ) / 2) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < Real.cos (Real.pi * ((j : ℝ) + α) / m) ^ 2) :
    Summable (fun n : ℕ ↦ ‖twistedSecSum m r α (n + 1) * s ^ n‖) := by
  simp_rw [twistedSecSum_eq_twistedCosecSum hm]
  exact summable_norm_cosecGenRat hm r hα fun j hj ↦
    (sin_sq_add_shift_eq_cos_sq hm α j).symm ▸ hs j hj

/-- Uniform convergence of the twisted secant generating series on every closed subdisk
`closedBall 0 ρ` strictly inside the poles (`line 352`). -/
theorem tendstoUniformlyOn_secGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) {α : ℝ}
    (hα : ∀ k : ℤ, (k : ℝ) ≠ α - (m : ℝ) / 2) {ρ : ℝ}
    (hρ : ∀ j ∈ Finset.range m, ρ < Real.cos (Real.pi * ((j : ℝ) + α) / m) ^ 2) :
    TendstoUniformlyOn
      (fun N s ↦ ∑ n ∈ Finset.range N, twistedSecSum m r α (n + 1) * s ^ n)
      (secGenRat m r α) atTop (Metric.closedBall (0 : ℂ) ρ) := by
  simp_rw [twistedSecSum_eq_twistedCosecSum hm]
  rw [show secGenRat m r α = cosecGenRat m r (α - (m : ℝ) / 2) from
    funext (secGenRat_eq_cosecGenRat hm r α)]
  exact tendstoUniformlyOn_cosecGenRat hm r hα fun j hj ↦
    (sin_sq_add_shift_eq_cos_sq hm α j).symm ▸ hρ j hj

/-- Global meromorphy of `secGenRat m r α` on `ℂ` (`line 353`). -/
theorem meromorphic_secGenRat {m : ℕ} (hm : 1 ≤ m) (r : ℤ) (α : ℝ) :
    Meromorphic (secGenRat m r α) := by
  rw [show secGenRat m r α = cosecGenRat m r (α - (m : ℝ) / 2) from
    funext (secGenRat_eq_cosecGenRat hm r α)]
  exact meromorphic_cosecGenRat m r (α - (m : ℝ) / 2)

/-- **Untwisted secant generating series for odd `m`** (`line 359`): for `1 ≤ m`, odd `m`, and
`‖s‖ < cos^2(jπ/m)` for all `j < m`, `∑_{n=0}^∞ S_{m,r}(n+1) s^n = secGenRat m r 0 s`. -/
theorem hasSum_untwistedSec_odd {m : ℕ} (hm : 1 ≤ m) (hm_odd : ¬ Even m) (r : ℤ) {s : ℂ}
    (hs : ∀ j ∈ Finset.range m, ‖s‖ < Real.cos (Real.pi * (j : ℝ) / m) ^ 2) :
    HasSum (fun n : ℕ ↦ untwistedSecSum m r (n + 1) * s ^ n) (secGenRat m r 0 s) := by
  have hα : ∀ k : ℤ, (k : ℝ) ≠ 0 - (m : ℝ) / 2 := fun k hk ↦ by
    have hm_int : 2 * (-k) = (m : ℤ) := by
      exact_mod_cast show (2 * ((-k : ℤ) : ℝ)) = m by push_cast; linarith
    exact hm_odd ⟨(-k).toNat, by omega⟩
  simp_rw [untwistedSecSum_of_odd hm_odd]
  exact hasSum_secGenRat hm r hα fun j hj ↦ by simpa only [add_zero] using hs j hj

/-- **Untwisted secant generating series for even `m` (repaired)** (`lines 360–362`): for `1 ≤ m`,
even `m`, and `s ≠ 0` with `‖s‖ < sin^2(jπ/m)` for `1 ≤ j < m`,
`∑_{n=0}^∞ S_{m,r}(n+1) s^n = (-1)^r * cosecGenRatUntwisted m r s`. -/
theorem hasSum_untwistedSec_even {m : ℕ} (hm : 1 ≤ m) (hm_even : Even m) (r : ℤ) {s : ℂ}
    (hs_ne : s ≠ 0)
    (hs : ∀ j ∈ Finset.Ico 1 m, ‖s‖ < Real.sin ((j : ℝ) * Real.pi / m) ^ 2) :
    HasSum (fun n : ℕ ↦ untwistedSecSum m r (n + 1) * s ^ n)
      ((-1 : ℂ) ^ r * cosecGenRatUntwisted m r s) := by
  simp_rw [untwistedSecSum_of_even_eq_neg_one_pow_mul hm_even, mul_assoc]
  exact (hasSum_cosecGenRatUntwisted hm r hs_ne hs).mul_left ((-1 : ℂ) ^ r)

/-- **Erratum #4 (`line 360`)**: disproves the source claim `S_{m,r}(n) = C_{m,r}(n)` for even
`m > 1` and `|r| < m` at the witness `m = 2`, `r = 1`, `n = 1` (the true identity includes
`(-1)^r`). -/
theorem not_untwistedSecSum_even_eq_untwistedCosecSum :
    ¬ (∀ (m : ℕ), 1 < m → Even m → ∀ (r : ℤ), -(m : ℤ) < r → r < m → ∀ (n : ℕ), 1 ≤ n →
      untwistedSecSum m r n = untwistedCosecSum m r n) := by
  intro h
  have heq := h 2 (by omega) ⟨1, rfl⟩ 1 (by omega) (by omega) 1 le_rfl
  have hS : untwistedSecSum 2 1 1 = 1 / 2 := by
    rw [untwistedSecSum_def, show (Finset.range 2).filter (fun j ↦ 2 * j ≠ 2) = {0} by decide,
      Finset.sum_singleton]; norm_num
  have hC : untwistedCosecSum 2 1 1 = -(1 / 2) := by
    rw [untwistedCosecSum_def, show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton,
      show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 : ℕ) : ℂ) /
          ((2 : ℕ) : ℂ) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    norm_num [show ((1 : ℕ) : ℝ) * Real.pi / 2 = Real.pi / 2 by ring, Real.sin_pi_div_two]
  rw [hS, hC] at heq; norm_num at heq

end SecantGenFuns

end

end Papers.arxiv_2305_00202
