module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.TimeWindow
public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve

import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# Struve Series and Explicit Window Fourier Transforms

Formalization of the modified Struve series expansion and the
explicit Fourier transforms of `φ_sinh` and `φ_cKB` from Section 4 of
Kircheis, Potts, and Tasche, *On numerical realizations of Shannon's sampling theorem*
(`arXiv:2306.17594`), under standard Lean axioms.

## Main declarations

* Modified Struve function series and integral identities:
  `modStruveL_zero_eq_series`, `besselI_zero_sub_modStruveL_zero_eq_integral`
* Explicit window Fourier transforms:
  `sinhWindowFT_eq_re_bochnerFourier`, `sinhWindow_fourierTransform`, `cKBWindow_fourierTransform`
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. Series, Struve `𝐋_0`, and Fourier Transforms of `φ_sinh` and `φ_cKB` -/

private lemma integral_cos_pow_mul_sin_pow_succ_step (p q : ℕ) :
    ((p + q + 2 : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q =
      ((p + 1 : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ q := by
  let u : ℝ → ℝ := fun θ ↦ Real.cos θ ^ (p + 1)
  let v : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (q + 1) / (q + 1 : ℝ)
  let u' : ℝ → ℝ := fun θ ↦ -((p + 1 : ℝ) * Real.cos θ ^ p * Real.sin θ)
  let v' : ℝ → ℝ := fun θ ↦ Real.cos θ * Real.sin θ ^ q
  have hq1 : (q + 1 : ℝ) ≠ 0 := by positivity
  have hu : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt u (u' θ) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_cos θ).pow (p + 1)
    convert h1 using 1
    dsimp only [u', Nat.add_sub_cancel]
    push_cast; ring
  have hv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 := ((Real.hasDerivAt_sin θ).pow (q + 1)).div_const (q + 1 : ℝ)
    convert h1 using 1
    dsimp only [v', Nat.add_sub_cancel]
    push_cast; field_simp [hq1]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((by continuity : Continuous u').intervalIntegrable _ _)
    ((by continuity : Continuous v').intervalIntegrable _ _)
  have hbdy : u (Real.pi / 2) * v (Real.pi / 2) - u 0 * v 0 = 0 := by
    dsimp only [u, v]
    simp
  rw [hbdy] at hibp
  have hlhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), u θ * v' θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [u, v']
    ring
  have hrhs : (∫ θ in (0 : ℝ)..(Real.pi / 2), u' θ * v θ) =
      -((p + 1 : ℝ) / (q + 1 : ℝ)) *
        ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ q) -
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q)) := by
    have hrew : (fun θ : ℝ ↦ u' θ * v θ) = fun θ : ℝ ↦
        -((p + 1 : ℝ) / (q + 1 : ℝ)) *
          (Real.cos θ ^ p * Real.sin θ ^ q - Real.cos θ ^ (p + 2) * Real.sin θ ^ q) := by
      ext θ
      dsimp only [u', v]
      have hsin2 : Real.sin θ ^ (q + 1) * Real.sin θ =
          Real.sin θ ^ q * (1 - Real.cos θ ^ 2) := by
        have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        calc Real.sin θ ^ (q + 1) * Real.sin θ
            = Real.sin θ ^ q * Real.sin θ ^ 2 := by ring
          _ = Real.sin θ ^ q * (1 - Real.cos θ ^ 2) := by rw [hsc]
      calc -((p + 1 : ℝ) * Real.cos θ ^ p * Real.sin θ) *
            (Real.sin θ ^ (q + 1) / (q + 1 : ℝ))
          = -((p + 1 : ℝ) / (q + 1 : ℝ)) *
              (Real.cos θ ^ p * (Real.sin θ ^ (q + 1) * Real.sin θ)) := by ring
        _ = -((p + 1 : ℝ) / (q + 1 : ℝ)) *
              (Real.cos θ ^ p * (Real.sin θ ^ q * (1 - Real.cos θ ^ 2))) := by rw [hsin2]
        _ = -((p + 1 : ℝ) / (q + 1 : ℝ)) *
              (Real.cos θ ^ p * Real.sin θ ^ q - Real.cos θ ^ (p + 2) * Real.sin θ ^ q) := by
            ring
    rw [hrew, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub
        ((by continuity : Continuous fun x : ℝ ↦ Real.cos x ^ p * Real.sin x ^ q).intervalIntegrable
          _ _)
        ((by continuity :
          Continuous fun x : ℝ ↦ Real.cos x ^ (p + 2) * Real.sin x ^ q).intervalIntegrable _ _)]
  rw [hlhs, hrhs] at hibp
  have hmul : (q + 1 : ℝ) * (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q) =
      (q + 1 : ℝ) * (0 - -((p + 1 : ℝ) / (q + 1 : ℝ)) *
        ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ q) -
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q))) :=
    congrArg ((q + 1 : ℝ) * ·) hibp
  have hcancel : (q + 1 : ℝ) * (0 - -((p + 1 : ℝ) / (q + 1 : ℝ)) *
      ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ q) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q))) =
      (p + 1 : ℝ) * ((∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ q) -
        (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (p + 2) * Real.sin θ ^ q)) := by
    field_simp [hq1]; ring
  rw [hcancel] at hmul
  linarith

private lemma integral_cos_odd_mul_sin_even (a b : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * a + 1) * Real.sin θ ^ (2 * b)) =
      ((2 : ℝ) ^ (2 * a) * (a.factorial : ℝ) * ((a + b).factorial : ℝ) *
        ((2 * b).factorial : ℝ)) /
        ((b.factorial : ℝ) * ((2 * a + 2 * b + 1).factorial : ℝ)) := by
  induction a with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_one, pow_zero, one_mul, Nat.factorial_zero,
      Nat.cast_one]
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
        HasDerivAt (fun x : ℝ ↦ Real.sin x ^ (2 * b + 1) / (2 * b + 1 : ℝ))
          (Real.cos θ * Real.sin θ ^ (2 * b)) θ := by
      intro θ _
      have h1 := ((Real.hasDerivAt_sin θ).pow (2 * b + 1)).div_const (2 * b + 1 : ℝ)
      convert h1 using 1
      simp only [Nat.add_sub_cancel]; push_cast; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by continuity : Continuous fun x : ℝ ↦ Real.cos x * Real.sin x ^ (2 * b)).intervalIntegrable
        _ _)]
    simp only [Real.sin_pi_div_two, one_pow, Real.sin_zero, ne_eq, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_div, sub_zero]
    have hfac : ((2 * b + 1).factorial : ℝ) = ((2 * b + 1 : ℝ)) * ((2 * b).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    field_simp
  | succ a ih =>
    have hstep := integral_cos_pow_mul_sin_pow_succ_step (2 * a + 1) (2 * b)
    have hrew1 : 2 * a + 1 + 2 = 2 * (a + 1) + 1 := by omega
    rw [hrew1] at hstep
    push_cast at hstep
    have hden : ((2 * a + 1 + 2 * b + 2 : ℝ)) ≠ 0 := by positivity
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * (a + 1) + 1) * Real.sin θ ^ (2 * b)) =
        (((2 * a + 1 + 1 : ℝ) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * a + 1) * Real.sin θ ^ (2 * b))) /
          (2 * a + 1 + 2 * b + 2 : ℝ)) := by
      rw [eq_div_iff hden, mul_comm]; exact hstep
    rw [heq, ih]
    have hf1 : ((a + 1).factorial : ℝ) = ((a + 1 : ℝ)) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf2 : ((a + 1 + b).factorial : ℝ) = ((a + b + 1 : ℝ)) * ((a + b).factorial : ℝ) := by
      have : a + 1 + b = (a + b) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hf3 : ((2 * (a + 1) + 2 * b + 1).factorial : ℝ) =
        ((2 * a + 2 * b + 3 : ℝ)) * ((2 * a + 2 * b + 2 : ℝ)) *
          ((2 * a + 2 * b + 1).factorial : ℝ) := by
      have : 2 * (a + 1) + 2 * b + 1 = ((2 * a + 2 * b + 1) + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3, show 2 * (a + 1) = 2 * a + 2 by omega, pow_add]
    field_simp
    ring

private lemma integral_cos_even_succ_mul_sin_even (a b : ℕ) :
    (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * a + 2) * Real.sin θ ^ (2 * b)) =
      (Real.pi / 4) * (((2 * a + 1).factorial : ℝ) * ((2 * b).factorial : ℝ)) /
        ((2 : ℝ) ^ (2 * (a + b)) * (a.factorial : ℝ) * (b.factorial : ℝ) *
          ((a + b + 1).factorial : ℝ)) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul]
    induction b with
    | zero =>
      simp only [Nat.mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
        Nat.factorial_one, div_one]
      have hcos2 : ∀ θ : ℝ, Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
        intro θ; linarith [Real.cos_two_mul θ, Real.sin_sq_add_cos_sq θ]
      have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * x) / 4) (Real.cos θ ^ 2) θ := by
        intro θ _
        have h1 := ((hasDerivAt_id θ).div_const 2).add
          (((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).div_const 4)
        have h2 : (fun x : ℝ ↦ x / 2 + Real.sin (2 * x) / 4) =
            (fun x : ℝ ↦ id x / 2) + fun x : ℝ ↦ (Real.sin ∘ HMul.hMul 2) x / 4 := by
          ext x; simp
        rw [h2]
        convert h1 using 1
        rw [hcos2 θ]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by continuity : Continuous fun x : ℝ ↦ Real.cos x ^ 2).intervalIntegrable _ _)]
      have hpi2 : 2 * (Real.pi / 2) = Real.pi := by ring
      simp [hpi2]
      ring
    | succ b ihb =>
      have hstep := integral_cos_pow_mul_sin_pow_succ_step 0 (2 * (b + 1))
      simp only [zero_add, pow_zero, one_mul] at hstep
      push_cast at hstep
      have hstep0 := integral_cos_pow_mul_sin_pow_succ_step 0 (2 * b)
      simp only [zero_add, pow_zero, one_mul] at hstep0
      push_cast at hstep0
      have hrew_b : 2 * (b + 1) = 2 * b + 2 := by omega
      have hsplit : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * b + 2)) =
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * b)) -
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ (2 * b)) := by
        rw [← intervalIntegral.integral_sub
          ((by continuity : Continuous fun θ : ℝ ↦ Real.sin θ ^ (2 * b)).intervalIntegrable _ _)
          ((by continuity :
            Continuous fun θ : ℝ ↦ Real.cos θ ^ 2 * Real.sin θ ^ (2 * b)).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq θ]
        calc Real.sin θ ^ (2 * b + 2)
            = Real.sin θ ^ (2 * b) * Real.sin θ ^ 2 := by ring
          _ = Real.sin θ ^ (2 * b) * (1 - Real.cos θ ^ 2) := by rw [hsc]
          _ = Real.sin θ ^ (2 * b) - Real.cos θ ^ 2 * Real.sin θ ^ (2 * b) := by ring
      have hden : ((2 * (b + 1) + 2 : ℝ)) ≠ 0 := by positivity
      have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.cos θ ^ 2 * Real.sin θ ^ (2 * (b + 1))) =
          (((2 * b + 1 : ℝ) *
            (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ (2 * b))) /
            (2 * (b + 1) + 2 : ℝ)) := by
        rw [eq_div_iff hden, mul_comm]
        have h1 : (2 * (b + 1) + 2 : ℝ) *
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 2 * Real.sin θ ^ (2 * (b + 1)) =
            ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (2 * b + 2) := by
          rw [← hrew_b]; linarith
        rw [h1, hsplit]
        linarith
      rw [heq, ihb]
      have hf1 : ((2 * (b + 1)).factorial : ℝ) =
          ((2 * b + 2 : ℝ)) * ((2 * b + 1 : ℝ)) * ((2 * b).factorial : ℝ) := by
        have : 2 * (b + 1) = ((2 * b) + 1) + 1 := by omega
        rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      have hf2 : ((b + 1).factorial : ℝ) = ((b + 1 : ℝ)) * (b.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hf3 : ((b + 1 + 1).factorial : ℝ) = ((b + 2 : ℝ)) * ((b + 1).factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hf1, hf2, hf3, hf2, show 2 * (b + 1) = 2 * b + 2 by omega, pow_add]
      field_simp
      ring
  | succ a iha =>
    have hstep := integral_cos_pow_mul_sin_pow_succ_step (2 * a + 2) (2 * b)
    have hrew1 : 2 * a + 2 + 2 = 2 * (a + 1) + 2 := by omega
    rw [hrew1] at hstep
    push_cast at hstep
    have hden : ((2 * a + 2 + 2 * b + 2 : ℝ)) ≠ 0 := by positivity
    have heq : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * (a + 1) + 2) * Real.sin θ ^ (2 * b)) =
        (((2 * a + 2 + 1 : ℝ) *
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * a + 2) * Real.sin θ ^ (2 * b))) /
          (2 * a + 2 + 2 * b + 2 : ℝ)) := by
      rw [eq_div_iff hden, mul_comm]; exact hstep
    rw [heq, iha b]
    have hf1 : ((2 * (a + 1) + 1).factorial : ℝ) =
        ((2 * a + 3 : ℝ)) * ((2 * a + 2 : ℝ)) * ((2 * a + 1).factorial : ℝ) := by
      have : 2 * (a + 1) + 1 = ((2 * a + 1) + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hf2 : ((a + 1).factorial : ℝ) = ((a + 1 : ℝ)) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf3 : ((a + 1 + b + 1).factorial : ℝ) =
        ((a + b + 2 : ℝ)) * ((a + b + 1).factorial : ℝ) := by
      have : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    rw [hf1, hf2, hf3, show 2 * (a + 1 + b) = 2 * (a + b) + 2 by omega, pow_add]
    field_simp
    ring

private lemma hasSum_sinh_series (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (Real.sinh x) := by
  have hp : HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hn : HasSum (fun n : ℕ ↦ (-x) ^ n / (n.factorial : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hdiff : HasSum (fun n : ℕ ↦ (x ^ n - (-x) ^ n) / (2 * (n.factorial : ℝ))) (Real.sinh x) := by
    have h1 := (hp.sub hn).div_const 2
    rw [← Real.sinh_eq] at h1
    refine h1.congr_fun fun n ↦ ?_
    ring
  have hodd : ∀ k : ℕ, (x ^ (2 * k + 1) - (-x) ^ (2 * k + 1)) / (2 * ((2 * k + 1).factorial : ℝ)) =
      x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    intro k
    rw [Odd.neg_pow ⟨k, rfl⟩]
    ring
  have heven : ∀ k : ℕ,
      (x ^ (2 * k) - (-x) ^ (2 * k)) / (2 * ((2 * k).factorial : ℝ)) = 0 := by
    intro k
    have hk2 : 2 * k = k + k := by omega
    rw [hk2, Even.neg_pow ⟨k, rfl⟩]
    ring
  have hsum_even : HasSum (fun k : ℕ ↦
      (x ^ (2 * k) - (-x) ^ (2 * k)) / (2 * ((2 * k).factorial : ℝ))) 0 :=
    (hasSum_zero).congr_fun heven
  have hsum_odd : Summable (fun k : ℕ ↦
      (x ^ (2 * k + 1) - (-x) ^ (2 * k + 1)) / (2 * ((2 * k + 1).factorial : ℝ))) :=
    hdiff.summable.comp_injective (fun a b h ↦ by omega)
  have huniq := hdiff.unique (hsum_even.even_add_odd hsum_odd.hasSum)
  rw [zero_add] at huniq
  rw [huniq]
  exact hsum_odd.hasSum.congr_fun fun k ↦ (hodd k).symm

private lemma hasSum_cos_series (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)) (Real.cos x) := by
  have hexp : HasSum (fun n : ℕ ↦ ((x : ℂ) * Complex.I) ^ n / (n.factorial : ℂ))
      (Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have hre : HasSum (fun n : ℕ ↦ (((x : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).re)
      (Real.cos x) := by
    have h1 := Complex.reCLM.hasSum hexp
    have hcos : (Complex.exp ((x : ℂ) * Complex.I)).re = Real.cos x := by
      rw [Complex.exp_ofReal_mul_I]; simp [Complex.cos_ofReal_re]
    simpa [hcos] using h1
  have heven : ∀ k : ℕ,
      (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re =
        (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro k
    rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re]
    ring
  have hodd : ∀ k : ℕ,
      (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re = 0 := by
    intro k
    rw [pow_succ, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.mul_re, Complex.mul_im]
  have hsum_even : Summable (fun k : ℕ ↦
      (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).re) :=
    hre.summable.comp_injective (fun a b h ↦ by omega)
  have hsum_odd : HasSum (fun k : ℕ ↦
      (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).re) 0 :=
    (hasSum_zero).congr_fun hodd
  have huniq := hre.unique (hsum_even.hasSum.even_add_odd hsum_odd)
  rw [add_zero] at huniq
  rw [huniq]
  exact hsum_even.hasSum.congr_fun fun k ↦ (heven k).symm

private lemma hasSum_sin_series (x : ℝ) :
    HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (Real.sin x) := by
  have hexp : HasSum (fun n : ℕ ↦ ((x : ℂ) * Complex.I) ^ n / (n.factorial : ℂ))
      (Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp _
  have him : HasSum (fun n : ℕ ↦ (((x : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).im)
      (Real.sin x) := by
    have h1 := Complex.imCLM.hasSum hexp
    have hsin : (Complex.exp ((x : ℂ) * Complex.I)).im = Real.sin x := by
      rw [Complex.exp_ofReal_mul_I]; simp [Complex.sin_ofReal_re]
    simpa [hsin] using h1
  have heven : ∀ k : ℕ,
      (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).im = 0 := by
    intro k
    rw [mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_natCast, Complex.div_ofReal_im]
  have hodd : ∀ k : ℕ,
      (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im =
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
    intro k
    rw [pow_succ, mul_pow, pow_mul Complex.I 2 k, Complex.I_sq]
    simp [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.mul_im]
    ring
  have hsum_even : HasSum (fun k : ℕ ↦
      (((x : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)).im) 0 :=
    (hasSum_zero).congr_fun heven
  have hsum_odd : Summable (fun k : ℕ ↦
      (((x : ℂ) * Complex.I) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℂ)).im) :=
    him.summable.comp_injective (fun a b h ↦ by omega)
  have huniq := him.unique (hsum_even.even_add_odd hsum_odd.hasSum)
  rw [zero_add] at huniq
  rw [huniq]
  exact hsum_odd.hasSum.congr_fun fun k ↦ (hodd k).symm

private lemma doubleFactorial_two_mul (k : ℕ) :
    ((2 * k).doubleFactorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k) + 2 := by omega
    rw [h2, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    push_cast
    rw [ih, pow_succ]
    ring

/-- Power-series expansion of the modified Struve function
`𝐋_0(x) = (2 x / π) ∑_{k = 0}^{∞} x^{2k} / ((2k + 1)!!)^2`. -/
theorem modStruveL_zero_eq_series (x : ℝ) :
    HasSum (fun k : ℕ ↦ (2 * x / Real.pi) * x ^ (2 * k) /
      ((Nat.doubleFactorial (2 * k + 1) : ℝ) ^ 2)) (Real.modStruveL 0 x) := by
  rw [Real.modStruveL_zero_eq_intervalIntegral]
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let F : ℕ → ℝ → ℝ := fun k s ↦
    (x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) * Real.cos s ^ (2 * k + 1)
  have hdom_sum : Summable (fun k : ℕ ↦ |x| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) :=
    (hasSum_sinh_series |x|).summable
  have hdom : HasSum (fun k : ℕ ↦ ∫ s in (0 : ℝ)..(Real.pi / 2), F k s)
      (∫ s in (0 : ℝ)..(Real.pi / 2), Real.sinh (x * Real.cos s)) := by
    simp_rw [intervalIntegral.integral_of_le hpi2]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |x| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))
      (fun k ↦ (by continuity : Continuous (F k)).aestronglyMeasurable)
      (fun k ↦ .of_forall fun s ↦ ?_)
      (.of_forall fun _ ↦ hdom_sum)
      (integrableOn_const (by simp [Real.volume_Ioc]))
      (.of_forall fun s ↦ ?_)
    · dsimp only [F]
      have hfac_pos : (0 : ℝ) < (((2 * k + 1).factorial : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos, abs_pow]
      have hcos_le : |Real.cos s| ^ (2 * k + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s)
      nlinarith [show (0 : ℝ) ≤ |x| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) by positivity]
    · have hs := hasSum_sinh_series (x * Real.cos s)
      refine hs.congr_fun fun k ↦ ?_
      dsimp only [F]
      rw [mul_pow, div_mul_eq_mul_div]
  have hmul := hdom.mul_left (2 / Real.pi)
  refine hmul.congr_fun fun k ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul]
  have hint := integral_cos_odd_mul_sin_even k 0
  simp only [Nat.mul_zero, pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one] at hint
  rw [hint]
  have hfac := Nat.factorial_eq_mul_doubleFactorial (2 * k)
  have hfac_cast : ((2 * k + 1).factorial : ℝ) =
      ((2 * k + 1).doubleFactorial : ℝ) * ((2 * k).doubleFactorial : ℝ) := by
    exact_mod_cast hfac
  have h2k := doubleFactorial_two_mul k
  have hne1 : ((2 * k + 1).doubleFactorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hne2 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  rw [hfac_cast, h2k, pow_succ]
  field_simp [hne1, hne2, Real.pi_ne_zero]
  ring

/-- Integral representation `I_0(x) - 𝐋_0(x) = (2 / π) ∫_0^{π/2} exp(-x cos s) ds`. -/
theorem besselI_zero_sub_modStruveL_zero_eq_integral (x : ℝ) :
    Real.besselI 0 x - Real.modStruveL 0 x =
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-x * Real.cos s) := by
  have hI0 : Real.besselI 0 x =
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cosh (x * Real.cos s) := by
    have hfull := Real.integral_exp_mul_cos_mul_cos x 0
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hfull
    have hsplit : (∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ)) =
        (∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (x * Real.cos θ)) +
          (∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by continuity : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable
          _ _)
        ((by continuity : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable
          _ _)).symm
    have hneg : (∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (x * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ) := by
      have h := intervalIntegral.integral_comp_neg
        (fun θ : ℝ ↦ Real.exp (x * Real.cos θ)) (a := (0 : ℝ)) (b := Real.pi)
      simpa using h.symm
    have h0pi : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ)) =
        2 * ∫ s in (0 : ℝ)..(Real.pi / 2), Real.cosh (x * Real.cos s) := by
      have hmid : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos θ)) =
          (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (x * Real.cos s)) +
            (∫ s in (Real.pi / 2)..Real.pi, Real.exp (x * Real.cos s)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((by continuity : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable
            _ _)
          ((by continuity : Continuous fun θ : ℝ ↦ Real.exp (x * Real.cos θ)).intervalIntegrable
            _ _)).symm
      have hrefl : (∫ s in (Real.pi / 2)..Real.pi, Real.exp (x * Real.cos s)) =
          ∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-(x * Real.cos s)) := by
        calc ∫ s in (Real.pi / 2)..Real.pi, Real.exp (x * Real.cos s)
            = ∫ s in (Real.pi / 2)..Real.pi, Real.exp (-(x * Real.cos (Real.pi - s))) :=
              intervalIntegral.integral_congr fun s _ ↦ by rw [Real.cos_pi_sub]; ring_nf
          _ = ∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-(x * Real.cos s)) := by
              have h := intervalIntegral.integral_comp_sub_left
                (fun s : ℝ ↦ Real.exp (-(x * Real.cos s))) Real.pi
                (a := Real.pi / 2) (b := Real.pi)
              have ha : Real.pi - Real.pi = 0 := sub_self _
              have hb : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
              rwa [ha, hb] at h
      rw [hmid, hrefl, ← intervalIntegral.integral_add
        ((by continuity : Continuous fun s : ℝ ↦ Real.exp (x * Real.cos s)).intervalIntegrable _ _)
        ((by continuity :
          Continuous fun s : ℝ ↦ Real.exp (-(x * Real.cos s))).intervalIntegrable _ _)]
      have hcosh : (fun s : ℝ ↦ Real.exp (x * Real.cos s) + Real.exp (-(x * Real.cos s))) =
          fun s : ℝ ↦ 2 * Real.cosh (x * Real.cos s) := by
        ext s; rw [Real.cosh_eq]; ring
      rw [hcosh, intervalIntegral.integral_const_mul]
    rw [hsplit, hneg, h0pi] at hfull
    have h4 : 4 * (∫ s in (0 : ℝ)..(Real.pi / 2), Real.cosh (x * Real.cos s)) =
        2 * Real.pi * Real.besselI 0 x := by linarith
    field_simp [Real.pi_ne_zero]
    linarith
  rw [hI0, Real.modStruveL_zero_eq_intervalIntegral, ← mul_sub, ← intervalIntegral.integral_sub
    ((by continuity : Continuous fun s : ℝ ↦ Real.cosh (x * Real.cos s)).intervalIntegrable _ _)
    ((by continuity : Continuous fun s : ℝ ↦ Real.sinh (x * Real.cos s)).intervalIntegrable _ _)]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [Real.cosh_sub_sinh]; ring_nf

private lemma hasSum_antidiagonal_of_hasSum {c : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {S : ℝ}
    (hg : HasSum g S) (hc : ∀ j : ℕ, HasSum (fun k : ℕ ↦ c j k) (g j))
    (hsumm : Summable (fun p : ℕ × ℕ ↦ c p.1 p.2)) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), c (n - k) k) S := by
  let e : ((n : ℕ) × Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun s ↦ (s.1 - s.2.1, s.2.1)
      invFun := fun p ↦ ⟨p.1 + p.2, ⟨p.2, Nat.lt_succ_of_le (Nat.le_add_left p.2 p.1)⟩⟩
      left_inv := fun ⟨n, ⟨k, hk⟩⟩ ↦ by
        refine Sigma.ext (by dsimp only; omega) ?_
        exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
      right_inv := fun ⟨j, k⟩ ↦ by
        ext
        · dsimp only; omega
        · rfl }
  let eProd : ((j : ℕ) × ℕ) ≃ ℕ × ℕ := Equiv.sigmaEquivProd ℕ ℕ
  have hsig_summ : Summable (fun p : (j : ℕ) × ℕ ↦ c p.1 p.2) :=
    eProd.summable_iff.mpr hsumm
  have hsig0 : HasSum (fun p : (j : ℕ) × ℕ ↦ c p.1 p.2) S :=
    HasSum.sigma_of_hasSum hg hc hsig_summ
  have hprod : HasSum (fun p : ℕ × ℕ ↦ c p.1 p.2) S :=
    eProd.hasSum_iff.mp hsig0
  have hsig : HasSum (fun s : (n : ℕ) × Fin (n + 1) ↦ c (s.1 - s.2.1) s.2.1) S :=
    e.hasSum_iff.mpr hprod
  refine hsig.sigma fun n ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ c (n - k) k) (n + 1)]
  exact hasSum_fintype _

private lemma summable_abs_cos_series (y : ℝ) :
    Summable (fun k : ℕ ↦ |y| ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
  refine ((hasSum_cos_series |y|).summable.norm).congr fun k ↦ ?_
  simp [Real.norm_eq_abs]

private lemma integral_cos_pow_mul_cos_sin_eq_series (p : ℕ) (y : ℝ) :
    HasSum (fun k : ℕ ↦
      ((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.sin θ ^ (2 * k))
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.cos (y * Real.sin θ)) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hdom : HasSum (fun k : ℕ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        (Real.cos θ ^ p * Real.sin θ ^ (2 * k)))
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ p * Real.cos (y * Real.sin θ)) := by
    simp_rw [intervalIntegral.integral_of_le hpi2]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |y| ^ (2 * k) / ((2 * k).factorial : ℝ))
      (fun k ↦ (by continuity : Continuous fun θ : ℝ ↦
        ((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          (Real.cos θ ^ p * Real.sin θ ^ (2 * k))).aestronglyMeasurable)
      (fun k ↦ .of_forall fun θ ↦ ?_)
      (.of_forall fun _ ↦ summable_abs_cos_series y)
      (integrableOn_const (by simp [Real.volume_Ioc]))
      (.of_forall fun θ ↦ ?_)
    · have hfac_pos : (0 : ℝ) < (((2 * k).factorial : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_pos hfac_pos, abs_mul, abs_pow, abs_pow]
      have hprod_le : |Real.cos θ| ^ p * |Real.sin θ| ^ (2 * k) ≤ 1 := by
        calc |Real.cos θ| ^ p * |Real.sin θ| ^ (2 * k)
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
              (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)) (by positivity) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [show (0 : ℝ) ≤ |y| ^ (2 * k) / ((2 * k).factorial : ℝ) by positivity]
    · refine ((hasSum_cos_series (y * Real.sin θ)).mul_left (Real.cos θ ^ p)).congr_fun fun k ↦ ?_
      rw [mul_pow]; ring
  refine hdom.congr_fun fun k ↦ ?_
  rw [intervalIntegral.integral_const_mul]

private lemma integral_cos_series_mul_cos_sin_outer {a : ℕ → ℝ} {g : ℝ → ℝ}
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j)
    (hg : ∀ u : ℝ, HasSum (fun j : ℕ ↦ a j * u ^ (2 * j)) (g u)) (p : ℕ) (y : ℝ) :
    HasSum (fun j : ℕ ↦
      a j * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + p) * Real.cos (y * Real.sin θ))
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        g (Real.cos θ) * Real.cos (y * Real.sin θ) * Real.cos θ ^ p) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hdom_sum : Summable a := by simpa using (hg 1).summable
  have hcont_term : ∀ j : ℕ,
      Continuous fun θ : ℝ ↦ a j * (Real.cos θ ^ (2 * j + p) * Real.cos (y * Real.sin θ)) :=
    fun j ↦ continuous_const.mul ((Real.continuous_cos.pow _).mul
      (Real.continuous_cos.comp (continuous_const.mul Real.continuous_sin)))
  have hdom : HasSum (fun j : ℕ ↦ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      a j * (Real.cos θ ^ (2 * j + p) * Real.cos (y * Real.sin θ)))
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        g (Real.cos θ) * Real.cos (y * Real.sin θ) * Real.cos θ ^ p) := by
    simp_rw [intervalIntegral.integral_of_le hpi2]
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun j _ ↦ a j)
      (fun j ↦ (hcont_term j).aestronglyMeasurable)
      (fun j ↦ .of_forall fun θ ↦ ?_)
      (.of_forall fun _ ↦ hdom_sum)
      (integrableOn_const (by simp [Real.volume_Ioc]))
      (.of_forall fun θ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha_nonneg j), abs_mul, abs_pow]
      have hprod_le : |Real.cos θ| ^ (2 * j + p) * |Real.cos (y * Real.sin θ)| ≤ 1 := by
        calc |Real.cos θ| ^ (2 * j + p) * |Real.cos (y * Real.sin θ)|
            ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ))
              (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      nlinarith [ha_nonneg j]
    · rw [mul_assoc]
      refine ((hg (Real.cos θ)).mul_right (Real.cos (y * Real.sin θ) * Real.cos θ ^ p)).congr_fun
        fun j ↦ ?_
      rw [pow_add]; ring
  refine hdom.congr_fun fun j ↦ ?_
  rw [intervalIntegral.integral_const_mul]

private lemma summable_prod_cos_series_mul_cos_sin {a : ℕ → ℝ}
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j) (ha_sum : Summable a) (p : ℕ) (y : ℝ) :
    Summable (fun q : ℕ × ℕ ↦
      a q.1 * (((-1 : ℝ) ^ q.2 * y ^ (2 * q.2) / ((2 * q.2).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * q.1 + p) * Real.sin θ ^ (2 * q.2))) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  refine Summable.of_norm_bounded
    ((ha_sum.mul_of_nonneg (summable_abs_cos_series y) ha_nonneg
      (fun _ ↦ by positivity)).mul_right (Real.pi / 2))
    fun ⟨j, k⟩ ↦ ?_
  have hfac2 : (0 : ℝ) < (((2 * k).factorial : ℕ) : ℝ) := by positivity
  have hint_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k) :=
    intervalIntegral.integral_nonneg hpi2 fun θ hθ ↦
      mul_nonneg
        (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩) _)
        (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩) _)
  have hint_le : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k)) ≤ Real.pi / 2 := by
    have h1 : (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k)) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hpi2
        (((Real.continuous_cos.pow _).mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
        intervalIntegrable_const fun θ hθ ↦ ?_
      have hcos_nn : 0 ≤ Real.cos θ :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩
      calc Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k)
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hcos_nn (Real.cos_le_one θ))
            (pow_le_one₀ hsin_nn (Real.sin_le_one θ)) (pow_nonneg hsin_nn _) zero_le_one
        _ = 1 := one_mul 1
    simpa using h1
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha_nonneg j),
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hfac2,
    abs_of_nonneg hint_nonneg]
  have hprod_nn : 0 ≤ a j * (|y| ^ (2 * k) / ((2 * k).factorial : ℝ)) :=
    mul_nonneg (ha_nonneg j) (by positivity)
  calc a j * ((|y| ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k))
      = (a j * (|y| ^ (2 * k) / ((2 * k).factorial : ℝ))) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k) := by
        ring
    _ ≤ (a j * (|y| ^ (2 * k) / ((2 * k).factorial : ℝ))) * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left hint_le hprod_nn

private lemma integral_cos_series_mul_cos_sin {a : ℕ → ℝ} {g : ℝ → ℝ}
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j)
    (hg : ∀ u : ℝ, HasSum (fun j : ℕ ↦ a j * u ^ (2 * j)) (g u)) (p : ℕ) (y : ℝ) :
    HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      a (n - k) * (((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (n - k) + p) * Real.sin θ ^ (2 * k)))
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        g (Real.cos θ) * Real.cos (y * Real.sin θ) * Real.cos θ ^ p) := by
  have hdom_sum : Summable a := by simpa using (hg 1).summable
  have houter := integral_cos_series_mul_cos_sin_outer ha_nonneg hg p y
  have hinner : ∀ j : ℕ, HasSum (fun k : ℕ ↦
      a j * (((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k)))
      (a j * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.cos θ ^ (2 * j + p) * Real.cos (y * Real.sin θ)) := fun j ↦
    (integral_cos_pow_mul_cos_sin_eq_series (2 * j + p) y).mul_left _
  let c : ℕ → ℕ → ℝ := fun j k ↦
    a j * (((-1 : ℝ) ^ k * y ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * j + p) * Real.sin θ ^ (2 * k))
  exact hasSum_antidiagonal_of_hasSum (c := c) houter hinner
    (summable_prod_cos_series_mul_cos_sin ha_nonneg hdom_sum p y)

private lemma integral_sinh_cos_mul_cos_eq_series (β w : ℝ) :
    HasSum (fun n : ℕ ↦
      (Real.pi * β / 4) *
        ((β / 2) ^ (2 * n) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
        (1 - w ^ 2) ^ n)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sinh (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ) := by
  let a : ℕ → ℝ := fun j ↦ β ^ (2 * j) / ((2 * j + 1).factorial : ℝ)
  let g : ℝ → ℝ := fun u ↦ ∑' j : ℕ, a j * u ^ (2 * j)
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    dsimp only [a]; rw [pow_mul]; positivity
  have hg_summ : ∀ u : ℝ, Summable (fun j : ℕ ↦ a j * u ^ (2 * j)) := by
    intro u
    have hexp_even :
        Summable (fun j : ℕ ↦ |β * u| ^ (2 * j) / (((2 * j).factorial : ℕ) : ℝ)) := by
      have hs : Summable (fun n : ℕ ↦ |β * u| ^ n / (n.factorial : ℝ)) :=
        (NormedSpace.expSeries_div_hasSum_exp |β * u|).summable
      exact hs.comp_injective fun i j h ↦ by omega
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (ha_nonneg j) (by rw [pow_mul]; positivity))
      (fun j ↦ ?_) hexp_even
    dsimp only [a]
    rw [div_mul_eq_mul_div]
    have hnum : β ^ (2 * j) * u ^ (2 * j) = |β * u| ^ (2 * j) := by
      rw [← mul_pow, pow_mul, ← sq_abs, ← pow_mul]
    have hden : (((2 * j).factorial : ℕ) : ℝ) ≤ (((2 * j + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * j))
    rw [hnum]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have h_id : ∀ θ : ℝ, Real.sinh (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ =
      β * (g (Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ ^ 2) := by
    intro θ
    have hs : HasSum (fun j : ℕ ↦ β * (a j * Real.cos θ ^ (2 * j + 1)))
        (Real.sinh (β * Real.cos θ)) := by
      refine (hasSum_sinh_series (β * Real.cos θ)).congr_fun fun j ↦ ?_
      dsimp only [a]; rw [mul_pow, pow_succ]; ring
    have hg_eq : β * (g (Real.cos θ) * Real.cos θ) = Real.sinh (β * Real.cos θ) := by
      refine (((hg_summ (Real.cos θ)).hasSum.mul_right (Real.cos θ)).mul_left β).unique
        (hs.congr_fun fun j ↦ ?_)
      rw [pow_succ]; ring
    calc Real.sinh (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ
        = (β * (g (Real.cos θ) * Real.cos θ)) * Real.cos (β * w * Real.sin θ) * Real.cos θ := by
          rw [hg_eq]
      _ = β * (g (Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ ^ 2) := by ring
  simp_rw [h_id, intervalIntegral.integral_const_mul]
  have hanti := (integral_cos_series_mul_cos_sin ha_nonneg
    (fun u ↦ (hg_summ u).hasSum) 2 (β * w)).mul_left β
  refine hanti.congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      a (n - k) * (((-1 : ℝ) ^ k * (β * w) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (n - k) + 2) * Real.sin θ ^ (2 * k)) =
        (Real.pi / 4) *
          ((β / 2) ^ (2 * n) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          ((-w ^ 2) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [a]
    rw [integral_cos_even_succ_mul_sin_even (n - k) k]
    have hchoose_cast : (n.factorial : ℝ) =
        (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
    have hne_f1 : (((2 * (n - k) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f2 : (((2 * k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f3 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hne_f4 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne_f5 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hne_f6 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne_c : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hnk : n - k + k = n := Nat.sub_add_cancel hkn
    have hp : 2 * (n - k) + 2 * k = 2 * n := by omega
    rw [hnk]
    calc (β ^ (2 * (n - k)) / ((2 * (n - k) + 1).factorial : ℝ)) *
          (((-1 : ℝ) ^ k * (β * w) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            ((Real.pi / 4) * (((2 * (n - k) + 1).factorial : ℝ) * ((2 * k).factorial : ℝ)) /
              ((2 : ℝ) ^ (2 * n) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) *
                ((n + 1).factorial : ℝ))))
        = (Real.pi / 4) * (β ^ (2 * (n - k)) * β ^ (2 * k)) *
            ((-1 : ℝ) ^ k * w ^ (2 * k)) /
            ((2 : ℝ) ^ (2 * n) * ((n - k).factorial : ℝ) * (k.factorial : ℝ) *
              ((n + 1).factorial : ℝ)) := by
          rw [mul_pow]; field_simp [hne_f1, hne_f2, hne_f3, hne_f4, hne_f5]
      _ = (Real.pi / 4) *
            ((β / 2) ^ (2 * n) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
            ((-w ^ 2) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) := by
          rw [← pow_add, hp, hchoose_cast, div_pow, one_pow, mul_one, neg_pow, pow_mul]
          field_simp [hne_f3, hne_f4, hne_f5, hne_f6, hne_c]; ring
  have h1w : (-w ^ 2 + 1) ^ n = (1 - w ^ 2) ^ n := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, h1w]
  ring

private lemma integral_besselI0_cos_mul_cos_eq_series (β w : ℝ) :
    HasSum (fun n : ℕ ↦ (β ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) * (1 - w ^ 2) ^ n)
      (∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ) := by
  let a : ℕ → ℝ := fun j ↦ (β / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2)
  have ha_nonneg : ∀ j : ℕ, 0 ≤ a j := fun j ↦ by
    dsimp only [a]; rw [pow_mul]; positivity
  have hg : ∀ u : ℝ, HasSum (fun j : ℕ ↦ a j * u ^ (2 * j)) (Real.besselI 0 (β * u)) := by
    intro u
    have h0 : HasSum (fun j : ℕ ↦ ((β * u) / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
        (Real.besselI 0 (β * u)) := by
      simpa [Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 (β * u)
    refine h0.congr_fun fun j ↦ ?_
    dsimp only [a]; rw [mul_div_right_comm, mul_pow, div_mul_eq_mul_div]
  have hrew : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ ^ 1 := by
    simp only [pow_one]
  rw [hrew]
  refine (integral_cos_series_mul_cos_sin ha_nonneg hg 1 (β * w)).congr_fun fun n ↦ ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      a (n - k) * (((-1 : ℝ) ^ k * (β * w) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * (n - k) + 1) * Real.sin θ ^ (2 * k)) =
        (β ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) *
          ((-w ^ 2) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [a]
    rw [integral_cos_odd_mul_sin_even (n - k) k]
    have hchoose_cast : (n.factorial : ℝ) =
        (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
    have hne_f1 : (((2 * k).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f2 : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have hne_f3 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne_f4 : (((2 * n + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    have hne_f5 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne_c : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    have hnk : n - k + k = n := Nat.sub_add_cancel hkn
    have hp1 : 2 * (n - k) + 2 * k + 1 = 2 * n + 1 := by omega
    have hp2 : 2 * (n - k) + 2 * k = 2 * n := by omega
    rw [hnk, hp1]
    calc ((β / 2) ^ (2 * (n - k)) / (((n - k).factorial : ℝ) ^ 2)) *
          (((-1 : ℝ) ^ k * (β * w) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
            (((2 : ℝ) ^ (2 * (n - k)) * ((n - k).factorial : ℝ) * (n.factorial : ℝ) *
              ((2 * k).factorial : ℝ)) /
              ((k.factorial : ℝ) * ((2 * n + 1).factorial : ℝ))))
        = (β ^ (2 * (n - k)) * β ^ (2 * k)) * (n.factorial : ℝ) *
            ((-1 : ℝ) ^ k * w ^ (2 * k)) /
            (((n - k).factorial : ℝ) * (k.factorial : ℝ) * ((2 * n + 1).factorial : ℝ)) := by
          rw [div_pow, mul_pow]; field_simp [hne_f1, hne_f2, hne_f3, hne_f4]
      _ = (β ^ (2 * n) / ((2 * n + 1).factorial : ℝ)) *
            ((-w ^ 2) ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) := by
          rw [← pow_add, hp2, hchoose_cast, one_pow, mul_one, neg_pow, pow_mul]
          field_simp [hne_f2, hne_f3, hne_f4, hne_f5, hne_c]; ring
  have h1w : (-w ^ 2 + 1) ^ n = (1 - w ^ 2) ^ n := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, h1w]

private lemma integral_cos_window_change_of_vars {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) (g : ℝ → ℝ) (hg_cont : Continuous g) (v : ℝ) :
    (∫ s : ℝ,
      (if |s| ≤ (m : ℝ) / L then g (windowBeta N L m * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2))
        else 0) * Real.cos (2 * Real.pi * v * s)) =
      (2 * (m : ℝ) / L) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          g (windowBeta N L m * Real.cos θ) *
            Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
              Real.sin θ) * Real.cos θ := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hβ : 0 < windowBeta N L m := by
    rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  let R : ℝ := (m : ℝ) / L
  have hR_pos : 0 < R := div_pos hm_pos hL
  let F : ℝ → ℝ := fun s ↦
    g (windowBeta N L m * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) * Real.cos (2 * Real.pi * v * s)
  have hind : (fun s : ℝ ↦
      (if |s| ≤ R then g (windowBeta N L m * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) else 0) *
        Real.cos (2 * Real.pi * v * s)) =
      Set.indicator (Icc (-R) R) F := by
    ext s
    by_cases h1 : |s| ≤ R
    · have h2 : s ∈ Icc (-R) R := abs_le.mp h1
      simp [F, h1, h2]
    · have h2 : s ∉ Icc (-R) R := fun h ↦ h1 (abs_le.mpr h)
      simp [F, h1, h2]
  rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (f := fun θ : ℝ ↦ R * Real.sin θ) (f' := fun θ : ℝ ↦ R * Real.cos θ) (g := F)
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (fun θ _ ↦ ((Real.hasDerivAt_sin θ).const_mul R))
    ((by continuity : Continuous fun θ : ℝ ↦ R * Real.cos θ).continuousOn)
    ((hg_cont.comp (by continuity)).mul (by continuity))
  have ha : R * Real.sin (-(Real.pi / 2)) = -R := by simp
  have hb : R * Real.sin (Real.pi / 2) = R := by simp
  rw [ha, hb] at hsubst
  simp only [Function.comp_apply] at hsubst
  rw [← hsubst]
  have hrew : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      F (R * Real.sin θ) * (R * Real.cos θ)) =
      R * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        g (windowBeta N L m * Real.cos θ) *
          Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
            Real.sin θ) * Real.cos θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have hsqrt : Real.sqrt (1 - (L * (R * Real.sin θ) / (m : ℝ)) ^ 2) = Real.cos θ := by
      have h1 : L * (R * Real.sin θ) / (m : ℝ) = Real.sin θ := by
        dsimp only [R]; field_simp [hL.ne', hm_pos.ne']
      rw [h1]
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsc, Real.sqrt_sq hcos_nonneg]
    have harg : 2 * Real.pi * v * (R * Real.sin θ) =
        windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) * Real.sin θ := by
      dsimp only [R]; field_simp [hβ.ne', hL.ne']
    dsimp only [F]
    rw [hsqrt, harg]
    ring
  rw [hrew]
  have hsplit : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      g (windowBeta N L m * Real.cos θ) *
        Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
          Real.sin θ) * Real.cos θ) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        g (windowBeta N L m * Real.cos θ) *
          Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
            Real.sin θ) * Real.cos θ := by
    let H : ℝ → ℝ := fun θ ↦
      g (windowBeta N L m * Real.cos θ) *
        Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
          Real.sin θ) * Real.cos θ
    have hH_cont : Continuous H :=
      ((hg_cont.comp (by continuity)).mul (by continuity)).mul (by continuity)
    have hmid := (intervalIntegral.integral_add_adjacent_intervals (f := H)
      (a := -(Real.pi / 2)) (b := 0) (c := Real.pi / 2)
      (hH_cont.intervalIntegrable (μ := volume) _ _)
      (hH_cont.intervalIntegrable (μ := volume) _ _)).symm
    have hneg := intervalIntegral.integral_comp_neg
      (fun θ : ℝ ↦ g (windowBeta N L m * Real.cos θ) *
        Real.cos (windowBeta N L m * (2 * Real.pi * (m : ℝ) / (windowBeta N L m * L) * v) *
          Real.sin θ) * Real.cos θ)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    simp only [Real.cos_neg, Real.sin_neg, mul_neg, neg_zero] at hneg
    linarith
  rw [hsplit]
  dsimp only [R]
  ring

/-- Bridge between the cosine Fourier integral of `sinhWindow N L m` and the real part of
`MeasureTheory.bochnerFourier` on `Real.sinhWindow (windowBeta N L m) (m / L)`. -/
theorem sinhWindowFT_eq_re_bochnerFourier {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) (v : ℝ) :
    ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s) =
      Real.sqrt (2 * Real.pi) *
        (MeasureTheory.bochnerFourier
          (fun s : ℝ ↦ (Real.sinhWindow (windowBeta N L m) ((m : ℝ) / L) s : ℂ))
          (2 * Real.pi * v)).re := by
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  set R : ℝ := (m : ℝ) / L
  have hR : 0 < R := div_pos hm_pos hL
  have hint_re : Integrable (Real.sinhWindow β R) volume := Real.integrable_sinhWindow β hR
  let g : ℝ → ℂ := fun s ↦
    Complex.exp (((-(2 * Real.pi * v * s) : ℝ) : ℂ) * Complex.I) * (Real.sinhWindow β R s : ℂ)
  have hint_g : Integrable g volume := by
    have hint_c : Integrable (fun s : ℝ ↦ (Real.sinhWindow β R s : ℂ)) volume := hint_re.ofReal
    refine hint_c.norm.mono' ?_ (.of_forall fun s ↦ ?_)
    · refine (Continuous.aestronglyMeasurable ?_).mul hint_c.aestronglyMeasurable
      fun_prop
    · dsimp only [g]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hboch_eq : MeasureTheory.bochnerFourier (fun s : ℝ ↦ (Real.sinhWindow β R s : ℂ))
      (2 * Real.pi * v) = ((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ)) • ∫ s : ℝ, g s := by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self ℝ]
    congr 1
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only [g]
    rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    push_cast
    ring_nf
  rw [hboch_eq]
  have hre_smul : (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) • ∫ s : ℝ, g s)).re =
      (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) * (∫ s : ℝ, g s).re := by
    rw [Complex.real_smul, Complex.re_ofReal_mul]
  have hre_int : (∫ s : ℝ, g s).re = ∫ s : ℝ, (g s).re :=
    (Complex.reCLM.integral_comp_comm hint_g).symm
  have hg_re : ∀ s : ℝ, (g s).re = sinhWindow N L m s * Real.cos (2 * Real.pi * v * s) := by
    intro s
    dsimp only [g, β, R]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, Real.cos_neg,
      sinhWindow_apply]
    ring
  have h2pi_mul : Real.sqrt (2 * Real.pi) * (2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = 1 := by
    rw [show (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.sqrt_eq_rpow,
      ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), add_neg_cancel, Real.rpow_zero]
  rw [hre_smul, hre_int, ← mul_assoc, h2pi_mul, one_mul]
  refine integral_congr_ae (.of_forall fun s ↦ (hg_re s).symm)

/-- Explicit Fourier transform of the `sinh`-type window function `φ_sinh`. -/
theorem sinhWindow_fourierTransform {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ} (hm : 2 ≤ m)
    (v : ℝ) :
    ∫ s : ℝ, sinhWindow N L m s * Real.cos (2 * Real.pi * v * s) =
      let β := windowBeta N L m
      let w := 2 * Real.pi * (m : ℝ) / (β * L) * v
      (2 * (m : ℝ) / (L * Real.sinh β)) *
        if |w| < 1 then
          Real.pi / (2 * Real.sqrt (1 - w ^ 2)) *
            Real.besselI 1 (β * Real.sqrt (1 - w ^ 2))
        else if |w| = 1 then
          Real.pi * β / 4
        else
          Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
            Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) := by
  dsimp only
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  set w : ℝ := 2 * Real.pi * (m : ℝ) / (β * L) * v
  have hβ : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  have hsinhβ_pos : 0 < Real.sinh β := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
    have h2 : 1 < Real.exp β := Real.one_lt_exp_iff.mpr hβ
    linarith
  have hsinhβ : Real.sinh β ≠ 0 := hsinhβ_pos.ne'
  split_ifs with hw_lt hw_eq
  · have hrew : (fun s : ℝ ↦ sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) =
        fun s : ℝ ↦ (1 / Real.sinh β) *
          ((if |s| ≤ (m : ℝ) / L then
            Real.sinh (β * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) else 0) *
            Real.cos (2 * Real.pi * v * s)) := by
      ext s
      rw [sinhWindow_apply, Real.sinhWindow_apply, div_div_eq_mul_div, mul_comm s L]
      split_ifs <;> ring
    rw [hrew, integral_const_mul,
      integral_cos_window_change_of_vars hN hNL hm Real.sinh Real.continuous_sinh v]
    have hser := integral_sinh_cos_mul_cos_eq_series β w
    have hpref : (1 / Real.sinh β) * (2 * (m : ℝ) / L) = 2 * (m : ℝ) / (L * Real.sinh β) := by
      field_simp [hL.ne', hsinhβ]
    rw [← mul_assoc, hpref]
    congr 1
    have hw1 : 0 < 1 - w ^ 2 := by
      have : w ^ 2 < 1 := by nlinarith [abs_nonneg w, abs_lt.mp hw_lt]
      linarith
    set r : ℝ := Real.sqrt (1 - w ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw1
    have hr_sq : r ^ 2 = 1 - w ^ 2 := Real.sq_sqrt hw1.le
    have hI1 := (Real.hasSum_besselI_natCast (1 : ℕ) (β * r)).mul_left (Real.pi / (2 * r))
    simp only [Nat.cast_one] at hI1
    refine hser.unique (hI1.congr_fun fun n ↦ ?_)
    have hp : (1 - w ^ 2) ^ n = r ^ (2 * n) := by rw [← hr_sq, pow_mul]
    rw [hp, pow_succ]
    field_simp [hr_pos.ne', hβ.ne']
    ring
  · have hrew : (fun s : ℝ ↦ sinhWindow N L m s * Real.cos (2 * Real.pi * v * s)) =
        fun s : ℝ ↦ (1 / Real.sinh β) *
          ((if |s| ≤ (m : ℝ) / L then
            Real.sinh (β * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) else 0) *
            Real.cos (2 * Real.pi * v * s)) := by
      ext s
      rw [sinhWindow_apply, Real.sinhWindow_apply, div_div_eq_mul_div, mul_comm s L]
      split_ifs <;> ring
    rw [hrew, integral_const_mul,
      integral_cos_window_change_of_vars hN hNL hm Real.sinh Real.continuous_sinh v]
    have hser := integral_sinh_cos_mul_cos_eq_series β w
    have hpref : (1 / Real.sinh β) * (2 * (m : ℝ) / L) = 2 * (m : ℝ) / (L * Real.sinh β) := by
      field_simp [hL.ne', hsinhβ]
    rw [← mul_assoc, hpref]
    congr 1
    have hw1 : 1 - w ^ 2 = 0 := by
      have : w ^ 2 = 1 := by rw [← sq_abs, hw_eq, one_pow]
      linarith
    have h0 : HasSum (fun n : ℕ ↦ if n = 0 then Real.pi * β / 4 else 0) (Real.pi * β / 4) :=
      hasSum_single 0 fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
    refine hser.unique (h0.congr_fun fun n ↦ ?_)
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, hw1, zero_pow hn]
  · have hw_gt1 : 1 < |w| := lt_of_le_of_ne (le_of_not_gt hw_lt) (Ne.symm hw_eq)
    have hR : 0 < (m : ℝ) / L := div_pos hm_pos hL
    have hmw : β < ((m : ℝ) / L) * |2 * Real.pi * v| := by
      have heq : ((m : ℝ) / L) * |2 * Real.pi * v| = β * |w| := by
        dsimp only [w]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos, abs_mul,
          abs_of_pos (div_pos (mul_pos (by positivity) hm_pos) (mul_pos hβ hL))]
        field_simp [hβ.ne', hL.ne']
      rw [heq]
      exact lt_mul_of_one_lt_right hβ hw_gt1
    rw [sinhWindowFT_eq_re_bochnerFourier hN hNL hm v,
      MeasureTheory.bochnerFourier_sinhWindow_eq hβ hR hmw, Complex.ofReal_re]
    have hw_sq : (((m : ℝ) / L) * (2 * Real.pi * v) / β) ^ 2 - 1 = w ^ 2 - 1 := by
      dsimp only [w]; field_simp [hβ.ne', hL.ne']
    rw [hw_sq]
    have hpi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi / Real.sqrt 2 = Real.pi := by
      rw [Real.sqrt_mul zero_le_two, mul_assoc, Real.mul_self_sqrt Real.pi_pos.le]
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    have hcoeff : Real.sqrt (2 * Real.pi) *
        (((m : ℝ) / L * Real.sqrt Real.pi) / (Real.sqrt 2 * Real.sinh β)) =
        (2 * (m : ℝ) / (L * Real.sinh β)) * (Real.pi / 2) := by
      have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      calc Real.sqrt (2 * Real.pi) *
            (((m : ℝ) / L * Real.sqrt Real.pi) / (Real.sqrt 2 * Real.sinh β))
          = ((Real.sqrt (2 * Real.pi) * Real.sqrt Real.pi / Real.sqrt 2) * (m : ℝ)) /
              (L * Real.sinh β) := by ring
        _ = (Real.pi * (m : ℝ)) / (L * Real.sinh β) := by rw [hpi_sq]
        _ = (2 * (m : ℝ) / (L * Real.sinh β)) * (Real.pi / 2) := by ring
    calc Real.sqrt (2 * Real.pi) *
          ((((m : ℝ) / L * Real.sqrt Real.pi / (Real.sqrt 2 * Real.sinh β)) *
            (Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) / Real.sqrt (w ^ 2 - 1))))
        = (Real.sqrt (2 * Real.pi) *
            (((m : ℝ) / L * Real.sqrt Real.pi) / (Real.sqrt 2 * Real.sinh β))) *
            (Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) / Real.sqrt (w ^ 2 - 1)) := by ring
      _ = ((2 * (m : ℝ) / (L * Real.sinh β)) * (Real.pi / 2)) *
            (Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1)) / Real.sqrt (w ^ 2 - 1)) := by rw [hcoeff]
      _ = (2 * (m : ℝ) / (L * Real.sinh β)) *
            (Real.pi / (2 * Real.sqrt (w ^ 2 - 1)) *
              Real.besselJ 1 (β * Real.sqrt (w ^ 2 - 1))) := by ring

/-- Explicit Fourier transform of the continuous Kaiser–Bessel window function `φ_cKB`. -/
theorem cKBWindow_fourierTransform {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ} (hm : 2 ≤ m)
    (v : ℝ) :
    ∫ s : ℝ, cKBWindow N L m s * Real.cos (2 * Real.pi * v * s) = cKBWindowFT N L m v := by
  rw [cKBWindowFT_apply]
  dsimp only
  have hL : 0 < L := lt_trans hN hNL
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set β : ℝ := windowBeta N L m
  set w : ℝ := 2 * Real.pi * (m : ℝ) / (β * L) * v
  have hβ : 0 < β := by
    dsimp only [β]; rw [windowBeta_apply]; have : 0 < L - N := sub_pos.mpr hNL; positivity
  have hI0_gt : 1 < Real.besselI 0 β := by
    have hsum : HasSum (fun j : ℕ ↦ (β / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2))
        (Real.besselI 0 β) := by
      simpa [Nat.cast_zero, add_zero, sq] using Real.hasSum_besselI_natCast 0 β
    have hle : ∑ j ∈ Finset.range 2, (β / 2) ^ (2 * j) / ((j.factorial : ℝ) ^ 2) ≤
        Real.besselI 0 β := by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum (Finset.range 2) fun j _ ↦ by positivity
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    norm_num at hle
    have hsq : 0 < (β / 2) ^ 2 := sq_pos_of_pos (half_pos hβ)
    linarith
  have hden : Real.besselI 0 β - 1 ≠ 0 := (sub_pos.mpr hI0_gt).ne'
  let R : ℝ := (m : ℝ) / L
  have hR_pos : 0 < R := div_pos hm_pos hL
  let g1 : ℝ → ℝ := fun s ↦
    (if |s| ≤ R then Real.besselI 0 (β * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) else 0) *
      Real.cos (2 * Real.pi * v * s)
  let g2 : ℝ → ℝ := fun s ↦
    (if |s| ≤ R then (1 : ℝ) else 0) * Real.cos (2 * Real.pi * v * s)
  have hg1_int : Integrable g1 volume := by
    have hind : g1 = Set.indicator (Icc (-R) R) (fun s : ℝ ↦
        Real.besselI 0 (β * Real.sqrt (1 - (L * s / (m : ℝ)) ^ 2)) *
          Real.cos (2 * Real.pi * v * s)) := by
      ext s
      by_cases h1 : |s| ≤ R
      · have h2 : s ∈ Icc (-R) R := abs_le.mp h1
        simp [g1, h1, h2]
      · have h2 : s ∉ Icc (-R) R := fun h ↦ h1 (abs_le.mpr h)
        simp [g1, h1, h2]
    rw [hind]
    have hI0_cont : Continuous (Real.besselI 0) := by
      simpa [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    exact ((hI0_cont.comp (by continuity)).mul (by continuity)).integrableOn_Icc
      |>.integrable_indicator measurableSet_Icc
  have hg2_ind : g2 = Set.indicator (Icc (-R) R) (fun s : ℝ ↦ Real.cos (2 * Real.pi * v * s)) := by
    ext s
    by_cases h1 : |s| ≤ R
    · have h2 : s ∈ Icc (-R) R := abs_le.mp h1
      simp [g2, h1, h2]
    · have h2 : s ∉ Icc (-R) R := fun h ↦ h1 (abs_le.mpr h)
      simp [g2, h1, h2]
  have hg2_int : Integrable g2 volume := by
    rw [hg2_ind]
    exact (by continuity : Continuous fun s : ℝ ↦ Real.cos (2 * Real.pi * v * s))
      |>.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hrew : (fun s : ℝ ↦ cKBWindow N L m s * Real.cos (2 * Real.pi * v * s)) =
      fun s : ℝ ↦ (1 / (Real.besselI 0 β - 1)) * (g1 s - g2 s) := by
    ext s
    rw [cKBWindow_apply]
    dsimp only [g1, g2, R]
    split_ifs <;> ring
  rw [hrew, integral_const_mul, integral_sub hg1_int hg2_int]
  have hint1 : ∫ s : ℝ, g1 s =
      (2 * (m : ℝ) / L) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ := by
    have hI0_cont : Continuous (Real.besselI 0) := by
      simpa [Nat.cast_zero] using Real.continuous_besselI_natCast 0
    exact integral_cos_window_change_of_vars hN hNL hm (Real.besselI 0) hI0_cont v
  have hint2 : ∫ s : ℝ, g2 s = (2 * (m : ℝ) / L) * Real.sinc (β * w) := by
    rw [hg2_ind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    by_cases hv : v = 0
    · simp [hv, w, R]; ring
    · have hc : 2 * Real.pi * v ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hv
      have hcomp := intervalIntegral.integral_comp_mul_left Real.cos hc (a := -R) (b := R)
      have ha : 2 * Real.pi * v * (-R) = -(β * w) := by
        dsimp only [R, w]; field_simp [hβ.ne', hL.ne']
      have hb : 2 * Real.pi * v * R = β * w := by
        dsimp only [R, w]; field_simp [hβ.ne', hL.ne']
      have hbw : β * w ≠ 0 := by
        have : β * w = 2 * Real.pi * v * R := hb.symm
        rw [this]; exact mul_ne_zero hc hR_pos.ne'
      rw [hcomp, ha, hb, integral_cos, Real.sin_neg, Real.sinc_of_ne_zero hbw]
      simp only [smul_eq_mul]
      dsimp only [w]
      field_simp [hc, hbw, hβ.ne', hL.ne']
      ring
  rw [hint1, hint2]
  have hser := integral_besselI0_cos_mul_cos_eq_series β w
  have hfactor : (1 / (Real.besselI 0 β - 1)) *
      ((2 * (m : ℝ) / L) *
        (∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ) -
        (2 * (m : ℝ) / L) * Real.sinc (β * w)) =
      (2 * (m : ℝ) / ((Real.besselI 0 β - 1) * L)) *
        ((∫ θ in (0 : ℝ)..(Real.pi / 2),
          Real.besselI 0 (β * Real.cos θ) * Real.cos (β * w * Real.sin θ) * Real.cos θ) -
          Real.sinc (β * w)) := by
    field_simp [hL.ne', hden]
  rw [hfactor]
  congr 1
  split_ifs with hw_lt
  · have hw1 : 0 < 1 - w ^ 2 := by
      have : w ^ 2 < 1 := by nlinarith [abs_nonneg w, abs_lt.mp hw_lt]
      linarith
    set r : ℝ := Real.sqrt (1 - w ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw1
    have hr_sq : r ^ 2 = 1 - w ^ 2 := Real.sq_sqrt hw1.le
    have hsinh := (hasSum_sinh_series (β * r)).div_const (β * r)
    have hval := hser.unique (hsinh.congr_fun fun n ↦ ?_)
    · rw [hval]
    · have hp : (1 - w ^ 2) ^ n = r ^ (2 * n) := by rw [← hr_sq, pow_mul]
      rw [hp, pow_succ]
      field_simp [hr_pos.ne', hβ.ne']
      ring
  · have hw_ge : 1 ≤ w ^ 2 := by
      have h1 : (1 : ℝ) ≤ |w| := le_of_not_gt hw_lt
      have h2 : (1 : ℝ) ^ 2 ≤ |w| ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg zero_le_one, abs_abs]; exact h1)
      simpa [sq_abs] using h2
    have hw1 : 0 ≤ w ^ 2 - 1 := sub_nonneg.mpr hw_ge
    set r : ℝ := Real.sqrt (w ^ 2 - 1)
    have hr_sq : r ^ 2 = w ^ 2 - 1 := Real.sq_sqrt hw1
    by_cases hr0 : r = 0
    · have hw1_eq : 1 - w ^ 2 = 0 := by
        have : w ^ 2 - 1 = 0 := by rw [← hr_sq, hr0]; ring
        linarith
      rw [hr0, mul_zero, Real.sinc_zero]
      have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) 1 :=
        hasSum_single 0 fun n hn ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hn
      have hval := hser.unique (h0.congr_fun fun n ↦ ?_)
      · rw [hval]
      · by_cases hn : n = 0
        · subst hn; simp
        · simp [hn, hw1_eq, zero_pow hn]
    · have hbr : β * r ≠ 0 := mul_ne_zero hβ.ne' hr0
      have hsin := (hasSum_sin_series (β * r)).div_const (β * r)
      rw [← Real.sinc_of_ne_zero hbr] at hsin
      have hval := hser.unique (hsin.congr_fun fun n ↦ ?_)
      · rw [hval]
      · have hp : (1 - w ^ 2) ^ n = (-1 : ℝ) ^ n * r ^ (2 * n) := by
          have : 1 - w ^ 2 = -(r ^ 2) := by linarith
          rw [this, neg_pow, pow_mul]
        rw [hp, pow_succ]
        field_simp [hbr]
        ring

end Papers.arxiv_2306_17594
