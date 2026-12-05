module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Muhammet Boran, John Byun, Zhangze Li, Steven J. Miller, Stephanie Reyes, "Sums of Powers of
Primes in Arithmetic Progression", arXiv:2309.16007 (v1), https://arxiv.org/abs/2309.16007v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumberTheory.Sieve.BombieriVinogradov
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import TauCeti.Analysis.SpecialFunctions.LogIntegral

import PaperLib.Dynamics.NilfactorGowers.SiegelWalfisz
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime Number Theorem for Arithmetic Progressions with Siegel–Walfisz Error

This module proves the uniform Siegel–Walfisz theorem with exponential saving for the progression
Chebyshev prime-log function `Chebyshev.thetaIntMod` and the progression prime counting function
`Nat.primeCountingMod`, together with its fixed-modulus specialization and main asymptotic.

## Main declarations

- `Papers.arxiv_2309_16007.exists_thetaIntMod_exp_error`: uniform exponential-saving
  Siegel–Walfisz bound for `Chebyshev.thetaIntMod x m n`.
- `Papers.arxiv_2309_16007.primeCountingMod_eq_card_primesLE_filter`: identification of
  `Nat.primeCountingMod x m n` with the filtered prime finset `(Nat.primesLE ⌊x⌋₊).filter ...`.
- `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_exp_error`: uniform
  Siegel–Walfisz theorem comparing `Nat.primeCountingMod x m n` with
  `TauCeti.Real.logIntegral x / m.totient`.
- `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_bound`: fixed-modulus de la
  Vallée Poussin error bound for all `x ≥ 2`.
- `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_isBigO`: big-O formulation of
  the fixed-modulus error bound.
- `Papers.arxiv_2309_16007.primeCountingMod_isEquivalent_div_log`: prime number theorem in
  arithmetic progressions `π(x; m, n) ~ x / (φ(m) log x)`.

## Source correspondence

`main.tex` (`arXiv:2309.16007v1`):
- Section 1.2 (Siegel's theorem):
  `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_exp_error`.
- Eq. (1.4): `Papers.arxiv_2309_16007.primeCountingMod_isEquivalent_div_log`.
- Eq. (2.1): `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_bound`,
  `Papers.arxiv_2309_16007.exists_primeCountingMod_sub_logIntegral_isBigO`.
-/

public section

open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2309_16007

/-! ### Elementary exponential–logarithm bounds -/

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have hexp : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_d9]
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp

private lemma sqrt_log_le_log {x : ℝ} (hx : 3 ≤ x) : Real.sqrt (Real.log x) ≤ Real.log x := by
  have hlog1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
  have hsq : Real.sqrt (Real.log x) ≤ Real.sqrt ((Real.log x) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  rwa [Real.sqrt_sq (by linarith)] at hsq

private lemma sqrt_le_mul_exp_neg_sqrt {x c : ℝ} (hx : 3 ≤ x) (hc : c ≤ 1 / 2) :
    Real.sqrt x ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos,
      show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
      Real.exp_add, Real.exp_log hx_pos]
  rw [hsqrt_x]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le
  have hsq := sqrt_log_le_log hx
  have hnn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  nlinarith

private lemma two_mul_sqrt_mul_log_le {x c : ℝ} (hx : 3 ≤ x) (hc : c ≤ 1 / 4) :
    2 * Real.sqrt x * Real.log x ≤ 8 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := by linarith [one_le_log_of_three_le hx]
  have hsqrt_x : Real.sqrt x = x * Real.exp (-(1 / 2 : ℝ) * Real.log x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos,
      show Real.log x * (1 / 2) = Real.log x + -(1 / 2 : ℝ) * Real.log x by ring,
      Real.exp_add, Real.exp_log hx_pos]
  have hlog_exp : Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.log x) ≤ 4 := by
    have h1 : Real.log x / 4 ≤ Real.exp (Real.log x / 4) := by
      linarith [Real.add_one_le_exp (Real.log x / 4)]
    have h2 : Real.log x ≤ 4 * Real.exp (Real.log x / 4) := by linarith
    calc
      Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.log x)
        ≤ (4 * Real.exp (Real.log x / 4)) * Real.exp (-(1 / 4 : ℝ) * Real.log x) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 4 * Real.exp (Real.log x / 4 + -(1 / 4 : ℝ) * Real.log x) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = 4 := by
          have hzero : Real.log x / 4 + -(1 / 4 : ℝ) * Real.log x = 0 := by ring
          rw [hzero, Real.exp_zero, mul_one]
  have hexp_le : Real.exp (-(1 / 4 : ℝ) * Real.log x) ≤
      Real.exp (-c * Real.sqrt (Real.log x)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq := sqrt_log_le_log hx
    have hnn : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
    nlinarith
  have hsplit : Real.exp (-(1 / 2 : ℝ) * Real.log x) =
      Real.exp (-(1 / 4 : ℝ) * Real.log x) * Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    2 * Real.sqrt x * Real.log x
      = 2 * x * (Real.log x * Real.exp (-(1 / 4 : ℝ) * Real.log x)) *
          Real.exp (-(1 / 4 : ℝ) * Real.log x) := by
        rw [hsqrt_x, hsplit]; ring
    _ ≤ 2 * x * 4 * Real.exp (-c * Real.sqrt (Real.log x)) := by
        gcongr
    _ = 8 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-! ### Uniform Siegel–Walfisz bound for `Chebyshev.thetaIntMod` -/

/-- Uniform exponential-saving Siegel–Walfisz theorem for the progression Chebyshev prime-log
function `Chebyshev.thetaIntMod`: for every `A > 0`, there exist `C > 0` and `c > 0` such that
`|θ(x; m, n) - x / φ(m)| ≤ C x exp(-c √(log x))` whenever `x ≥ 3`, `1 ≤ m ≤ (log x)^A`, and
`Nat.Coprime m n`. -/
theorem exists_thetaIntMod_exp_error (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (Real.log x) ^ A →
      ∀ (n : ℕ), Nat.Coprime m n →
        |Chebyshev.thetaIntMod x m n - x / (m.totient : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, hSW⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_siegel_walfisz_exp_error A hA
  let c : ℝ := min c₁ (1 / 4)
  have hc_pos : 0 < c := lt_min hc₁_pos (by norm_num)
  have hc_le₁ : c ≤ c₁ := min_le_left _ _
  have hc_le₄ : c ≤ 1 / 4 := min_le_right _ _
  refine ⟨C₁ + 8, c, by positivity, hc_pos, fun x hx m hm hm_le n hcop ↦ ?_⟩
  let hnm : NeZero m := ⟨by omega⟩
  have hunit : IsUnit (n : ZMod m) := (ZMod.isUnit_iff_coprime n m).mpr hcop.symm
  have hpsi : |Chebyshev.psiIntMod x m n - x / (m.totient : ℝ)| ≤
      C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [Chebyshev.psiIntMod_eq_psiMod, Int.cast_natCast]
    have h1 := @hSW x hx m hnm hm_le (n : ZMod m) hunit
    have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
    exact h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hdiff : |Chebyshev.psiIntMod x m n - Chebyshev.thetaIntMod x m n| ≤
      8 * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.thetaIntMod_le_psiIntMod x m n))]
    exact ((Chebyshev.psiIntMod_sub_thetaIntMod_le_psi_sub_theta x m n).trans
      (Chebyshev.psi_sub_theta_le (by linarith))).trans (two_mul_sqrt_mul_log_le hx hc_le₄)
  have htri : |Chebyshev.thetaIntMod x m n - x / (m.totient : ℝ)| ≤
      |Chebyshev.psiIntMod x m n - x / (m.totient : ℝ)| +
        |Chebyshev.psiIntMod x m n - Chebyshev.thetaIntMod x m n| := by
    simpa [sub_sub_sub_cancel_left] using abs_sub
      (Chebyshev.psiIntMod x m n - x / (m.totient : ℝ))
      (Chebyshev.psiIntMod x m n - Chebyshev.thetaIntMod x m n)
  calc
    |Chebyshev.thetaIntMod x m n - x / (m.totient : ℝ)|
      ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) +
          8 * x * Real.exp (-c * Real.sqrt (Real.log x)) := htri.trans (add_le_add hpsi hdiff)
    _ = (C₁ + 8) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-! ### Finset identification and Abel summation for `Nat.primeCountingMod` -/

/-- Identification of `Nat.primeCountingMod x m n` with the cardinality of the primes up to
`⌊x⌋₊` congruent to `n` modulo `m`. -/
theorem primeCountingMod_eq_card_primesLE_filter (x : ℝ) (m n : ℕ) :
    Nat.primeCountingMod x m n =
      ((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ n [MOD m])).card := by
  rw [Nat.primeCountingMod_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE, Int.natCast_modEq_iff]
  exact ⟨fun ⟨⟨_, hle⟩, hp, hmod⟩ ↦ ⟨⟨hle, hp⟩, hmod⟩,
    fun ⟨⟨hle, hp⟩, hmod⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp, hmod⟩⟩

private lemma monotone_thetaIntMod (m : ℕ) (a : ℤ) :
    Monotone (fun t : ℝ ↦ Chebyshev.thetaIntMod t m a) := by
  intro t₁ t₂ ht
  dsimp only
  rw [Chebyshev.thetaIntMod_def, Chebyshev.thetaIntMod_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono ht)))
    fun _ _ _ ↦ Real.log_natCast_nonneg _

private lemma thetaIntMod_nonneg (t : ℝ) (m : ℕ) (a : ℤ) :
    0 ≤ Chebyshev.thetaIntMod t m a := by
  rw [Chebyshev.thetaIntMod_def]
  exact Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _

private lemma thetaIntMod_le_mul_log {t : ℝ} (ht : 2 ≤ t) (m : ℕ) (a : ℤ) :
    Chebyshev.thetaIntMod t m a ≤ t * Real.log t := by
  have ht0 : 0 ≤ t := by linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  rw [Chebyshev.thetaIntMod_def]
  calc
    ∑ p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m]),
        Real.log (p : ℝ)
      ≤ ∑ _p ∈ (Finset.Ioc 0 ⌊t⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD m]),
          Real.log t := Finset.sum_le_sum fun p hp ↦ by
        have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hmem.1
        have hp_le : (p : ℝ) ≤ t := (Nat.cast_le.mpr hmem.2).trans (Nat.floor_le ht0)
        exact Real.log_le_log hp_pos hp_le
    _ ≤ ∑ _p ∈ Finset.Ioc 0 ⌊t⌋₊, Real.log t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ hlog_nn
    _ = (⌊t⌋₊ : ℝ) * Real.log t := by simp
    _ ≤ t * Real.log t := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) hlog_nn

private lemma intervalIntegrable_thetaIntMod_sub_div_mul_log_sq {a b : ℝ} (ha : 1 < a)
    (hb : 1 < b) (m n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2))
      volume a b :=
  TauCeti.Real.intervalIntegrable_div_mul_log_sq ha hb
    ((monotone_thetaIntMod m n).intervalIntegrable.sub
      ((continuous_id.div_const (m.totient : ℝ)).intervalIntegrable a b))

private lemma primeCountingMod_eq_thetaIntMod_div_log_add_integral {x : ℝ} (hx : 2 ≤ x)
    (m n : ℕ) :
    (Nat.primeCountingMod x m n : ℝ) =
      Chebyshev.thetaIntMod x m n / Real.log x +
        ∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t m n / (t * Real.log t ^ 2) := by
  let c : ℕ → ℝ := fun k ↦
    if k.Prime ∧ (k : ℤ) ≡ (n : ℤ) [ZMOD (m : ℤ)] then Real.log (k : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ (Real.log t)⁻¹
  have hc0 : c 0 = 0 := by simp [c]
  have hc1 : c 1 = 0 := by simp [c]
  have hhasDeriv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt f (-t⁻¹ / Real.log t ^ 2) t := fun t ht ↦
    Real.hasDerivAt_inv_log (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1])
  have hf_diff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ f t := fun t ht ↦
    (hhasDeriv t ht).differentiableAt
  have hderiv_eq : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv f t = -t⁻¹ / Real.log t ^ 2 := fun t ht ↦
    (hhasDeriv t ht).deriv
  have hcont : ContinuousOn (fun t : ℝ ↦ -t⁻¹ / Real.log t ^ 2) (Set.Icc (2 : ℝ) x) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ t⁻¹ / Real.log t ^ 2) (Set.Ioi (1 : ℝ)) :=
      TauCeti.Real.continuousOn_inv_div_log_pow 2
    have h2 : ContinuousOn (fun t : ℝ ↦ -(t⁻¹ / Real.log t ^ 2)) (Set.Icc (2 : ℝ) x) :=
      h1.neg.mono fun t ht ↦ lt_of_lt_of_le one_lt_two ht.1
    exact h2.congr fun t _ ↦ neg_div _ _
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht ↦ (hderiv_eq t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c hc0 hc1 x hf_diff hf_int
  have hsum_c : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.thetaIntMod t m n := by
    intro t
    have hIcc : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Ioc 0 ⌊t⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add, Chebyshev.thetaIntMod_def,
      Finset.sum_filter]
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = (Nat.primeCountingMod x m n : ℝ) := by
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add,
      Nat.primeCountingMod_def, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [c, f]
    split_ifs with h
    · have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast h.1.one_lt)).ne'
      exact inv_mul_cancel₀ hlog_ne
    · simp
  have hint_eq : -∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      ∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t m n / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_of_le hx, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hx] at ht
    have ht_Icc : t ∈ Set.Icc (2 : ℝ) x := Set.Ioc_subset_Icc_self ht
    rw [hderiv_eq t ht_Icc, hsum_c t]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [ht0, hlog0]
  rw [hlhs, hsum_c x] at habel
  have hfx : f x * Chebyshev.thetaIntMod x m n = Chebyshev.thetaIntMod x m n / Real.log x := by
    dsimp only [f]; rw [div_eq_inv_mul]
  rw [hfx] at habel
  linarith [habel, hint_eq]

private lemma primeCountingMod_sub_logIntegral_eq {x : ℝ} (hx : 2 ≤ x) {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) :
    (Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ) =
      (Chebyshev.thetaIntMod x m n - x / (m.totient : ℝ)) / Real.log x +
        (2 / Real.log 2) / (m.totient : ℝ) +
        ∫ t in (2 : ℝ)..x,
          (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2) := by
  have hpi := primeCountingMod_eq_thetaIntMod_div_log_add_integral hx m n
  have hli := TauCeti.Real.logIntegral_eq_div_log_sub_add hx
  have hθ_int : IntervalIntegrable
      (fun t : ℝ ↦ Chebyshev.thetaIntMod t m n / (t * Real.log t ^ 2)) volume 2 x :=
    TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith)
      (monotone_thetaIntMod m n).intervalIntegrable
  have hlin_int : IntervalIntegrable
      (fun t : ℝ ↦ (t / (m.totient : ℝ)) / (t * Real.log t ^ 2)) volume 2 x :=
    TauCeti.Real.intervalIntegrable_div_mul_log_sq one_lt_two (by linarith)
      ((continuous_id.div_const (m.totient : ℝ)).intervalIntegrable 2 x)
  have hli_int_eq : (∫ t in (2 : ℝ)..x, (Real.log t ^ 2)⁻¹) / (m.totient : ℝ) =
      ∫ t in (2 : ℝ)..x, (t / (m.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have htot0 : (m.totient : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)).ne'
    field_simp [ht0, hlog0, htot0]
  have hsub_int : (∫ t in (2 : ℝ)..x, Chebyshev.thetaIntMod t m n / (t * Real.log t ^ 2)) -
      ∫ t in (2 : ℝ)..x, (t / (m.totient : ℝ)) / (t * Real.log t ^ 2) =
      ∫ t in (2 : ℝ)..x,
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_sub hθ_int hlin_int]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_div]
  rw [hpi, hli, add_div, sub_div, hli_int_eq]
  have hdiv_rw : x / Real.log x / (m.totient : ℝ) = (x / (m.totient : ℝ)) / Real.log x := by
    rw [div_right_comm]
  rw [hdiv_rw, sub_div]
  linarith [hsub_int]

private lemma abs_primeCountingMod_sub_logIntegral_le_of_two_le {x : ℝ} (hx : 2 ≤ x) {m : ℕ}
    (hm : 1 ≤ m) (n : ℕ) :
    |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
      (1 + 1 / Real.log 2) * x := by
  have hx0 : 0 ≤ x := by linarith
  have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hpi_nn : (0 : ℝ) ≤ (Nat.primeCountingMod x m n : ℝ) := Nat.cast_nonneg _
  have hpi_le : (Nat.primeCountingMod x m n : ℝ) ≤ x := by
    have hcard : Nat.primeCountingMod x m n ≤ ⌊x⌋₊ := by
      rw [Nat.primeCountingMod_def]
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx0)
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral x / (m.totient : ℝ) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hx) (by positivity)
  have hli_le : TauCeti.Real.logIntegral x / (m.totient : ℝ) ≤ x / Real.log 2 := by
    have h1 : TauCeti.Real.logIntegral x ≤ (x - 2) / Real.log 2 := by
      rw [TauCeti.Real.logIntegral_def]
      simpa using TauCeti.Real.integral_inv_log_pow_le 1 one_lt_two hx
    have h2 : (x - 2) / Real.log 2 ≤ x / Real.log 2 :=
      div_le_div_of_nonneg_right (by linarith) (Real.log_pos one_lt_two).le
    exact (div_le_self (TauCeti.Real.logIntegral_nonneg hx) htot1).trans (h1.trans h2)
  rw [abs_le]
  have hrw : (1 + 1 / Real.log 2) * x = x + x / Real.log 2 := by ring
  rw [hrw]
  exact ⟨by linarith, by linarith⟩

/-! ### Uniform Siegel–Walfisz theorem for `Nat.primeCountingMod` -/

private lemma abs_integral_thetaIntMod_sub_initial_le {x c : ℝ} (hx : 9 ≤ x) (hc : c ≤ 1 / 2)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    |∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      (1 / Real.log 2 + 1 / Real.log 2 ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqx_ge3 : 3 ≤ Real.sqrt x := by
    have h9 : Real.sqrt 9 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h9
  have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hmono : ∫ t in (2 : ℝ)..Real.sqrt x,
      |(Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      ∫ _t in (2 : ℝ)..Real.sqrt x, (1 / Real.log 2 + 1 / Real.log 2 ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_thetaIntMod_sub_div_mul_log_sq one_lt_two (by linarith) m n).abs
      intervalIntegrable_const fun t ht ↦ ?_
    have ht2 : 2 ≤ t := ht.1
    have ht_pos : 0 < t := by linarith
    have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two ht2
    have hlogt_pos : 0 < Real.log t := hlog2_pos.trans_le hlogt_ge
    have hR_le : |Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)| ≤ t * Real.log t + t := by
      have h1 : 0 ≤ Chebyshev.thetaIntMod t m n := thetaIntMod_nonneg t m n
      have h2 : Chebyshev.thetaIntMod t m n ≤ t * Real.log t := thetaIntMod_le_mul_log ht2 m n
      have h3 : 0 ≤ t / (m.totient : ℝ) := by positivity
      have h4 : t / (m.totient : ℝ) ≤ t := div_le_self ht_pos.le htot1
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
    calc
      |Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)| / (t * Real.log t ^ 2)
        ≤ (t * Real.log t + t) / (t * Real.log t ^ 2) :=
          div_le_div_of_nonneg_right hR_le (by positivity)
      _ = 1 / Real.log t + 1 / Real.log t ^ 2 := by
          field_simp [ht_pos.ne', hlogt_pos.ne']
      _ ≤ 1 / Real.log 2 + 1 / Real.log 2 ^ 2 := add_le_add
          (one_div_le_one_div_of_le hlog2_pos hlogt_ge)
          (one_div_le_one_div_of_le (pow_pos hlog2_pos 2)
            (pow_le_pow_left₀ hlog2_pos.le hlogt_ge 2))
  calc
    |∫ t in (2 : ℝ)..Real.sqrt x,
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)|
      ≤ ∫ t in (2 : ℝ)..Real.sqrt x,
          |(Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs (by linarith)
    _ ≤ (Real.sqrt x - 2) * (1 / Real.log 2 + 1 / Real.log 2 ^ 2) :=
        hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    _ ≤ Real.sqrt x * (1 / Real.log 2 + 1 / Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (x * Real.exp (-c * Real.sqrt (Real.log x))) *
          (1 / Real.log 2 + 1 / Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_right (sqrt_le_mul_exp_neg_sqrt (by linarith) hc) (by positivity)
    _ = (1 / Real.log 2 + 1 / Real.log 2 ^ 2) * x *
          Real.exp (-c * Real.sqrt (Real.log x)) := by ring

private lemma abs_integral_thetaIntMod_sub_tail_le {A C₁ c₁ c x : ℝ} (hA : 0 < A)
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hc_le : c ≤ c₁ / Real.sqrt 2)
    (hx9 : 9 ≤ x) (hxA : Real.exp (2 * (2 : ℝ) ^ A) ≤ x)
    {m : ℕ} (hm : 1 ≤ m) (hm_le : (m : ℝ) ≤ (Real.log x) ^ A) {n : ℕ}
    (hcop : Nat.Coprime m n)
    (hθ : ∀ t : ℝ, 3 ≤ t → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log t) ^ (A + 1) →
      ∀ r : ℕ, Nat.Coprime q r →
        |Chebyshev.thetaIntMod t q r - t / (q.totient : ℝ)| ≤
          C₁ * t * Real.exp (-c₁ * Real.sqrt (Real.log t))) :
    |∫ t in Real.sqrt x..x,
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      (C₁ / Real.log 2 ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqx_ge3 : 3 ≤ Real.sqrt x := by
    have h9 : Real.sqrt 9 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx9
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h9
  have hsqx_le_x : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_self_iff]; exact Or.inr (by linarith)
  have hlogx_ge2A : 2 * (2 : ℝ) ^ A ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxA
  have hmono : ∫ t in Real.sqrt x..x,
      |(Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| ≤
      ∫ _t in Real.sqrt x..x,
        (C₁ / Real.log 2 ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
    refine intervalIntegral.integral_mono_on hsqx_le_x
      (intervalIntegrable_thetaIntMod_sub_div_mul_log_sq (by linarith) (by linarith) m n).abs
      intervalIntegrable_const fun t ht ↦ ?_
    have ht3 : 3 ≤ t := hsqx_ge3.trans ht.1
    have ht_pos : 0 < t := by linarith
    have hlogt_ge_half : Real.log x / 2 ≤ Real.log t := by
      rw [← Real.log_sqrt (by linarith : (0 : ℝ) ≤ x)]
      exact Real.log_le_log (by linarith) ht.1
    have hlogt_ge2A : (2 : ℝ) ^ A ≤ Real.log t := by linarith
    have hlogt_ge2 : Real.log 2 ≤ Real.log t := Real.log_le_log zero_lt_two (by linarith)
    have hlogt_pos : 0 < Real.log t := hlog2_pos.trans_le hlogt_ge2
    have hm_le_t : (m : ℝ) ≤ (Real.log t) ^ (A + 1) := by
      calc
        (m : ℝ) ≤ (Real.log x) ^ A := hm_le
        _ = (2 * (Real.log x / 2)) ^ A := by ring_nf
        _ = (2 : ℝ) ^ A * (Real.log x / 2) ^ A :=
            Real.mul_rpow zero_le_two (by linarith)
        _ ≤ Real.log t * (Real.log t) ^ A :=
            mul_le_mul hlogt_ge2A
              (Real.rpow_le_rpow (by linarith) hlogt_ge_half hA.le)
              (by positivity) hlogt_pos.le
        _ = (Real.log t) ^ (A + 1) := by
            rw [Real.rpow_add hlogt_pos, Real.rpow_one, mul_comm]
    have hsqrt_le : Real.sqrt (Real.log x) / Real.sqrt 2 ≤ Real.sqrt (Real.log t) := by
      rw [← Real.sqrt_div hlogx_pos.le]
      exact Real.sqrt_le_sqrt hlogt_ge_half
    have hexp_le : Real.exp (-c₁ * Real.sqrt (Real.log t)) ≤
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : c * Real.sqrt (Real.log x) ≤
          (c₁ / Real.sqrt 2) * Real.sqrt (Real.log x) :=
        mul_le_mul_of_nonneg_right hc_le (Real.sqrt_nonneg _)
      have h2 : (c₁ / Real.sqrt 2) * Real.sqrt (Real.log x) =
          c₁ * (Real.sqrt (Real.log x) / Real.sqrt 2) := by ring
      have h3 : c₁ * (Real.sqrt (Real.log x) / Real.sqrt 2) ≤
          c₁ * Real.sqrt (Real.log t) :=
        mul_le_mul_of_nonneg_left hsqrt_le hc₁.le
      linarith
    have hRt : |Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)| ≤
        C₁ * t * Real.exp (-c * Real.sqrt (Real.log x)) :=
      (hθ t ht3 m hm hm_le_t n hcop).trans
        (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
    calc
      |Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)| / (t * Real.log t ^ 2)
        ≤ (C₁ * t * Real.exp (-c * Real.sqrt (Real.log x))) / (t * Real.log t ^ 2) :=
          div_le_div_of_nonneg_right hRt (by positivity)
      _ = (C₁ / Real.log t ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
          field_simp [ht_pos.ne', hlogt_pos.ne']
      _ ≤ (C₁ / Real.log 2 ^ 2) * Real.exp (-c * Real.sqrt (Real.log x)) := by
          gcongr
  calc
    |∫ t in Real.sqrt x..x,
        (Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)|
      ≤ ∫ t in Real.sqrt x..x,
          |(Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)) / (t * Real.log t ^ 2)| :=
        intervalIntegral.abs_integral_le_integral_abs hsqx_le_x
    _ ≤ (x - Real.sqrt x) *
          ((C₁ / Real.log 2 ^ 2) * Real.exp (-c * Real.sqrt (Real.log x))) :=
        hmono.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
    _ ≤ x * ((C₁ / Real.log 2 ^ 2) * Real.exp (-c * Real.sqrt (Real.log x))) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg x]) (by positivity)
    _ = (C₁ / Real.log 2 ^ 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring

/-- Uniform Siegel–Walfisz theorem for the progression prime counting function
`Nat.primeCountingMod`: for every `A > 0`, there exist `C > 0` and `c > 0` such that
`|π(x; m, n) - Li(x) / φ(m)| ≤ C x exp(-c √(log x))` whenever `x ≥ 3`, `1 ≤ m ≤ (log x)^A`, and
`Nat.Coprime m n`. -/
theorem exists_primeCountingMod_sub_logIntegral_exp_error (A : ℝ) (hA : 0 < A) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (x : ℝ), 3 ≤ x →
      ∀ (m : ℕ), 1 ≤ m → (m : ℝ) ≤ (Real.log x) ^ A →
      ∀ (n : ℕ), Nat.Coprime m n →
        |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
          C * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, hθ⟩ := exists_thetaIntMod_exp_error (A + 1) (by linarith)
  let c : ℝ := min (c₁ / Real.sqrt 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (div_pos hc₁_pos (Real.sqrt_pos.mpr zero_lt_two)) (by norm_num)
  have hc_le_sq : c ≤ c₁ / Real.sqrt 2 := min_le_left _ _
  have hc_le₄ : c ≤ 1 / 4 := min_le_right _ _
  have hsq2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
  have hc_le₁ : c ≤ c₁ := hc_le_sq.trans (div_le_self hc₁_pos.le hsq2_ge1)
  let X₀ : ℝ := max 9 (Real.exp (2 * (2 : ℝ) ^ A))
  have hX₀_ge9 : 9 ≤ X₀ := le_max_left _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_big : ℝ :=
    C₁ + 2 / Real.log 2 + (1 / Real.log 2 + 1 / Real.log 2 ^ 2) + C₁ / Real.log 2 ^ 2
  let C_small : ℝ := (1 + 1 / Real.log 2) * Real.exp (c * Real.sqrt (Real.log X₀))
  refine ⟨max C_big C_small, c, lt_max_of_lt_left (by positivity), hc_pos,
    fun x hx m hm hm_le n hcop ↦ ?_⟩
  by_cases hbig : X₀ ≤ x
  · have hx9 : 9 ≤ x := hX₀_ge9.trans hbig
    have hxA : Real.exp (2 * (2 : ℝ) ^ A) ≤ x := (le_max_right _ _).trans hbig
    have hlogx_ge1 : 1 ≤ Real.log x := one_le_log_of_three_le hx
    have hlogx_pos : 0 < Real.log x := by linarith
    have hsqx_ge3 : 3 ≤ Real.sqrt x := by
      have h9 : Real.sqrt 9 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx9
      rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] at h9
    have htot1 : (1 : ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    let R : ℝ → ℝ := fun t ↦ Chebyshev.thetaIntMod t m n - t / (m.totient : ℝ)
    have hident := primeCountingMod_sub_logIntegral_eq (by linarith : (2 : ℝ) ≤ x) hm n
    have hsplit_int : (∫ t in (2 : ℝ)..x, R t / (t * Real.log t ^ 2)) =
        (∫ t in (2 : ℝ)..Real.sqrt x, R t / (t * Real.log t ^ 2)) +
          ∫ t in Real.sqrt x..x, R t / (t * Real.log t ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_thetaIntMod_sub_div_mul_log_sq one_lt_two (by linarith) m n)
        (intervalIntegrable_thetaIntMod_sub_div_mul_log_sq (by linarith) (by linarith) m n)).symm
    have hterm1 : |R x / Real.log x| ≤ C₁ * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      have hm_le1 : (m : ℝ) ≤ (Real.log x) ^ (A + 1) :=
        hm_le.trans (Real.rpow_le_rpow_of_exponent_le hlogx_ge1 (by linarith))
      have hexp : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
          Real.exp (-c * Real.sqrt (Real.log x)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg (Real.log x)])
      rw [abs_div, abs_of_pos hlogx_pos]
      exact (div_le_self (abs_nonneg _) hlogx_ge1).trans
        ((hθ x hx m hm hm_le1 n hcop).trans (mul_le_mul_of_nonneg_left hexp (by positivity)))
    have hterm2 : |(2 / Real.log 2) / (m.totient : ℝ)| ≤
        (2 / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [abs_of_nonneg (by positivity)]
      have h1 : (2 / Real.log 2) / (m.totient : ℝ) ≤ 2 / Real.log 2 :=
        div_le_self (by positivity) htot1
      have h2 : (1 : ℝ) ≤ x * Real.exp (-c * Real.sqrt (Real.log x)) :=
        (by linarith : (1 : ℝ) ≤ Real.sqrt x).trans (sqrt_le_mul_exp_neg_sqrt hx (by linarith))
      calc
        (2 / Real.log 2) / (m.totient : ℝ) ≤ (2 / Real.log 2) * 1 := by linarith
        _ ≤ (2 / Real.log 2) * (x * Real.exp (-c * Real.sqrt (Real.log x))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 / Real.log 2) * x * Real.exp (-c * Real.sqrt (Real.log x)) := by ring
    have hterm3 := abs_integral_thetaIntMod_sub_initial_le hx9 (by linarith : c ≤ 1 / 2) hm n
    have hterm4 := abs_integral_thetaIntMod_sub_tail_le hA hC₁_pos hc₁_pos hc_le_sq hx9 hxA
      hm hm_le hcop hθ
    have htotal : |(Nat.primeCountingMod x m n : ℝ) -
        TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
        C_big * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [hident]
      change |R x / Real.log x + (2 / Real.log 2) / (m.totient : ℝ) +
          ∫ t in (2 : ℝ)..x, R t / (t * Real.log t ^ 2)| ≤ _
      rw [hsplit_int]
      have htri1 := abs_add_le
        (R x / Real.log x + (2 / Real.log 2) / (m.totient : ℝ))
        ((∫ t in (2 : ℝ)..Real.sqrt x, R t / (t * Real.log t ^ 2)) +
          ∫ t in Real.sqrt x..x, R t / (t * Real.log t ^ 2))
      have htri2 := abs_add_le (R x / Real.log x) ((2 / Real.log 2) / (m.totient : ℝ))
      have htri3 := abs_add_le
        (∫ t in (2 : ℝ)..Real.sqrt x, R t / (t * Real.log t ^ 2))
        (∫ t in Real.sqrt x..x, R t / (t * Real.log t ^ 2))
      dsimp only [C_big]
      linarith
    exact htotal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_pos _).le)
  · push Not at hbig
    have htriv := abs_primeCountingMod_sub_logIntegral_le_of_two_le (x := x) (by linarith) hm n
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hbig.le
    have hexp_ge : 1 ≤ Real.exp (c * Real.sqrt (Real.log X₀)) *
        Real.exp (-c * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hlog_le])
    calc
      |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)|
        ≤ ((1 + 1 / Real.log 2) * x) * 1 := by linarith
      _ ≤ ((1 + 1 / Real.log 2) * x) *
            (Real.exp (c * Real.sqrt (Real.log X₀)) *
              Real.exp (-c * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = C_small * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C_big C_small * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _

/-! ### Fixed-modulus Prime Number Theorem in arithmetic progressions -/

/-- Fixed-modulus Prime Number Theorem for arithmetic progressions with de la Vallée Poussin error
term: for every `m > 0` and `n` with `Nat.Coprime m n`, there exist `α > 0` and `C > 0` such that
`|π(x; m, n) - Li(x) / φ(m)| ≤ C x exp(-(1/2) α √(log x))` for all `x ≥ 2`. -/
theorem exists_primeCountingMod_sub_logIntegral_bound {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ α > 0, ∃ C > 0, ∀ x ≥ 2,
      |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)| ≤
        C * x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x)) := by
  obtain ⟨C₁, c₁, hC₁_pos, hc₁_pos, hSW⟩ :=
    exists_primeCountingMod_sub_logIntegral_exp_error 1 one_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let X₁ : ℝ := max 3 (Real.exp (m : ℝ))
  let C_small : ℝ := (1 + 1 / Real.log 2) * Real.exp (c₁ * Real.sqrt (Real.log X₁))
  refine ⟨2 * c₁, by positivity, max C₁ C_small, lt_max_of_lt_left hC₁_pos, fun x hx ↦ ?_⟩
  have hcoef : -(1 / 2 : ℝ) * (2 * c₁) = -c₁ := by ring
  rw [hcoef]
  by_cases hbig : X₁ ≤ x
  · have hx3 : 3 ≤ x := (le_max_left _ _).trans hbig
    have hm_le : (m : ℝ) ≤ (Real.log x) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have h1 : Real.exp (m : ℝ) ≤ x := (le_max_right _ _).trans hbig
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
    exact (hSW x hx3 m hm hm_le n hcop).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) (Real.exp_pos _).le)
  · push Not at hbig
    have htriv := abs_primeCountingMod_sub_logIntegral_le_of_two_le hx hm n
    have hlog_le : Real.log x ≤ Real.log X₁ := Real.log_le_log (by linarith) hbig.le
    have hexp_ge : 1 ≤ Real.exp (c₁ * Real.sqrt (Real.log X₁)) *
        Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [Real.sqrt_le_sqrt hlog_le])
    calc
      |(Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ)|
        ≤ ((1 + 1 / Real.log 2) * x) * 1 := by linarith
      _ ≤ ((1 + 1 / Real.log 2) * x) *
            (Real.exp (c₁ * Real.sqrt (Real.log X₁)) *
              Real.exp (-c₁ * Real.sqrt (Real.log x))) :=
          mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      _ = C_small * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
          dsimp only [C_small]; ring
      _ ≤ max C₁ C_small * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
          gcongr; exact le_max_right _ _

/-- Big-O formulation of the fixed-modulus Prime Number Theorem for arithmetic progressions:
for every `m > 0` and `n` with `Nat.Coprime m n`, there exists `α > 0` such that
`π(x; m, n) - Li(x) / φ(m) = O(x exp(-(1/2) α √(log x)))` as `x → ∞`. -/
theorem exists_primeCountingMod_sub_logIntegral_isBigO {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    ∃ α > 0, (fun x : ℝ ↦
        (Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ))
      =O[Filter.atTop] (fun x : ℝ ↦ x * Real.exp (-(1 / 2) * α * Real.sqrt (Real.log x))) := by
  obtain ⟨α, hα_pos, C, _, hC⟩ := exists_primeCountingMod_sub_logIntegral_bound hm hcop
  refine ⟨α, hα_pos, Asymptotics.IsBigO.of_bound C ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  simpa [mul_assoc] using hC x hx

private lemma isLittleO_mul_exp_neg_sqrt_div_log {c : ℝ} (hc : 0 < c) {d : ℝ} (hd : 0 < d) :
    (fun x : ℝ ↦ x * Real.exp (-c * Real.sqrt (Real.log x))) =o[Filter.atTop]
      (fun x : ℝ ↦ x / (d * Real.log x)) := by
  have htend_zero : Tendsto
      (fun x : ℝ ↦ d * Real.log x * Real.exp (-c * Real.sqrt (Real.log x))) atTop (nhds 0) := by
    refine squeeze_zero' (g := fun x : ℝ ↦ (6 * d / c ^ 3) / Real.sqrt (Real.log x)) ?_ ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      set u : ℝ := Real.sqrt (Real.log x)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hlog_pos
      have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlog_pos.le
      have hpow : (c * u) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (c * u) :=
        Real.pow_div_factorial_le_exp (c * u) (by positivity) 3
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfac] at hpow
      have hexp_le : Real.exp (-c * u) ≤ 6 / (c * u) ^ 3 := by
        rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
        have h1 : (c * u) ^ 3 / 6 * Real.exp (-(c * u)) ≤ 1 := by
          calc
            (c * u) ^ 3 / 6 * Real.exp (-(c * u))
              ≤ Real.exp (c * u) * Real.exp (-(c * u)) :=
                mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        rw [Real.exp_neg] at h1
        linarith
      calc
        d * Real.log x * Real.exp (-c * u)
          ≤ d * u ^ 2 * (6 / (c * u) ^ 3) := by
            rw [hu_sq]; exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (6 * d / c ^ 3) / u := by
            field_simp [hc.ne', hu_pos.ne']
    · exact tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx h0
    exact absurd h0 (div_pos (by linarith) (mul_pos hd (Real.log_pos (by linarith)))).ne'
  · refine htend_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog0 : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hx0, hd.ne', hlog0]

/-- Prime Number Theorem for arithmetic progressions: for every `m > 0` and `n` with
`Nat.Coprime m n`, `π(x; m, n) ~ x / (φ(m) log x)` as `x → ∞`. -/
theorem primeCountingMod_isEquivalent_div_log {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) :
    (fun x : ℝ ↦ (Nat.primeCountingMod x m n : ℝ)) ~[Filter.atTop]
      (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x)) := by
  have htot_pos : (0 : ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  obtain ⟨α, hα_pos, hbigO⟩ := exists_primeCountingMod_sub_logIntegral_isBigO hm hcop
  have herr : (fun x : ℝ ↦
      (Nat.primeCountingMod x m n : ℝ) - TauCeti.Real.logIntegral x / (m.totient : ℝ))
      =o[Filter.atTop] (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x)) := by
    refine hbigO.trans_isLittleO ?_
    have h := isLittleO_mul_exp_neg_sqrt_div_log (c := (1 / 2) * α) (by positivity) htot_pos
    simpa [neg_mul] using h
  have hli_o : (fun x : ℝ ↦
      TauCeti.Real.logIntegral x / (m.totient : ℝ) - x / ((m.totient : ℝ) * Real.log x))
      =o[Filter.atTop] (fun x : ℝ ↦ x / ((m.totient : ℝ) * Real.log x)) := by
    have h1 := (TauCeti.Real.logIntegral_isEquivalent_div_log.isLittleO.const_mul_left
      (m.totient : ℝ)⁻¹).const_mul_right (inv_ne_zero htot_pos.ne')
    exact h1.congr (fun x ↦ by simp only [Pi.sub_apply]; ring)
      (fun x ↦ by field_simp [htot_pos.ne'])
  exact (herr.add hli_o).congr_left fun x ↦ by simp only [Pi.sub_apply]; ring

end Papers.arxiv_2309_16007
