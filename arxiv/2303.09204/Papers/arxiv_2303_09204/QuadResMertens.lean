module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.KroneckerCert
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.DirichletCharacter.PartialSum
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Mertens' Theorem and Quadratic-Residue Prime Sums (Proposition 2)

This file formalizes Proposition 2 (`prop:apostol_primes_beta`, `main.tex:280-286`) of Kenison,
Nosan, Shirmohammadi, and Worrell, *The Membership Problem for Hypergeometric Sequences with
Quadratic Parameters*, together with completely explicit, primitive-recursively certifiable
effective bounds used in Theorem 5 (`theo:bigprimespolyT`) and Theorem 13 (`theo-decide-quad`).

## Main definitions

- `Papers.arxiv_2303_09204.quadResPrimeSum`: weighted prime sum `∑_{p ≤ x, a ∈ L_p} log p / p`.

## Main results

- `Papers.arxiv_2303_09204.mertens_first_effective`: effective Mertens' first theorem
  `|∑_{p ≤ x} log p / p - log x| ≤ 10` for all `x ≥ 1`.
- `Papers.arxiv_2303_09204.exists_kroneckerL1Cert`: every non-square `a ∈ ℤ` admits a valid
  `kroneckerL1Cert a N = true`.
- `Papers.arxiv_2303_09204.quadResMertens_effective`: effective bound
  `|quadResPrimeSum a x - (1 / 2) * log x| ≤ 7 * N + |a| + 10` whenever `kroneckerL1Cert a N`.
- `Papers.arxiv_2303_09204.prop_apostol_primes_beta`: Proposition 2 (`main.tex:280-286`).
-/

namespace Papers.arxiv_2303_09204

open scoped ArithmeticFunction.vonMangoldt ComplexOrder
open Filter MeasureTheory

public section

/-! ### Section 1: Effective Abel Summation for `L(1, χ)` and Certificate Existence -/

private lemma not_isSquare_four_mul {a : ℤ} (ha : ¬ IsSquare a) : ¬ IsSquare (4 * a) := by
  rintro ⟨k, hk⟩
  have h2dvd : (2 : ℤ) ∣ k * k := ⟨2 * a, by linarith⟩
  have h2k : (2 : ℤ) ∣ k := Int.prime_two.dvd_or_dvd h2dvd |>.elim id id
  rcases h2k with ⟨m, rfl⟩
  exact ha ⟨m, by linarith⟩

private lemma ne_zero_of_not_isSquare {a : ℤ} (ha : ¬ IsSquare a) : a ≠ 0 := by
  rintro rfl; exact ha ⟨0, by ring⟩

private lemma kronecker_four_mod4 (a : ℤ) : (4 * a : ℤ) ≡ 0 [ZMOD 4] := by
  rw [Int.modEq_zero_iff_dvd]; exact dvd_mul_right 4 a

private lemma abel_tail_LFunction_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖χ.LFunction 1 - ∑ k ∈ Finset.Icc 1 N, χ k / (k : ℂ)‖ ≤ 2 * (q : ℝ) / (N : ℝ) := by
  have hL := DirichletCharacter.LFunction_eq_mul_integral χ hχ (by norm_num : 0 < (1 : ℂ).re)
  rw [one_mul] at hL
  set S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, χ k
  set g : ℝ → ℂ := fun t ↦ S ⌊t⌋₊ * (t : ℂ) ^ (-(1 + 1 : ℂ))
  have hS_bound : ∀ n : ℕ, ‖S n‖ ≤ (q : ℝ) := fun n ↦
    DirichletCharacter.norm_sum_Icc_le_level χ hχ n
  have hnorm_g : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ (q : ℝ) * t ^ (-2 : ℝ) := by
    intro t ht
    simp only [g, norm_mul]
    have hpow : ‖(t : ℂ) ^ (-(1 + 1 : ℂ))‖ = t ^ (-2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; congr 1; norm_num
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (hS_bound ⌊t⌋₊) (Real.rpow_nonneg ht.le _)
  have hint_rpow : ∀ a : ℝ, 0 < a → IntegrableOn (fun t : ℝ ↦ (q : ℝ) * t ^ (-2 : ℝ))
      (Set.Ioi a) volume := fun a ha ↦
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha).const_mul _
  have hmeas_g : Measurable g :=
    (Measurable.comp (f := Nat.floor) (g := S) measurable_from_top Nat.measurable_floor).mul
      (Complex.continuous_ofReal.measurable.pow_const (-(1 + 1 : ℂ)))
  have hint_g : ∀ a : ℝ, 0 < a → IntegrableOn g (Set.Ioi a) volume := fun a ha ↦ by
    refine (hint_rpow a ha).mono' hmeas_g.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hnorm_g t (lt_trans ha ht)
  have hsplit : ∫ t in Set.Ioi (1 : ℝ), g t =
      (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), g t) + ∫ t in Set.Ioi (N : ℝ), g t := by
    have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
    have hdisj : Disjoint (Set.Ioc (1 : ℝ) (N : ℝ)) (Set.Ioi (N : ℝ)) :=
      Set.Ioc_disjoint_Ioi le_rfl
    have hint1 : IntegrableOn g (Set.Ioc (1 : ℝ) (N : ℝ)) volume :=
      (hint_g 1 one_pos).mono_set Set.Ioc_subset_Ioi_self
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 (hint_g N (by exact_mod_cast hN))]
  have hunit_step : ∀ m : ℕ, 1 ≤ m →
      ∫ t in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), g t =
        S m * (((m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by
    intro m hm
    have hcongr : Set.EqOn g (fun t ↦ S m * (t : ℂ) ^ (-(1 + 1 : ℂ)))
        (Set.Ioo (m : ℝ) ((m + 1 : ℕ) : ℝ)) := by
      intro t ht
      have hfl : ⌊t⌋₊ = m := by
        rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) ht.1.le)]
        exact ⟨ht.1.le, by simpa using ht.2⟩
      simp only [g, hfl]
    have hae : g =ᵐ[volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))]
        fun t ↦ S m * (t : ℂ) ^ (-(1 + 1 : ℂ)) := by
      change ∀ᵐ t ∂(volume.restrict (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ))),
        g t = S m * (t : ℂ) ^ (-(1 + 1 : ℂ))
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := ((m + 1 : ℕ) : ℝ)))]
        with t ht hmem
      exact hcongr ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩
    rw [setIntegral_congr_ae measurableSet_Ioc (by
      filter_upwards [ae_restrict_iff' measurableSet_Ioc |>.mp hae] with t ht; exact ht)]
    rw [integral_const_mul]; congr 1
    have hpow_eq : ∀ t ∈ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ),
        (t : ℂ) ^ (-(1 + 1 : ℂ)) = ((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
      intro t ht
      have htpos : 0 < t := lt_trans (Nat.cast_pos.mpr hm) ht.1
      rw [show -(1 + 1 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow htpos.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hpow_eq]
    have hcoe : (∫ x : ℝ in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), ((x ^ (-2 : ℝ) : ℝ) : ℂ)) =
        ((∫ x : ℝ in Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ), x ^ (-2 : ℝ) : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ)
    rw [hcoe]; congr 1
    rw [← intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ m)]
    have h0_nmem : (0 : ℝ) ∉ Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ m)]
      rintro ⟨h1, _⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      linarith
    rw [integral_rpow (Or.inr ⟨by norm_num, h0_nmem⟩)]
    have hr1 : ((m + 1 : ℕ) : ℝ) ^ ((-2 : ℝ) + 1) = ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hr2 : (m : ℝ) ^ ((-2 : ℝ) + 1) = (m : ℝ)⁻¹ := by
      rw [show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [hr1, hr2]; ring
  have hIoc_eq : ∀ M : ℕ, 1 ≤ M →
      ∫ t in Set.Ioc (1 : ℝ) (M : ℝ), g t =
        (∑ k ∈ Finset.Icc 1 M, χ k / (k : ℂ)) - S M / (M : ℂ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [S]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hunion : Set.Ioc (1 : ℝ) ((m + 1 : ℕ) : ℝ) =
            Set.Ioc (1 : ℝ) (m : ℝ) ∪ Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
          (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast hm1)
            (by exact_mod_cast Nat.le_succ m)).symm
        have hdisj : Disjoint (Set.Ioc (1 : ℝ) (m : ℝ)) (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) :=
          Set.Ioc_disjoint_Ioc_of_le le_rfl
        have hint_a : IntegrableOn g (Set.Ioc (1 : ℝ) (m : ℝ)) volume :=
          (hint_g 1 one_pos).mono_set Set.Ioc_subset_Ioi_self
        have hint_b : IntegrableOn g (Set.Ioc (m : ℝ) ((m + 1 : ℕ) : ℝ)) volume :=
          (hint_g m (Nat.cast_pos.mpr hm1)).mono_set Set.Ioc_subset_Ioi_self
        rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_a hint_b,
          ih hm1, hunit_step m hm1]
        have hS_succ : S (m + 1) = S m + χ (m + 1) := by
          simp only [S, Finset.sum_Icc_succ_top (Nat.succ_pos m), Nat.cast_add, Nat.cast_one]
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), hS_succ]; push_cast; ring
  have hdiff : χ.LFunction 1 - ∑ k ∈ Finset.Icc 1 N, χ k / (k : ℂ) =
      -S N / (N : ℂ) + ∫ t in Set.Ioi (N : ℝ), g t := by
    rw [hL, hsplit, hIoc_eq N hN]; ring
  rw [hdiff]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : ‖-S N / (N : ℂ)‖ ≤ (q : ℝ) / (N : ℝ) := by
    rw [norm_div, norm_neg, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hS_bound N) hNpos.le
  have h2 : ‖∫ t in Set.Ioi (N : ℝ), g t‖ ≤ (q : ℝ) / (N : ℝ) := by
    calc ‖∫ t in Set.Ioi (N : ℝ), g t‖
        ≤ ∫ t in Set.Ioi (N : ℝ), ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (N : ℝ), (q : ℝ) * t ^ (-2 : ℝ) :=
          setIntegral_mono_on (hint_g N hNpos).norm (hint_rpow N hNpos) measurableSet_Ioi
            fun t ht ↦ hnorm_g t (lt_trans hNpos ht)
      _ = (q : ℝ) * ∫ t in Set.Ioi (N : ℝ), t ^ (-2 : ℝ) := integral_const_mul _ _
      _ = (q : ℝ) / (N : ℝ) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hNpos,
            show (-2 : ℝ) + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; ring
  calc ‖-S N / (N : ℂ) + ∫ t in Set.Ioi (N : ℝ), g t‖
      ≤ ‖-S N / (N : ℂ)‖ + ‖∫ t in Set.Ioi (N : ℝ), g t‖ := norm_add_le _ _
    _ ≤ (q : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) := add_le_add h1 h2
    _ = 2 * (q : ℝ) / (N : ℝ) := by ring

private lemma kronecker_L1_re_approx {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ L1 : ℝ, 0 < L1 ∧
      ∀ N : ℕ, 1 ≤ N →
        |L1 - ∑ k ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ)| ≤
          2 * (4 * (a.natAbs : ℝ)) / (N : ℝ) := by
  have ha0 : a ≠ 0 := ne_zero_of_not_isSquare ha
  have hD0 : (4 * a : ℤ) ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hD4 : (4 * a : ℤ) ≡ 0 [ZMOD 4] ∨ (4 * a : ℤ) ≡ 1 [ZMOD 4] := Or.inl (kronecker_four_mod4 a)
  have hq_pos : 0 < (4 * a : ℤ).natAbs := Int.natAbs_pos.mpr hD0
  have : NeZero (4 * a : ℤ).natAbs := ⟨hq_pos.ne'⟩
  set χ := TauCeti.kroneckerChar ℂ (4 * a) hD4 hD0
  have hχ_quad : χ.IsQuadratic := TauCeti.kroneckerChar_isQuadratic hD4 hD0
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦
    not_isSquare_four_mul ha ((TauCeti.kroneckerChar_eq_one_iff_isSquare hD4 hD0).mp h1)
  have hL_pos : 0 < χ.LFunction 1 := DirichletCharacter.LFunction_apply_one_pos hχ_quad hχ_ne1
  have hL_re_pos : 0 < (χ.LFunction 1).re := (Complex.lt_def.mp hL_pos).1
  have hL_im : (χ.LFunction 1).im = 0 := (Complex.lt_def.mp hL_pos).2.symm
  refine ⟨(χ.LFunction 1).re, hL_re_pos, fun N hN ↦ ?_⟩
  have hab := abel_tail_LFunction_one χ hχ_ne1 hN
  have hq_eq : ((4 * a : ℤ).natAbs : ℝ) = 4 * (a.natAbs : ℝ) := by rw [Int.natAbs_mul]; norm_num
  rw [hq_eq] at hab
  have hsum_cast : (∑ k ∈ Finset.Icc 1 N, χ k / (k : ℂ)) =
      ((∑ k ∈ Finset.Icc 1 N, (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [TauCeti.kroneckerChar_natCast]; push_cast; rfl
  have hL_cast : χ.LFunction 1 = (((χ.LFunction 1).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hL_im])
  rw [hL_cast, hsum_cast, ← Complex.ofReal_sub, Complex.norm_real] at hab
  exact hab

/-- Every non-square integer `a` admits a finite certificate `N` with
`kroneckerL1Cert a N = true`. -/
theorem exists_kroneckerL1Cert {a : ℤ} (ha : ¬ IsSquare a) :
    ∃ N : ℕ, kroneckerL1Cert a N = true := by
  obtain ⟨L1, hL1_pos, happrox⟩ := kronecker_L1_re_approx ha
  have ha0 : a ≠ 0 := ne_zero_of_not_isSquare ha
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (6 * (4 * (a.natAbs : ℝ)) / L1)
  have hN1 : 1 ≤ max 1 N := le_max_left 1 N
  refine ⟨max 1 N, (kroneckerL1Cert_iff a (max 1 N)).mpr ⟨ha0, hN1, ?_⟩⟩
  have hN_pos : (0 : ℝ) < ((max 1 N : ℕ) : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge : 6 * (4 * (a.natAbs : ℝ)) / L1 < ((max 1 N : ℕ) : ℝ) :=
    lt_of_lt_of_le hN_gt (by exact_mod_cast le_max_right 1 N)
  have h6q : 6 * (4 * (a.natAbs : ℝ)) / ((max 1 N : ℕ) : ℝ) < L1 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hL1_pos).mp hN_ge
    linarith
  have hab := (abs_sub_le_iff.mp (happrox (max 1 N) hN1)).1
  have hsub : 6 * (4 * (a.natAbs : ℝ)) / ((max 1 N : ℕ) : ℝ) -
      2 * (4 * (a.natAbs : ℝ)) / ((max 1 N : ℕ) : ℝ) =
      4 * (4 * (a.natAbs : ℝ)) / ((max 1 N : ℕ) : ℝ) := by ring
  linarith

/-! ### Section 2: Effective Mertens' First Theorem -/

private lemma sum_Icc_log_bounds {X : ℕ} (hX : 1 ≤ X) :
    (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) ∧
    ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) ≤ (X : ℝ) * Real.log (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  constructor
  · have hpow_le := Real.pow_div_factorial_le_exp (X : ℝ) hXpos.le X
    have hfac_pos : (0 : ℝ) < (X.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos X)
    have hle_fac : (X : ℝ) ^ X / Real.exp (X : ℝ) ≤ (X.factorial : ℝ) := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith [(div_le_iff₀ hfac_pos).mp hpow_le]
    have hlog_le : Real.log ((X : ℝ) ^ X / Real.exp (X : ℝ)) ≤ Real.log (X.factorial : ℝ) :=
      Real.log_le_log (div_pos (pow_pos hXpos X) (Real.exp_pos _)) hle_fac
    rw [Real.log_div (pow_ne_zero X hXpos.ne') (Real.exp_pos _).ne',
      Real.log_pow, Real.log_exp] at hlog_le
    have hfac_log : Real.log (X.factorial : ℝ) = ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) := by
      clear hpow_le hle_fac hlog_le hfac_pos hXpos hX
      induction X with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Finset.sum_Icc_succ_top (Nat.succ_pos m), Nat.cast_mul,
          Real.log_mul (by positivity) (by positivity), ih, add_comm]
    linarith
  · calc ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)
        ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦
            Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1)
              (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
      _ = (X : ℝ) * Real.log (X : ℝ) := by simp [Finset.sum_const, Nat.card_Icc]

private lemma sum_Icc_log_eq_sum_vonMangoldt_div (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, Λ d :=
    Finset.sum_congr rfl fun n _ ↦ (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, Λ d =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ n then Λ d else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn1,
      le_trans (Nat.le_of_dvd hn1 hdvd) hnX⟩, hdvd⟩, fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1
  have hcard : ((Finset.Icc 1 X).filter (fun n ↦ d ∣ n)).card = X / d := by
    have hbij : ((Finset.Icc 1 X).filter (fun n ↦ d ∣ n)) =
        Finset.image (fun m ↦ m * d) (Finset.Icc 1 (X / d)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, ⟨m, rfl⟩⟩
        exact ⟨m, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, by ring⟩
      · rintro ⟨m, ⟨hm1, hmX⟩, rfl⟩
        exact ⟨⟨by nlinarith, (Nat.le_div_iff_mul_le hd1).mp hmX⟩, ⟨m, by ring⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Nat.eq_of_mul_eq_mul_right hd1 hab)]
    simp [Nat.card_Icc]
  exact_mod_cast hcard

private lemma minFac_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    (p ^ k).minFac = p := by
  have hne1 : p ^ k ≠ 1 := by
    have hge : p ≤ p ^ k := Nat.le_self_pow hk.ne' p
    have := hp.two_le; omega
  have hm_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
  have hm_dvd_pow : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd _
  have hm_dvd : (p ^ k).minFac ∣ p := hm_prime.dvd_of_dvd_pow hm_dvd_pow
  exact (hp.eq_one_or_self_of_dvd _ hm_dvd).resolve_left hm_prime.ne_one

private lemma sum_higher_primePow_vonMangoldt_div_le (X : ℕ) :
    ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ) ≤ 8 := by
  classical
  have hstep1 : ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ) ≤
      ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hsub : ∀ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime),
        Λ d / (d : ℝ) ≤ ∑ p ∈ Nat.primesLE X,
          if ∃ k : ℕ, 2 ≤ k ∧ d = p ^ k then Real.log (p : ℝ) / (d : ℝ) else 0 := by
      intro d hd
      have hd' := Finset.mem_filter.mp hd
      by_cases hpp : IsPrimePow d
      · rw [ArithmeticFunction.vonMangoldt_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hpp h)]
        rcases hpp with ⟨p, k, hp_nat, hk, rfl⟩
        have hp : p.Prime := Nat.prime_iff.mpr hp_nat
        have hmin : (p ^ k).minFac = p := minFac_prime_pow hp hk
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have hk1 : k = 1 := by omega
          subst hk1; rw [pow_one] at hd'; exact hd'.2 hp
        have hp_le : p ≤ X := le_trans (Nat.le_self_pow (by omega) p) (Finset.mem_Icc.mp hd'.1).2
        have hp_mem : p ∈ Nat.primesLE X := (Nat.mem_primesLE).mpr ⟨hp_le, hp⟩
        rw [hmin]
        have hsing := Finset.single_le_sum (s := Nat.primesLE X)
          (f := fun q ↦ if ∃ k' : ℕ, 2 ≤ k' ∧ p ^ k = q ^ k'
            then Real.log (q : ℝ) / ((p ^ k : ℕ) : ℝ) else 0)
          (fun q hq ↦ by
            split_ifs
            · exact div_nonneg (Real.log_nonneg (by
                exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)) (Nat.cast_nonneg _)
            · exact le_rfl) hp_mem
        simpa [show ∃ k' : ℕ, 2 ≤ k' ∧ p ^ k = p ^ k' from ⟨k, hk2, rfl⟩] using hsing
      · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
        refine Finset.sum_nonneg fun q hq ↦ ?_
        split_ifs
        · exact div_nonneg (Real.log_nonneg (by
            exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_le)) (Nat.cast_nonneg _)
        · exact le_rfl
    calc ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ)
        ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime),
            ∑ p ∈ Nat.primesLE X,
              if ∃ k : ℕ, 2 ≤ k ∧ d = p ^ k then Real.log (p : ℝ) / (d : ℝ) else 0 :=
          Finset.sum_le_sum hsub
      _ = ∑ p ∈ Nat.primesLE X,
            ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime),
              if ∃ k : ℕ, 2 ≤ k ∧ d = p ^ k then Real.log (p : ℝ) / (d : ℝ) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
          have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
          have hpow_sum :
              ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime),
                (if ∃ k : ℕ, 2 ≤ k ∧ d = p ^ k then Real.log (p : ℝ) / (d : ℝ) else 0) ≤
              Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (X + 2), (1 : ℝ) / ((p : ℝ) ^ k) := by
            rw [← Finset.sum_filter, Finset.mul_sum]
            have hsub_img : ((Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime)).filter
                (fun d ↦ ∃ k : ℕ, 2 ≤ k ∧ d = p ^ k) ⊆
                Finset.image (fun k ↦ p ^ k) (Finset.Icc 2 (X + 2)) := by
              intro d hd
              rcases (Finset.mem_filter.mp hd).2 with ⟨k, hk2, rfl⟩
              have hdX : p ^ k ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp hd).1).1).2
              have hklt : k < p ^ k := Nat.lt_pow_self hprime.one_lt
              exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, rfl⟩
            calc _ ≤ ∑ d ∈ Finset.image (fun k ↦ p ^ k) (Finset.Icc 2 (X + 2)),
                    Real.log (p : ℝ) / (d : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ ↦
                    div_nonneg hlogp (Nat.cast_nonneg _)
              _ = ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / ((p ^ k : ℕ) : ℝ) :=
                  Finset.sum_image fun a _ b _ hab ↦ Nat.pow_right_injective hprime.two_le hab
              _ = ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) * (1 / ((p : ℝ) ^ k)) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Nat.cast_pow]; ring
          have hgeom : ∑ k ∈ Finset.Icc 2 (X + 2), (1 : ℝ) / ((p : ℝ) ^ k) ≤
              1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.one_lt
            have hp_ne : (p : ℝ) ≠ 0 := by linarith
            have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have hsum_eq : ∀ M : ℕ, ∑ k ∈ Finset.Icc 2 (M + 2), (1 : ℝ) / ((p : ℝ) ^ k) =
                (1 / (p : ℝ) - 1 / ((p : ℝ) ^ (M + 2))) / ((p : ℝ) - 1) := by
              intro M
              induction M with
              | zero =>
                simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
                field_simp [hp_ne, hp1_pos.ne']
              | succ m ihm =>
                rw [show m + 1 + 2 = (m + 2) + 1 by omega,
                  Finset.sum_Icc_succ_top (by omega), ihm]
                field_simp [hp_ne, hp1_pos.ne']; ring
            rw [hsum_eq X]
            have hnn : 0 ≤ (1 : ℝ) / ((p : ℝ) ^ (X + 2)) := by positivity
            have hle : (1 / (p : ℝ) - 1 / ((p : ℝ) ^ (X + 2))) / ((p : ℝ) - 1) ≤
                (1 / (p : ℝ)) / ((p : ℝ) - 1) :=
              div_le_div_of_nonneg_right (by linarith) hp1_pos.le
            have heq : (1 / (p : ℝ)) / ((p : ℝ) - 1) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              field_simp [hp_ne, hp1_pos.ne']
            linarith
          calc _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
                le_trans hpow_sum (mul_le_mul_of_nonneg_left hgeom hlogp)
            _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
  have hstep2 : ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ m ∈ Finset.Icc 2 (max 2 X), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      have h1 := (Nat.mem_primesLE).mp hp
      exact Finset.mem_Icc.mpr ⟨h1.2.two_le, le_trans h1.1 (le_max_right 2 X)⟩
    · intro m hm _
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      exact div_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hstep3 : ∀ M : ℕ, 2 ≤ M →
      ∑ m ∈ Finset.Icc 2 M, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
        8 * (1 - 1 / Real.sqrt (M : ℝ)) := by
    intro M hM
    have hterm : ∀ m : ℕ, 2 ≤ m →
        Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
      intro m hm2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hcast_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsqrt1_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
      have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
        rw [Real.log_sqrt hm_pos.le] at h1; linarith
      have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have h1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
          4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
        rw [show 4 * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) =
            4 / ((m : ℝ) * Real.sqrt (m : ℝ)) by ring]
        rw [div_le_div_iff₀ (mul_pos hm_pos (by linarith)) (mul_pos hm_pos hsqrt_pos)]
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        have hA : Real.log (m : ℝ) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 * (m : ℝ) * (m : ℝ) := by
          have := mul_le_mul_of_nonneg_right hlog_le (mul_nonneg hm_pos.le hsqrt_pos.le)
          nlinarith
        nlinarith
      have h2 : 1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
          2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        have hsqrt_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by rw [hcast_sub]; linarith)
        have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
          have : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) =
              Real.sqrt (m : ℝ) ^ 2 - Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 := by ring
          rw [this, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hm1_pos.le, hcast_sub]; ring
        have hprod_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
            2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          have hmul1 : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
            calc _ ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
                  mul_le_mul_of_nonneg_right hsqrt_le hsqrt_pos.le
              _ = (m : ℝ) := hsq
          nlinarith
        have hdiff_eq : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
            (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
          field_simp [hsqrt1_pos.ne', hsqrt_pos.ne']
        rw [hdiff_eq, show 2 * ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ))) =
            (2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) /
            (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) by ring]
        rw [div_le_div_iff₀ (mul_pos hm_pos hsqrt_pos) (mul_pos hsqrt1_pos hsqrt_pos)]
        have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by linarith
        have h3 : (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) *
            (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
            2 * ((m : ℝ) * Real.sqrt (m : ℝ)) *
            ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
          rw [hdiff_sq]; linarith
        exact le_of_mul_le_mul_right (by linarith) hsum_pos
      linarith
    have htele : ∀ K : ℕ, 2 ≤ K →
        ∑ m ∈ Finset.Icc 2 K,
          (8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) =
          8 * (1 - 1 / Real.sqrt (K : ℝ)) := by
      intro K hK
      induction K with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 1
        · subst hk; simp
        · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          simp only [Nat.add_sub_cancel]; ring
    calc ∑ m ∈ Finset.Icc 2 M, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ ∑ m ∈ Finset.Icc 2 M,
            8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum fun m hm ↦ hterm m (Finset.mem_Icc.mp hm).1
      _ = 8 * (1 - 1 / Real.sqrt (M : ℝ)) := htele M hM
  have hsqrt_nn : 0 ≤ 1 / Real.sqrt ((max 2 X : ℕ) : ℝ) := by positivity
  calc _ ≤ ∑ m ∈ Finset.Icc 2 (max 2 X), Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        le_trans hstep1 hstep2
    _ ≤ 8 * (1 - 1 / Real.sqrt ((max 2 X : ℕ) : ℝ)) := hstep3 (max 2 X) (le_max_left 2 X)
    _ ≤ 8 := by linarith

/-- **Effective Mertens' first theorem**: for all `x ≥ 1`,
`|∑_{p ≤ x} log p / p - log x| ≤ 10`. -/
theorem mertens_first_effective {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) / (p : ℝ) - Real.log x| ≤ 10 := by
  set X : ℕ := ⌊x⌋₊
  have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlog_bounds := sum_Icc_log_bounds hX1
  rw [sum_Icc_log_eq_sum_vonMangoldt_div] at hlog_bounds
  have hfloor_hi : ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) ≤
      (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]; exact_mod_cast Nat.div_mul_le_self X d
    calc Λ d * ((X / d : ℕ) : ℝ) ≤ Λ d * ((X : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
      _ = (X : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hfloor_lo : (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ) - Chebyshev.psi (X : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    have hpsi : Chebyshev.psi (X : ℝ) = ∑ d ∈ Finset.Icc 1 X, Λ d := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      have h0 : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hpsi, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdiv : (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      have hlt : X ≤ (X / d + 1) * d := by
        have := Nat.div_add_mod X d; have := Nat.mod_lt X hd1; nlinarith
      exact_mod_cast hlt
    calc (X : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((X : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ Λ d * ((X / d : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
  have hpsi_le : Chebyshev.psi (X : ℝ) ≤ 6 * (X : ℝ) := by
    have h1 := Chebyshev.psi_le_const_mul_self hXpos.le
    have hlog4 : Real.log 4 < 2 := by
      have h4 : (4 : ℝ) < Real.exp 2 := by
        have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h2 := Real.log_lt_log (by norm_num) h4; rwa [Real.log_exp] at h2
    nlinarith
  have hLambda_lo : Real.log (X : ℝ) - 1 ≤ ∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ) :=
    le_of_mul_le_mul_left (by linarith [hlog_bounds.1, hfloor_hi]) hXpos
  have hLambda_hi : ∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ) ≤ Real.log (X : ℝ) + 6 :=
    le_of_mul_le_mul_left (by linarith [hlog_bounds.2, hfloor_lo, hpsi_le]) hXpos
  have hsplit_prime : ∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ) =
      (∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) +
        ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime]
    congr 1
    have hfilt : (Finset.Icc 1 X).filter Nat.Prime = Nat.primesLE X := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
  have hhigher_le := sum_higher_primePow_vonMangoldt_div_le X
  have hhigher_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ) :=
    Finset.sum_nonneg fun d _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hlog_x_lo : Real.log (X : ℝ) ≤ Real.log x :=
    Real.log_le_log hXpos (Nat.floor_le (by linarith))
  have hlog_x_hi : Real.log x ≤ Real.log (X : ℝ) + 1 := by
    have h1 : Real.log x ≤ Real.log ((X : ℝ) + 1) :=
      Real.log_le_log (by linarith) (Nat.lt_floor_add_one x).le
    have h2 : Real.log (((X : ℝ) + 1) / (X : ℝ)) ≤ 1 / (X : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < ((X : ℝ) + 1) / (X : ℝ))
      have heq : ((X : ℝ) + 1) / (X : ℝ) - 1 = 1 / (X : ℝ) := by field_simp [hXpos.ne']; ring
      linarith
    rw [Real.log_div (by positivity) hXpos.ne'] at h2
    have hinv : 1 / (X : ℝ) ≤ 1 := by rw [div_le_one hXpos]; exact_mod_cast hX1
    linarith
  rw [abs_le]; constructor <;> linarith

/-! ### Section 3: Effective Quadratic-Residue Mertens Bound & Proposition 2 -/

/-- Weighted sum over primes `p ≤ x` for which `a` is a quadratic residue modulo `p`:
`∑_{p ≤ x, a ∈ L_p} log p / p`. -/
noncomputable def quadResPrimeSum (a : ℤ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,
    ({p : ℕ | IsQuadraticResidueMod a p}).indicator (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p

theorem quadResPrimeSum_eq_sum_filter (a : ℤ) (x : ℝ) [DecidablePred (IsQuadraticResidueMod a)] :
    quadResPrimeSum a x =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ IsQuadraticResidueMod a p),
        Real.log (p : ℝ) / (p : ℝ) := by
  rw [quadResPrimeSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Set.indicator]

private lemma log_div_antitone_Ici_three_mertens {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.log t / t) (Set.Ici (Real.exp 1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 1))
    · refine ContinuousOn.div
        (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht))
        continuous_id.continuousOn fun t ht ↦ ne_of_gt (lt_of_lt_of_le (Real.exp_pos 1) ht)
    · intro t ht
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) (interior_subset ht)
      exact ((Real.differentiableAt_log htpos.ne').div differentiableAt_id
        htpos.ne').differentiableWithinAt
    · intro t ht
      have htge : Real.exp 1 ≤ t := interior_subset ht
      have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos 1) htge
      have hhd : HasDerivAt (fun u : ℝ ↦ Real.log u / u)
          ((t⁻¹ * t - Real.log t * 1) / t ^ 2) t :=
        (Real.hasDerivAt_log htpos.ne').div (hasDerivAt_id t) htpos.ne'
      rw [hhd.deriv, inv_mul_cancel₀ htpos.ne', mul_one]
      have hlog : 1 ≤ Real.log t := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) htge
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t)
  exact hanti (le_trans he.le hx) (le_trans he.le (le_trans hx hxy)) hxy

private lemma abs_sum_kronecker_log_div_le {a : ℤ} (ha : ¬ IsSquare a) (X : ℕ) (hX : 1 ≤ X) :
    |∑ n ∈ Finset.Icc 1 X, (TauCeti.kroneckerSym (4 * a) (n : ℤ) : ℝ) *
        Real.log (n : ℝ) / (n : ℝ)| ≤ 4 * (4 * (a.natAbs : ℝ)) := by
  have ha0 : a ≠ 0 := ne_zero_of_not_isSquare ha
  have hD0 : (4 * a : ℤ) ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hD4 : (4 * a : ℤ) ≡ 0 [ZMOD 4] ∨ (4 * a : ℤ) ≡ 1 [ZMOD 4] := Or.inl (kronecker_four_mod4 a)
  have hq_pos : 0 < (4 * a : ℤ).natAbs := Int.natAbs_pos.mpr hD0
  have : NeZero (4 * a : ℤ).natAbs := ⟨hq_pos.ne'⟩
  set χ := TauCeti.kroneckerChar ℂ (4 * a) hD4 hD0
  have hχ_ne1 : χ ≠ 1 := fun h1 ↦
    not_isSquare_four_mul ha ((TauCeti.kroneckerChar_eq_one_iff_isSquare hD4 hD0).mp h1)
  set f : ℕ → ℝ := fun n ↦ (TauCeti.kroneckerSym (4 * a) (n : ℤ) : ℝ)
  set S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, f k
  set g : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / (n : ℝ)
  set q : ℝ := 4 * (a.natAbs : ℝ)
  have hq_nn : 0 ≤ q := by positivity
  have hS_le : ∀ n : ℕ, |S n| ≤ q := by
    intro n
    have hnorm := DirichletCharacter.norm_sum_Icc_le_level χ hχ_ne1 n
    have hcast : ∑ k ∈ Finset.Icc 1 n, χ k = ((S n : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [TauCeti.kroneckerChar_natCast]; simp [f]
    rw [hcast, Complex.norm_real] at hnorm
    have hq_eq : ((4 * a : ℤ).natAbs : ℝ) = q := by rw [Int.natAbs_mul]; norm_num [q]
    rwa [hq_eq] at hnorm
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, f n * g n =
        S M * g M + ∑ n ∈ Finset.Ico 1 M, S n * (g n - g (n + 1)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [S]
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih hm1, Finset.sum_Ico_succ_top hm1]
        have hS_succ : S (m + 1) = S m + f (m + 1) := by
          simp only [S, Finset.sum_Icc_succ_top (Nat.succ_pos m)]
        rw [hS_succ]; ring
  have hrew : ∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, f n * g n :=
    Finset.sum_congr rfl fun n _ ↦ by simp [g]; ring
  rw [hrew, habel X hX]
  have hg_bounds : ∀ n : ℕ, 1 ≤ n → 0 ≤ g n ∧ g n ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hn_pos.le, ?_⟩
    rw [div_le_one hn_pos]; linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hvar : ∑ n ∈ Finset.Ico 1 X, |g n - g (n + 1)| ≤ 3 := by
    by_cases hX3 : X ≤ 3
    · have hle : ∑ n ∈ Finset.Ico 1 X, |g n - g (n + 1)| ≤ ∑ _n ∈ Finset.Ico 1 X, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hb1 := hg_bounds n (Finset.mem_Ico.mp hn).1
        have hb2 := hg_bounds (n + 1) (by omega)
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ ((X - 1 : ℕ) : ℝ) := by simpa [Finset.sum_const] using hle
        _ ≤ 3 := by exact_mod_cast (by omega : X - 1 ≤ 3)
    · push Not at hX3
      have hsplit : Finset.Ico 1 X = Finset.Ico 1 3 ∪ Finset.Ico 3 X := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico 1 3) (Finset.Ico 3 X) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        have := (Finset.mem_Ico.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhead : ∑ n ∈ Finset.Ico 1 3, |g n - g (n + 1)| ≤ 2 := by
        have hle : ∑ n ∈ Finset.Ico 1 3, |g n - g (n + 1)| ≤ ∑ _n ∈ Finset.Ico 1 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hb1 := hg_bounds n (Finset.mem_Ico.mp hn).1
          have hb2 := hg_bounds (n + 1) (by omega)
          rw [abs_le]; constructor <;> linarith
        simpa [Finset.sum_const] using hle
      have htail : ∑ n ∈ Finset.Ico 3 X, |g n - g (n + 1)| = g 3 - g X := by
        have hnonneg : ∀ n ∈ Finset.Ico 3 X, |g n - g (n + 1)| = g n - g (n + 1) := by
          intro n hn
          have hn3 : 3 ≤ n := (Finset.mem_Ico.mp hn).1
          have hanti : g (n + 1) ≤ g n := by
            have h1 := log_div_antitone_Ici_three_mertens (x := (n : ℝ))
              (y := ((n + 1 : ℕ) : ℝ)) (by exact_mod_cast hn3) (by exact_mod_cast Nat.le_succ n)
            simpa [g] using h1
          exact abs_of_nonneg (sub_nonneg.mpr hanti)
        rw [Finset.sum_congr rfl hnonneg]
        have htele_g : ∀ K : ℕ, 3 < K → ∑ n ∈ Finset.Ico 3 K, (g n - g (n + 1)) = g 3 - g K := by
          intro K hK
          induction K with
          | zero => omega
          | succ m ih =>
            by_cases hm3 : m = 3
            · subst hm3; simp
            · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]; ring
        exact htele_g X hX3
      linarith [hg_bounds 3 (by omega), hg_bounds X hX]
  have hterm1 : |S X * g X| ≤ q := by
    rw [abs_mul, abs_of_nonneg (hg_bounds X hX).1]
    calc |S X| * g X ≤ q * 1 := mul_le_mul (hS_le X) (hg_bounds X hX).2 (hg_bounds X hX).1 hq_nn
      _ = q := mul_one q
  have hterm2 : |∑ n ∈ Finset.Ico 1 X, S n * (g n - g (n + 1))| ≤ 3 * q := by
    calc |∑ n ∈ Finset.Ico 1 X, S n * (g n - g (n + 1))|
        ≤ ∑ n ∈ Finset.Ico 1 X, |S n * (g n - g (n + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ Finset.Ico 1 X, |S n| * |g n - g (n + 1)| :=
          Finset.sum_congr rfl fun n _ ↦ abs_mul _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 X, q * |g n - g (n + 1)| :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hS_le n) (abs_nonneg _)
      _ = q * ∑ n ∈ Finset.Ico 1 X, |g n - g (n + 1)| := (Finset.mul_sum _ _ _).symm
      _ ≤ q * 3 := mul_le_mul_of_nonneg_left hvar hq_nn
      _ = 3 * q := mul_comm q 3
  calc |S X * g X + ∑ n ∈ Finset.Ico 1 X, S n * (g n - g (n + 1))|
      ≤ |S X * g X| + |∑ n ∈ Finset.Ico 1 X, S n * (g n - g (n + 1))| := abs_add_le _ _
    _ ≤ q + 3 * q := add_le_add hterm1 hterm2
    _ = 4 * q := by ring

private lemma sum_kronecker_log_div_eq_double (a : ℤ) (X : ℕ) :
    ∑ n ∈ Finset.Icc 1 X,
        (TauCeti.kroneckerSym (4 * a) (n : ℤ) : ℝ) * Real.log (n : ℝ) / (n : ℝ) =
      ∑ d ∈ Finset.Icc 1 X,
        ((TauCeti.kroneckerSym (4 * a) (d : ℤ) : ℝ) * Λ d / (d : ℝ)) *
          ∑ m ∈ Finset.Icc 1 (X / d), (TauCeti.kroneckerSym (4 * a) (m : ℤ) : ℝ) / (m : ℝ) := by
  set f : ℕ → ℝ := fun n ↦ (TauCeti.kroneckerSym (4 * a) (n : ℤ) : ℝ)
  have h1 : ∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f n * Λ d / (n : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, f n * Λ d / (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, if d ∣ n then f n * Λ d / (n : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnX : n ≤ X := (Finset.mem_Icc.mp hn).2
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨hdvd, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn1,
      le_trans (Nat.le_of_dvd hn1 hdvd) hnX⟩, hdvd⟩, fun ⟨_, hdvd⟩ ↦ ⟨hdvd, by omega⟩⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ ↦ n / d) ?_ ?_ ?_ ?_
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hn'.1).1 hn'.2) hd1,
      Nat.div_le_div_right (Finset.mem_Icc.mp hn'.1).2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2,
      ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2, heq]
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hle : d * m ≤ X := by
      have := (Nat.le_div_iff_mul_le hd1).mp (Finset.mem_Icc.mp hm).2; linarith
    exact ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩,
      dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd1⟩
  · intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn'.1).1
    have hm1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hn1 hn'.2) hd1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hn'.2
    have hfmul : f n = f d * f (n / d) := by
      simp only [f]
      conv_lhs => rw [← hmul]
      rw [Nat.cast_mul,
        TauCeti.kroneckerSym_mul_right (4 * a) (by exact_mod_cast (by omega : d ≠ 0))
          (by exact_mod_cast (by omega : n / d ≠ 0)),
        Int.cast_mul]
    rw [hfmul]
    have hcast_n : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    rw [hcast_n]
    simp only [f]; ring

/-- **Effective quadratic-residue Mertens bound**: if `a ∈ ℤ` is not a perfect square and
`kroneckerL1Cert a N = true`, then for every real `x ≥ 1`,
`|quadResPrimeSum a x - (1 / 2) * log x| ≤ 7 * N + |a| + 10`. -/
theorem quadResMertens_effective {a : ℤ} (ha : ¬ IsSquare a) {N : ℕ}
    (hcert : kroneckerL1Cert a N = true) {x : ℝ} (hx : 1 ≤ x) :
    |quadResPrimeSum a x - (1 / 2 : ℝ) * Real.log x| ≤ 7 * (N : ℝ) + (a.natAbs : ℝ) + 10 := by
  obtain ⟨L1, hL1_pos, happrox⟩ := kronecker_L1_re_approx ha
  rcases (kroneckerL1Cert_iff a N).mp hcert with ⟨ha0, hN1, hcert_ge⟩
  set q : ℝ := 4 * (a.natAbs : ℝ)
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha0)
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hL1_ge : 2 * q / (N : ℝ) ≤ L1 := by
    have hab := (abs_sub_le_iff.mp (happrox N hN1)).2
    have h1 : 4 * q / (N : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N,
        (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ) := hcert_ge
    have h2 : ∑ k ∈ Finset.Icc 1 N,
        (TauCeti.kroneckerSym (4 * a) (k : ℤ) : ℝ) / (k : ℝ) - L1 ≤ 2 * q / (N : ℝ) := hab
    have hsub : 4 * q / (N : ℝ) - 2 * q / (N : ℝ) = 2 * q / (N : ℝ) := by ring
    linarith
  set X : ℕ := ⌊x⌋₊
  have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set f : ℕ → ℝ := fun n ↦ (TauCeti.kroneckerSym (4 * a) (n : ℤ) : ℝ)
  have hf_abs : ∀ n : ℕ, |f n| ≤ 1 := by
    intro n
    rcases TauCeti.kroneckerSym_trichotomy (4 * a) (n : ℤ) with h0 | h1 | hm1
    · simp [f, h0]
    · simp [f, h1]
    · simp [f, hm1]
  have hT_le : |∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ)| ≤ 4 * q :=
    abs_sum_kronecker_log_div_le ha X hX1
  set E : ℝ := ∑ d ∈ Finset.Icc 1 X, (f d * Λ d / (d : ℝ)) *
      ((∑ m ∈ Finset.Icc 1 (X / d), f m / (m : ℝ)) - L1)
  have hdecomp :
      ∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ) =
        L1 * (∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ)) + E := by
    rw [sum_kronecker_log_div_eq_double a X, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have hE_le : |E| ≤ 24 * q := by
    have hpsi_le : Chebyshev.psi (X : ℝ) ≤ 6 * (X : ℝ) := by
      have h1 := Chebyshev.psi_le_const_mul_self hXpos.le
      have hlog4 : Real.log 4 < 2 := by
        have h4 : (4 : ℝ) < Real.exp 2 := by
          have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have h2 := Real.log_lt_log (by norm_num) h4; rwa [Real.log_exp] at h2
      nlinarith
    have hpsi_eq : ∑ d ∈ Finset.Icc 1 X, Λ d = Chebyshev.psi (X : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      have h0 : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    calc |E| ≤ ∑ d ∈ Finset.Icc 1 X, |(f d * Λ d / (d : ℝ)) *
            ((∑ m ∈ Finset.Icc 1 (X / d), f m / (m : ℝ)) - L1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 X, (4 * q / (X : ℝ)) * Λ d := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hdX : d ≤ X := (Finset.mem_Icc.mp hd).2
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hXd1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hXd_pos : (0 : ℝ) < ((X / d : ℕ) : ℝ) := Nat.cast_pos.mpr hXd1
          have hXd_lb : (X : ℝ) / (2 * (d : ℝ)) ≤ ((X / d : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hlt : X ≤ (X / d) * (2 * d) := by
              have h1 := Nat.div_add_mod X d; have h2 := Nat.mod_lt X hd1; nlinarith
            exact_mod_cast hlt
          have herr : |(∑ m ∈ Finset.Icc 1 (X / d), f m / (m : ℝ)) - L1| ≤
              4 * q * (d : ℝ) / (X : ℝ) := by
            have h1 := happrox (X / d) hXd1
            rw [abs_sub_comm] at h1
            have h2 : 2 * q / ((X / d : ℕ) : ℝ) ≤ 4 * q * (d : ℝ) / (X : ℝ) := by
              rw [div_le_div_iff₀ hXd_pos hXpos]
              have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hXd_lb
              nlinarith
            exact le_trans h1 h2
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_pos hd_pos]
          have hfd_num : |f d| * Λ d ≤ Λ d := by
            have := mul_le_mul_of_nonneg_right (hf_abs d)
              (ArithmeticFunction.vonMangoldt_nonneg (n := d))
            linarith
          have hfd : |f d| * Λ d / (d : ℝ) ≤ Λ d / (d : ℝ) :=
            div_le_div_of_nonneg_right hfd_num hd_pos.le
          calc |f d| * Λ d / (d : ℝ) * |(∑ m ∈ Finset.Icc 1 (X / d), f m / (m : ℝ)) - L1|
              ≤ (Λ d / (d : ℝ)) * (4 * q * (d : ℝ) / (X : ℝ)) :=
                mul_le_mul hfd herr (abs_nonneg _)
                  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hd_pos.le)
            _ = (4 * q / (X : ℝ)) * Λ d := by field_simp [hd_pos.ne', hXpos.ne']
      _ = (4 * q / (X : ℝ)) * ∑ d ∈ Finset.Icc 1 X, Λ d := (Finset.mul_sum _ _ _).symm
      _ = (4 * q / (X : ℝ)) * Chebyshev.psi (X : ℝ) := by rw [hpsi_eq]
      _ ≤ (4 * q / (X : ℝ)) * (6 * (X : ℝ)) := mul_le_mul_of_nonneg_left hpsi_le (by positivity)
      _ = 24 * q := by field_simp [hXpos.ne']; ring
  have hLambda_chi : |∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ)| ≤ 14 * (N : ℝ) := by
    have hmul : L1 * |∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ)| ≤ 28 * q := by
      rw [← abs_of_pos hL1_pos, ← abs_mul]
      have heq : L1 * ∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ) =
          (∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ)) - E := by linarith
      rw [heq]
      calc |(∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ)) - E|
          ≤ |∑ n ∈ Finset.Icc 1 X, f n * Real.log (n : ℝ) / (n : ℝ)| + |E| := abs_sub _ _
        _ ≤ 4 * q + 24 * q := add_le_add hT_le hE_le
        _ = 28 * q := by ring
    have h2q : (2 * q / (N : ℝ)) * |∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ)| ≤ 28 * q :=
      le_trans (mul_le_mul_of_nonneg_right hL1_ge (abs_nonneg _)) hmul
    rw [show 28 * q = (2 * q / (N : ℝ)) * (14 * (N : ℝ)) by field_simp [hN_pos.ne']; ring] at h2q
    exact le_of_mul_le_mul_left h2q (by positivity)
  have hprime_chi : |∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ)| ≤
      14 * (N : ℝ) + 8 := by
    have hsplit : ∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ) =
        (∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ)) +
          ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), f d * Λ d / (d : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime]
      congr 1
      have hfilt : (Finset.Icc 1 X).filter Nat.Prime = Nat.primesLE X := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
        exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨hle, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨⟨hp.one_le, hle⟩, hp⟩⟩
      rw [hfilt]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE hp)]
    have hhigher :
        |∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), f d * Λ d / (d : ℝ)| ≤ 8 := by
      calc |∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), f d * Λ d / (d : ℝ)|
          ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), |f d * Λ d / (d : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), Λ d / (d : ℝ) := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              abs_of_nonneg (a := (d : ℝ)) (Nat.cast_nonneg d)]
            have hnum : |f d| * Λ d ≤ Λ d := by
              have := mul_le_mul_of_nonneg_right (hf_abs d)
                (ArithmeticFunction.vonMangoldt_nonneg (n := d))
              linarith
            exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg d)
        _ ≤ 8 := sum_higher_primePow_vonMangoldt_div_le X
    have heq : ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ) =
        (∑ d ∈ Finset.Icc 1 X, f d * Λ d / (d : ℝ)) -
          ∑ d ∈ (Finset.Icc 1 X).filter (fun d ↦ ¬ d.Prime), f d * Λ d / (d : ℝ) := by linarith
    rw [heq]
    exact le_trans (abs_sub _ _) (add_le_add hLambda_chi hhigher)
  have hbad_diff :
      |2 * quadResPrimeSum a x -
        ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) +
          ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ))| ≤
        2 * (a.natAbs : ℝ) + 2 := by
    classical
    rw [quadResPrimeSum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    set B : Finset ℕ := (Nat.primesLE X).filter (fun p ↦ p = 2 ∨ (p : ℤ) ∣ a)
    have hvanish : ∀ p ∈ Nat.primesLE X, p ∉ B →
        2 * ({p : ℕ | IsQuadraticResidueMod a p}).indicator
          (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p -
        (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ)) = 0 := by
      intro p hp hp_not
      have hprime : p.Prime := Nat.prime_of_mem_primesLE hp
      have : Fact p.Prime := ⟨hprime⟩
      have hne2 : p ≠ 2 := fun h2 ↦ hp_not (Finset.mem_filter.mpr ⟨hp, Or.inl h2⟩)
      have hndvd : ¬ (p : ℤ) ∣ a := fun hd ↦ hp_not (Finset.mem_filter.mpr ⟨hp, Or.inr hd⟩)
      have hfp : f p = (legendreSym p a : ℝ) := by
        simp only [f]
        rw [TauCeti.kroneckerSym_eq_legendreSym (4 * a) p hne2, legendreSym.mul]
        have h4 : legendreSym p 4 = 1 := by
          have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
            rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
            intro hd
            have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.natCast_dvd.mp hd)
            have := hprime.two_le; omega
          simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using legendreSym.sq_one' p h2ne
        rw [h4, one_mul]
      have ha_ne_p : (a : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
      by_cases hqr : IsQuadraticResidueMod a p
      · have hleg : legendreSym p a = 1 := (isQuadraticResidueMod_iff_legendreSym_eq_one).mp hqr
        have hmem : p ∈ {q : ℕ | IsQuadraticResidueMod a q} := hqr
        simp only [Set.indicator_of_mem hmem, hfp, hleg, Int.cast_one]; ring
      · have hleg : legendreSym p a = -1 := by
          rcases legendreSym.eq_one_or_neg_one p ha_ne_p with h1 | hm1
          · exact absurd ((isQuadraticResidueMod_iff_legendreSym_eq_one).mpr h1) hqr
          · exact hm1
        have hnotmem : p ∉ {q : ℕ | IsQuadraticResidueMod a q} := hqr
        simp only [Set.indicator_of_notMem hnotmem, hfp, hleg, Int.cast_neg, Int.cast_one]; ring
    have hsum_eq : ∑ p ∈ Nat.primesLE X,
        (2 * ({p : ℕ | IsQuadraticResidueMod a p}).indicator
          (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p -
        (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ))) =
        ∑ p ∈ B,
          (2 * ({p : ℕ | IsQuadraticResidueMod a p}).indicator
            (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p -
          (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ))) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ hvanish p hp hnot).symm
    rw [hsum_eq]
    have hB_card : B.card ≤ a.natAbs + 1 := by
      have hsub : B ⊆ insert 2 (Finset.Icc 1 a.natAbs) := by
        intro p hp
        rcases (Finset.mem_filter.mp hp) with ⟨hpX, h2 | hd⟩
        · subst h2; exact Finset.mem_insert_self 2 _
        · exact Finset.mem_insert_of_mem (Finset.mem_Icc.mpr
            ⟨(Nat.prime_of_mem_primesLE hpX).one_le,
              Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) (Int.natCast_dvd.mp hd)⟩)
      calc B.card ≤ (insert 2 (Finset.Icc 1 a.natAbs)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 a.natAbs).card + 1 := Finset.card_insert_le _ _
        _ = a.natAbs + 1 := by simp [Nat.card_Icc]
    have hterm_le : ∀ p ∈ B,
        |2 * ({p : ℕ | IsQuadraticResidueMod a p}).indicator
          (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p -
        (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ))| ≤ 2 := by
      intro p hp
      have hprime : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      have hlp_nn : 0 ≤ Real.log (p : ℝ) / (p : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_le)) hp_pos.le
      have hlp_le1 : Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
        rw [div_le_one hp_pos]; linarith [Real.log_le_sub_one_of_pos hp_pos]
      have hfp_bounds : -1 ≤ f p ∧ f p ≤ 1 := abs_le.mp (hf_abs p)
      by_cases hqr : IsQuadraticResidueMod a p
      · have hmem : p ∈ {q : ℕ | IsQuadraticResidueMod a q} := hqr
        simp only [Set.indicator_of_mem hmem]
        have heq : 2 * (Real.log (p : ℝ) / (p : ℝ)) -
            (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ)) =
            (1 - f p) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        rw [heq, abs_mul, abs_of_nonneg hlp_nn, abs_of_nonneg (by linarith)]; nlinarith
      · have hnotmem : p ∉ {q : ℕ | IsQuadraticResidueMod a q} := hqr
        simp only [Set.indicator_of_notMem hnotmem]
        have heq : 2 * 0 - (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ)) =
            -((1 + f p) * (Real.log (p : ℝ) / (p : ℝ))) := by ring
        rw [heq, abs_neg, abs_mul, abs_of_nonneg hlp_nn, abs_of_nonneg (by linarith)]; nlinarith
    calc _ ≤ ∑ p ∈ B, |2 * ({p : ℕ | IsQuadraticResidueMod a p}).indicator
            (fun p ↦ Real.log (p : ℝ) / (p : ℝ)) p -
          (Real.log (p : ℝ) / (p : ℝ) + f p * Real.log (p : ℝ) / (p : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ B, (2 : ℝ) := Finset.sum_le_sum hterm_le
      _ = (B.card : ℝ) * 2 := by simp [Finset.sum_const]
      _ ≤ ((a.natAbs + 1 : ℕ) : ℝ) * 2 := by
          have : (B.card : ℝ) ≤ ((a.natAbs + 1 : ℕ) : ℝ) := by exact_mod_cast hB_card
          linarith
      _ = 2 * (a.natAbs : ℝ) + 2 := by push_cast; ring
  have hmertens := mertens_first_effective hx
  have h2x : |2 * (quadResPrimeSum a x - (1 / 2 : ℝ) * Real.log x)| ≤
      14 * (N : ℝ) + 2 * (a.natAbs : ℝ) + 20 := by
    have hid : 2 * (quadResPrimeSum a x - (1 / 2 : ℝ) * Real.log x) =
        (2 * quadResPrimeSum a x -
          ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ))) +
        ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) - Real.log x) +
        ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ) := by ring
    rw [hid]
    have htri1 := abs_add_le
      ((2 * quadResPrimeSum a x -
          ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ))) +
        ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) - Real.log x))
      (∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ))
    have htri2 := abs_add_le
      (2 * quadResPrimeSum a x -
          ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ Nat.primesLE X, f p * Real.log (p : ℝ) / (p : ℝ)))
      ((∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) / (p : ℝ)) - Real.log x)
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2x
  linarith

/-- **Proposition 2 (`prop:apostol_primes_beta`, `main.tex:280-286`)**: if `a ∈ ℤ` is not a
perfect square, then
`∑_{p ≤ x, a ∈ L_p} log p / p = (1 / 2) log x + O(1)`. -/
theorem prop_apostol_primes_beta {a : ℤ} (ha : ¬ IsSquare a) :
    (fun x : ℝ ↦ quadResPrimeSum a x - (1 / 2 : ℝ) * Real.log x) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨N, hcert⟩ := exists_kroneckerL1Cert ha
  rw [Asymptotics.isBigO_iff]
  refine ⟨7 * (N : ℝ) + (a.natAbs : ℝ) + 10, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  simpa [Real.norm_eq_abs] using quadResMertens_effective ha hcert hx

end

end Papers.arxiv_2303_09204
