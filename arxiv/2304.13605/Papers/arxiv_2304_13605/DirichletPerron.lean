module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Gaillard, Gorav Jindal, "On the Order
   of Power Series and the Sum of Square Roots Problem", arXiv:2304.13605,
   https://arxiv.org/abs/2304.13605. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Character-Twisted Chebyshev Functions and Truncated Perron Formula

Internal analytic helper module for Section 4.2 (`QuadraticDensity.lean`) defining the
character-twisted Chebyshev functions `psiTwist` and `psiZero` and proving the quantitative
truncated Perron formula for `n ↦ χ n * Λ n`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2304_13605

open DirichletCharacter

/-! ### Distance to the nearest prime power other than `x` -/

/-- Distance $\langle x \rangle = \inf \{ |x - n| : n \in \mathbb{N},\ \mathrm{IsPrimePow}\,n,\
(n : \mathbb{R}) \ne x \}$ from $x \in \mathbb{R}$ to the nearest prime power other than $x$
itself. -/
@[expose] noncomputable def distOtherPrimePow (x : ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ |x - (n : ℝ)|) '' {n : ℕ | IsPrimePow n ∧ (n : ℝ) ≠ x})

/-- `distOtherPrimePow x` is bounded above by `|x - n|` for every prime power `n ≠ x`. -/
theorem distOtherPrimePow_le_abs_sub {x : ℝ} {n : ℕ}
    (hpp : IsPrimePow n) (hne : (n : ℝ) ≠ x) :
    distOtherPrimePow x ≤ |x - (n : ℝ)| :=
  csInf_le ⟨0, by rintro _ ⟨k, _, rfl⟩; exact abs_nonneg _⟩ ⟨n, ⟨hpp, hne⟩, rfl⟩

/-- The infimum `distOtherPrimePow x` is attained at some prime power `n ≠ x`. -/
theorem exists_isPrimePow_abs_sub_eq_distOtherPrimePow (x : ℝ) :
    ∃ n : ℕ, IsPrimePow n ∧ (n : ℝ) ≠ x ∧
      |x - (n : ℝ)| = distOtherPrimePow x := by
  classical
  have hex0 : ∃ n₀ : ℕ, IsPrimePow n₀ ∧ (n₀ : ℝ) ≠ x := by
    by_cases h2 : (2 : ℝ) = x
    · exact ⟨3, Nat.prime_three.isPrimePow, by norm_num; linarith⟩
    · exact ⟨2, Nat.prime_two.isPrimePow, by norm_num; exact h2⟩
  obtain ⟨n₀, hpp₀, hne₀⟩ := hex0
  set N : ℕ := ⌊|x|⌋₊ + ⌈|x - (n₀ : ℝ)|⌉₊ + 4
  set F : Finset ℕ := (Finset.Icc 1 N).filter fun n ↦ IsPrimePow n ∧ (n : ℝ) ≠ x
  have hn₀_mem : n₀ ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp₀.pos, ?_⟩, hpp₀, hne₀⟩
    have hn₀_le : (n₀ : ℝ) ≤ |x| + |x - (n₀ : ℝ)| := by
      have htri := abs_sub_le (n₀ : ℝ) x 0
      rw [sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg n₀), abs_sub_comm] at htri
      linarith
    have hfl : |x| < (⌊|x|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have hcl : |x - (n₀ : ℝ)| ≤ (⌈|x - (n₀ : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (n₀ : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    exact_mod_cast hlt.le
  obtain ⟨n, hnF, hn_min⟩ :=
    F.exists_min_image (fun k : ℕ ↦ |x - (k : ℝ)|) ⟨n₀, hn₀_mem⟩
  obtain ⟨_, hpp, hne⟩ := Finset.mem_filter.mp hnF
  refine ⟨n, hpp, hne, le_antisymm ?_ (distOtherPrimePow_le_abs_sub hpp hne)⟩
  refine le_csInf ⟨|x - (n₀ : ℝ)|, ⟨n₀, ⟨hpp₀, hne₀⟩, rfl⟩⟩ ?_
  rintro _ ⟨k, ⟨hkpp, hkne⟩, rfl⟩
  by_cases hkF : k ∈ F
  · exact hn_min k hkF
  · have hk_gt : N < k := by
      by_contra hle
      exact hkF (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hkpp.pos, Nat.le_of_not_lt hle⟩, hkpp, hkne⟩)
    have hfl : |x| < (⌊|x|⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one |x|
    have hcl : |x - (n₀ : ℝ)| ≤ (⌈|x - (n₀ : ℝ)|⌉₊ : ℝ) := Nat.le_ceil _
    have hk_cast : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
    have hk_ge : |x - (n₀ : ℝ)| ≤ |x - (k : ℝ)| := by
      have hx_le : x ≤ |x| := le_abs_self x
      have hk_gt_x : x < (k : ℝ) := by dsimp only [N] at hk_cast; push_cast at hk_cast; linarith
      rw [abs_of_neg (sub_neg.mpr hk_gt_x)]
      dsimp only [N] at hk_cast; push_cast at hk_cast; linarith
    exact (hn_min n₀ hn₀_mem).trans hk_ge

/-- The distance from any real number to the nearest other prime power is strictly positive. -/
theorem distOtherPrimePow_pos (x : ℝ) : 0 < distOtherPrimePow x := by
  obtain ⟨n, _, hne, heq⟩ := exists_isPrimePow_abs_sub_eq_distOtherPrimePow x
  rw [← heq]
  exact abs_pos.mpr (sub_ne_zero.mpr hne.symm)

/-- The nearest prime power other than `2` is `3`, at distance `1`. -/
theorem distOtherPrimePow_two : distOtherPrimePow 2 = 1 := by
  apply le_antisymm
  · calc distOtherPrimePow 2 ≤ |(2 : ℝ) - (3 : ℕ)| :=
          distOtherPrimePow_le_abs_sub Nat.prime_three.isPrimePow (by norm_num)
      _ = 1 := by norm_num
  · obtain ⟨n, hpp, hne, heq⟩ := exists_isPrimePow_abs_sub_eq_distOtherPrimePow 2
    rw [← heq]
    have hn2 : 2 ≤ n := hpp.two_le
    have hn_ne : n ≠ 2 := fun h ↦ hne (by exact_mod_cast h)
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
    rw [abs_of_neg (by linarith)]; linarith

/-- The nearest prime powers to `5 / 2` are `2` and `3`, at distance `1 / 2`. -/
theorem distOtherPrimePow_five_halves : distOtherPrimePow (5 / 2) = 1 / 2 := by
  apply le_antisymm
  · calc distOtherPrimePow (5 / 2) ≤ |(5 / 2 : ℝ) - (2 : ℕ)| :=
          distOtherPrimePow_le_abs_sub Nat.prime_two.isPrimePow (by norm_num)
      _ = 1 / 2 := by norm_num
  · obtain ⟨n, _, _, heq⟩ := exists_isPrimePow_abs_sub_eq_distOtherPrimePow (5 / 2)
    rw [← heq]
    rcases le_or_gt n 2 with hle | hgt
    · have hn : (n : ℝ) ≤ 2 := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hn : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 3 ≤ n)
      rw [abs_of_neg (by linarith)]; linarith



/-! ### Section 1: Half-jump normalized twisted Chebyshev function `psiZero` -/

/-- Character-twisted Chebyshev function `ψ(x, χ) = ∑_{1 ≤ n ≤ x} Λ(n) χ(n)`. -/
@[expose] noncomputable def psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (Λ n : ℂ) * χ n

/-- The real part of `psiTwist χ x` equals `∑_{1 ≤ n ≤ x} Λ(n) * (χ n).re`. -/
theorem re_psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    (psiTwist χ x).re = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (χ n).re := by
  rw [psiTwist, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ by simp

/-- The half-jump normalized twisted Chebyshev function `ψ₀(x, χ)`, equal to
`psiTwist χ x - (1 / 2) * Λ(x) * χ(x)` when `x` is a positive integer and
`psiTwist χ x` otherwise. -/
@[expose] noncomputable def psiZero {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if (⌊x⌋₊ : ℝ) = x ∧ 1 ≤ ⌊x⌋₊ then
    psiTwist χ x - (1 / 2 : ℂ) * (Λ ⌊x⌋₊ : ℂ) * χ ⌊x⌋₊
  else psiTwist χ x

/-- `psiTwist χ x` and `psiZero x χ` differ by at most `(Real.log x) / 2` for `1 ≤ x`.
-/
theorem norm_psiTwist_sub_psiZero_le {q : ℕ} {x : ℝ} (hx : 1 ≤ x) (χ : DirichletCharacter ℂ q) :
    ‖psiTwist χ x - psiZero x χ‖ ≤ Real.log x / 2 := by
  rw [psiZero]; split_ifs with h
  · rw [sub_sub_cancel, norm_mul, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hΛ : Λ ⌊x⌋₊ ≤ Real.log x := ArithmeticFunction.vonMangoldt_le_log.trans_eq (by rw [h.1])
    nlinarith [χ.norm_le_one ⌊x⌋₊, ArithmeticFunction.vonMangoldt_nonneg (n := ⌊x⌋₊)]
  · rw [sub_self, norm_zero]; exact div_nonneg (Real.log_nonneg hx) zero_le_two

/-- The Perron step series for `↗χ * ↗Λ` at any `x ≥ 1` evaluates to `psiZero x χ`. -/
private lemma tsum_twist_vonMangoldt_mul_perronStep {q : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (χ : DirichletCharacter ℂ q) :
    ∑' n : ℕ, (↗χ * ↗Λ) n * TauCeti.perronStep (x / (n : ℝ)) = psiZero x χ := by
  have hterm : ∀ n : ℕ, (↗χ * ↗Λ) n = (Λ n : ℂ) * χ n := fun n ↦ by simp [Pi.mul_apply, mul_comm]
  rw [psiZero]; split_ifs with h
  · set N : ℕ := ⌊x⌋₊
    rw [← h.1, TauCeti.tsum_mul_perronStep_natCast h.2 (↗χ * ↗Λ), psiTwist,
      Nat.floor_natCast]
    have hIoc : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIoc, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    simp only [hterm]; ring
  · have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hne_fl : (⌊x⌋₊ : ℝ) ≠ x := fun heq ↦ h ⟨heq, hfl1⟩
    have hoff : ∀ n : ℕ, (↗χ * ↗Λ) n ≠ 0 → x ≠ (n : ℝ) := fun n _ hxn ↦
      hne_fl (by rw [hxn, Nat.floor_natCast])
    rw [TauCeti.tsum_mul_perronStep_div (↗χ * ↗Λ) hoff, psiTwist]
    have hceil : ⌈x⌉₊ = ⌊x⌋₊ + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
      ⟨lt_of_le_of_ne (Nat.floor_le (by linarith)) hne_fl,
        by push_cast; exact (Nat.lt_floor_add_one x).le⟩
    have hIoc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Ico 1 (⌊x⌋₊ + 1) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hceil, hIoc]
    exact Finset.sum_congr rfl fun n _ ↦ hterm n

/-! ### Section 2: Universal Perron kernel bound and arbitrary-`x` truncated Perron error -/

/-- Elementary Lipschitz bound `‖exp (θ * I) - 1‖ ≤ |θ|` for real `θ`. -/
private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hftc : Complex.exp ((θ : ℂ) * I) - 1 =
      ∫ u in (0 : ℝ)..θ, I * Complex.exp ((u : ℂ) * I) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
      (f := fun u : ℝ ↦ Complex.exp ((u : ℂ) * I))
      (f' := fun u : ℝ ↦ I * Complex.exp ((u : ℂ) * I))
      (fun u _ ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const I
        simpa [mul_comm] using hd.cexp)
      (Continuous.intervalIntegrable (by fun_prop) 0 θ)
    simpa using h.symm
  rw [hftc]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := 1)
    (f := fun u : ℝ ↦ I * Complex.exp ((u : ℂ) * I))
    (fun u _ ↦ by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])

/-- Endpoint bound at `y = 1`: `‖truncatedPerronKernel 1 c T - perronStep 1‖ ≤ c / (π * T)`
for `c > 0` and `T > 0`. -/
private lemma norm_truncatedPerronKernel_one_sub_step_le {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖TauCeti.truncatedPerronKernel 1 c T - TauCeti.perronStep 1‖ ≤ c / (π * T) := by
  rw [TauCeti.truncatedPerronKernel_one hc.ne', TauCeti.perronStep_one,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have hcompl : Real.arctan (c / T) = π / 2 - Real.arctan (T / c) := by
    rw [← inv_div T c]; exact Real.arctan_inv_of_pos (div_pos hT hc)
  have hdiff : π⁻¹ * Real.arctan (T / c) - 1 / 2 = -(π⁻¹ * Real.arctan (c / T)) := by
    rw [hcompl]; field_simp [Real.pi_ne_zero]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (Real.arctan_nonneg.mpr (div_pos hc hT).le))]
  calc π⁻¹ * Real.arctan (c / T) ≤ π⁻¹ * (c / T) :=
        mul_le_mul_of_nonneg_left (Real.arctan_le_self (div_pos hc hT).le)
          (inv_nonneg.mpr Real.pi_pos.le)
    _ = c / (π * T) := by ring

/-- Universal bound on the truncated Perron kernel error valid at every `y > 0` (including
`y = 1` and `y` arbitrarily close to `1`):
`‖truncatedPerronKernel y c T - perronStep y‖ ≤ 2 * y ^ c + 1`. -/
private lemma norm_truncatedPerronKernel_sub_step_le_universal {y c T : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤ 2 * y ^ c + 1 := by
  by_cases hbig : 1 ≤ T * |Real.log y|
  · have hy1 : y ≠ 1 := fun h1 ↦ by rw [h1, Real.log_one, abs_zero, mul_zero] at hbig; linarith
    have hbd := TauCeti.norm_truncatedPerronKernel_sub_step_le hy hy1 hc hT
    have hden : (1 : ℝ) ≤ π * T * |Real.log y| := by
      have hpi : 1 ≤ π := by linarith [Real.two_le_pi]
      nlinarith
    linarith [div_le_self (Real.rpow_nonneg hy.le c) hden, Real.rpow_nonneg hy.le c]
  · push Not at hbig
    have hdiff : TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T =
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          ((y ^ c : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
            ((c : ℂ) + (t : ℂ) * I) := by
      rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def, mul_left_comm,
        ← mul_sub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
          (TauCeti.intervalIntegrable_perronIntegrand hy.ne' hc.ne' _ _)
          ((TauCeti.intervalIntegrable_perronIntegrand one_ne_zero hc.ne' _ _).const_mul _)]
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_one,
        Complex.cpow_add _ _ (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_cpow hy.le,
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le,
        show ((Real.log y : ℝ) : ℂ) * ((t : ℂ) * I) = ((t * Real.log y : ℝ) : ℂ) * I by
          push_cast; ring, inv_eq_one_div]
      ring
    have hpt : ∀ t ∈ Set.uIoc (-T) T,
        ‖((y ^ c : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
          ((c : ℂ) + (t : ℂ) * I)‖ ≤ y ^ c * |Real.log y| := fun t _ ↦ by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hy.le c)]
      rcases eq_or_ne t 0 with rfl | ht0
      · simp only [zero_mul, ofReal_zero, Complex.exp_zero, sub_self, norm_zero, mul_zero,
          add_zero, norm_real, norm_eq_abs, zero_div]
        positivity
      · have habs_t : 0 < |t| := abs_pos.mpr ht0
        have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
        have hexp := norm_exp_ofReal_mul_I_sub_one_le (t * Real.log y)
        rw [abs_mul] at hexp
        calc y ^ c * ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ /
              ‖(c : ℂ) + (t : ℂ) * I‖
            ≤ y ^ c * (|t| * |Real.log y|) / |t| :=
              div_le_div₀ (by positivity) (by gcongr) habs_t hden
          _ = y ^ c * |Real.log y| := by field_simp [habs_t.ne']
    have hint_bd : ‖TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ y ^ c := by
      rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 2 * π)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      rw [show |T - (-T)| = 2 * T by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring] at h1
      calc (2 * π)⁻¹ * ‖∫ t in (-T)..T,
              ((y ^ c : ℝ) : ℂ) * (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) /
                ((c : ℂ) + (t : ℂ) * I)‖
          ≤ (2 * π)⁻¹ * (y ^ c * |Real.log y| * (2 * T)) := by gcongr
        _ = y ^ c * (T * |Real.log y|) / π := by field_simp [Real.pi_ne_zero]
        _ ≤ y ^ c * 1 / 1 := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hbig.le (Real.rpow_nonneg hy.le c)) zero_lt_one
              (by linarith [Real.two_le_pi])
        _ = y ^ c := by ring
    have hK1 : ‖((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T‖ ≤ y ^ c := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.le c)]
      exact (mul_le_mul_of_nonneg_left (TauCeti.norm_truncatedPerronKernel_one_le hc.ne' T)
        (Real.rpow_nonneg hy.le c)).trans_eq (mul_one _)
    have htri1 := norm_add_le
      (TauCeti.truncatedPerronKernel y c T -
        ((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T)
      (((y ^ c : ℝ) : ℂ) * TauCeti.truncatedPerronKernel 1 c T)
    rw [sub_add_cancel] at htri1
    linarith [norm_sub_le (TauCeti.truncatedPerronKernel y c T) (TauCeti.perronStep y),
      TauCeti.norm_perronStep_le_one y]

/-- Elementary logarithm lower bound `|x - y| / (2 * x) ≤ |Real.log (x / y)|` for
`0 < y ≤ 2 * x` and `0 < x`. -/
private lemma abs_sub_div_le_abs_log_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hhi : y ≤ 2 * x) : |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  rcases le_or_gt y x with hle | hgt
  · have hlog : 1 - y / x ≤ Real.log (x / y) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hx hy); rwa [inv_div] at h
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hle))]
    have h2 : (x - y) / (2 * x) ≤ 1 - y / x := by
      rw [show 1 - y / x = (x - y) / x by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hx (by linarith)
    linarith
  · have hlog : 1 - x / y ≤ Real.log (y / x) := by
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx); rwa [inv_div] at h
    rw [abs_of_neg (by linarith), show Real.log (x / y) = -Real.log (y / x) by
        rw [← Real.log_inv, inv_div], abs_neg,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hgt.le))]
    have h2 : (y - x) / (2 * x) ≤ 1 - x / y := by
      rw [show 1 - x / y = (y - x) / y by field_simp]
      exact div_le_div_of_nonneg_left (by linarith) hy hhi
    linarith [show -(x - y) / (2 * x) = (y - x) / (2 * x) by ring]

/-- Elementary harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + Real.log N` for `1 ≤ N`. -/
private lemma sum_one_div_Icc_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
        rw [inv_div, show 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) by
          push_cast; field_simp; ring] at h1
        exact h1
      linarith [ih hk]

/-- Harmonic bound for `∑ n ∈ S, 1 / |x - n|` away from `{⌊x⌋₊, ⌊x⌋₊ + 1}`. -/
private lemma sum_inv_abs_sub_le {x : ℝ} (hx2 : 2 ≤ x) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 (⌊x⌋₊ - 1) ∪ Finset.Icc (⌊x⌋₊ + 2) (2 * ⌊x⌋₊ + 2)) :
    ∑ n ∈ S, (1 : ℝ) / |x - (n : ℝ)| ≤ 5 * (1 + 1 / Real.log 2) * Real.log x := by
  set m : ℕ := ⌊x⌋₊
  have hx_pos : 0 < x := by linarith
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx2)
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc (m + 2) (2 * m + 2)) :=
    Finset.disjoint_left.mpr fun n h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hle1 : ∑ n ∈ S, (1 : ℝ) / |x - (n : ℝ)| ≤
      (∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / |x - (n : ℝ)|) +
      (∑ n ∈ Finset.Icc (m + 2) (2 * m + 2), (1 : ℝ) / |x - (n : ℝ)|) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans_eq
      (Finset.sum_union hdisj)
  have hleft : ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / |x - (n : ℝ)| ≤
      1 + Real.log ((m - 1 : ℕ) : ℝ) := by
    have hbij : ∑ n ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / ((m - n : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (m - 1), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nbij (fun n ↦ m - n)
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp at h; omega)
        (fun k hk ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨m - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (hbij.le.trans (sum_one_div_Icc_le (by omega)))
    rw [Finset.mem_Icc] at hn
    have hcast : ((m - n : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
    have hnm : (n : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : n < m)
    exact div_le_div_of_nonneg_left zero_le_one (by rw [hcast]; linarith)
      (by rw [hcast, abs_of_pos (by linarith)]; linarith)
  have hright : ∑ n ∈ Finset.Icc (m + 2) (2 * m + 2), (1 : ℝ) / |x - (n : ℝ)| ≤
      1 + Real.log ((m + 1 : ℕ) : ℝ) := by
    have hbij : ∑ n ∈ Finset.Icc (m + 2) (2 * m + 2), (1 : ℝ) / ((n - (m + 1) : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_nbij (fun n ↦ n - (m + 1))
        (fun n hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp at h; omega)
        (fun k hk ↦ by
          rw [Finset.mem_coe, Finset.mem_Icc] at hk
          exact ⟨k + (m + 1), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), by dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans (hbij.le.trans (sum_one_div_Icc_le (by omega)))
    rw [Finset.mem_Icc] at hn
    have hcast : ((n - (m + 1) : ℕ) : ℝ) = (n : ℝ) - ((m : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hmn : (m : ℝ) + 1 < (n : ℝ) := by exact_mod_cast (by omega : m + 1 < n)
    exact div_le_div_of_nonneg_left zero_le_one (by rw [hcast]; linarith)
      (by rw [hcast, abs_of_neg (by linarith)]; linarith)
  have hlog_m1 : Real.log ((m - 1 : ℕ) : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < m - 1))
      (le_trans (by exact_mod_cast (by omega : m - 1 ≤ m)) hm_le_x)
  have hlog_p1 : Real.log ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.log x :=
    (Real.log_le_log (by positivity) (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) ≤ 2 * x)).trans
      (by rw [Real.log_mul (by norm_num) hx_pos.ne']; linarith)
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
  nlinarith

/-- Summability of `n ↦ Λ n / n ^ c` for real `c > 1`. -/
theorem summable_vonMangoldt_div_rpow {c : ℝ} (hc : 1 < c) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c := by
  refine (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm.congr
    fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]

/-- Uniform bound `∑' n, Λ n / n ^ (1 + 1 / log x) ≤ C * log x` for `2 ≤ x`. -/
private lemma exists_tsum_vonMangoldt_div_rpow_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (1 + 1 / Real.log x) ≤ C * Real.log x := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨2 / Real.log 2 + |C₀| / Real.log 2, by positivity, fun x hx2 ↦ ?_⟩
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hL_re : ∀ σ : ℝ, 1 < σ →
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ σ = (-logDeriv riemannZeta (σ : ℂ)).re := fun σ hσ ↦ by
    have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (σ : ℂ) =
        ((∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]; congr 1 with n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term, ArithmeticFunction.map_zero]
      · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div]
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    have hneg : LSeries (fun n ↦ (Λ n : ℂ)) (σ : ℂ) = -logDeriv riemannZeta (σ : ℂ) := by
      rw [logDeriv_apply, ← neg_div]
      simpa only [LSeries] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        (s := (σ : ℂ)) (by simpa)
    have hre := congrArg Complex.re hneg; rwa [hL_eq, Complex.ofReal_re] at hre
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log x := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogx_ge
  have hC0_le : C₀ ≤ |C₀| / Real.log 2 * Real.log x := by
    calc C₀ ≤ |C₀| * 1 := by linarith [le_abs_self C₀]
      _ ≤ |C₀| * ((1 / Real.log 2) * Real.log x) := by gcongr
      _ = |C₀| / Real.log 2 * Real.log x := by ring
  have hlog2_le1 : Real.log 2 ≤ 1 :=
    (Real.log_le_log (by norm_num) (by linarith [Real.exp_one_gt_d9])).trans_eq (Real.log_exp 1)
  by_cases hη : 1 / Real.log x ≤ 1
  · rw [hL_re c hc_gt1, show (c : ℂ) = 1 + ((1 / Real.log x : ℝ) : ℂ) by
        dsimp only [c]; push_cast; ring]
    have hbd := hC₀ (1 / Real.log x) (div_pos one_pos hlogx_pos) hη
    have htri := norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ)) -
      ((1 / Real.log x : ℝ) : ℂ)⁻¹) ((1 / Real.log x : ℝ) : ℂ)⁻¹
    rw [sub_add_cancel] at htri
    have hnorm_inv : ‖((1 / Real.log x : ℝ) : ℂ)⁻¹‖ = Real.log x := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos hlogx_pos), one_div, inv_inv]
    have h1 : (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))).re ≤ Real.log x + C₀ :=
      (Complex.re_le_norm _).trans (by linarith)
    have hlogx_le : Real.log x ≤ (2 / Real.log 2) * Real.log x := by
      have h12 : (1 : ℝ) ≤ 2 / Real.log 2 := by rw [one_le_div hlog2]; linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h12 hlogx_pos.le
    calc (-logDeriv riemannZeta (1 + ((1 / Real.log x : ℝ) : ℂ))).re
        ≤ Real.log x + C₀ := h1
      _ ≤ (2 / Real.log 2) * Real.log x + |C₀| / Real.log 2 * Real.log x :=
          add_le_add hlogx_le hC0_le
      _ = (2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x := by ring
  · push Not at hη
    have hle2 : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
      (summable_vonMangoldt_div_rpow hc_gt1).tsum_le_tsum (fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          gcongr; dsimp only [c]; linarith) (summable_vonMangoldt_div_rpow (by norm_num))
    rw [hL_re 2 (by norm_num)] at hle2
    have hbd1 := hC₀ 1 zero_lt_one le_rfl
    rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.ofReal_one,
      inv_one] at hbd1
    have htri := norm_add_le (-logDeriv riemannZeta ((2 : ℝ) : ℂ) - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    have hle_re := (Complex.re_le_norm _).trans
      (by linarith : ‖-logDeriv riemannZeta ((2 : ℝ) : ℂ)‖ ≤ 1 + C₀)
    have h2_le : (1 : ℝ) ≤ (2 / Real.log 2) * Real.log x := h1_le.trans (by gcongr; norm_num)
    calc ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ 1 + C₀ := hle2.trans hle_re
      _ ≤ (2 / Real.log 2) * Real.log x + |C₀| / Real.log 2 * Real.log x :=
          add_le_add h2_le hC0_le
      _ = (2 / Real.log 2 + |C₀| / Real.log 2) * Real.log x := by ring

/-- Pointwise bound on a close Perron error term `n ∈ {⌊x⌋₊, ⌊x⌋₊ + 1}` keeping the
nearest-other-prime-power jump saving `min 1 (x / (T * distOtherPrimePow x))` together with
the endpoint error `O(x * (log x) ^ 2 / T)`. -/
private lemma norm_close_perron_term_le {q : ℕ} (χ : DirichletCharacter ℂ q) {x T : ℝ}
    (hx2 : 2 ≤ x) (hT : 2 ≤ T) {n : ℕ}
    (hn_lo : x / 2 ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * x) :
    let c : ℝ := 1 + 1 / Real.log x
    let K₁ : ℝ := 2 * (2 * (2 : ℝ) ^ (1 + 1 / Real.log 2) + 1)
    let K₂ : ℝ := 4 * (2 : ℝ) ^ (1 + 1 / Real.log 2) / π
    let K₃ : ℝ := (1 + 1 / Real.log 2) / (π * Real.log 2)
    ‖(↗χ * ↗Λ) n * TauCeti.truncatedPerronKernel (x / (n : ℝ)) c T -
        (↗χ * ↗Λ) n * TauCeti.perronStep (x / (n : ℝ))‖ ≤
      max K₁ K₂ * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) +
        K₃ * (x * (Real.log x) ^ 2 / T) := by
  intro c K₁ K₂ K₃
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by linarith
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hdist_pos : 0 < distOtherPrimePow x := distOtherPrimePow_pos x
  have hmin_nn : 0 ≤ Real.log x * min 1 (x / (T * distOtherPrimePow x)) :=
    mul_nonneg hlogx_pos.le (le_min zero_le_one (by positivity))
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hK₂_pos : 0 < K₂ := by dsimp only [K₂]; positivity
  have hK₃_pos : 0 < K₃ := by dsimp only [K₃]; positivity
  have hcoeff : ‖(↗χ * ↗Λ) n‖ ≤ (Λ n : ℝ) := by
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _)
      ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
  have hΛ : (Λ n : ℝ) ≤ 2 * Real.log x :=
    ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn_rpos hn_hi).trans
      (by rw [Real.log_mul (by norm_num) hx_pos.ne']; linarith))
  have hxn_pow : (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) :=
    (Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le)
      ((div_le_iff₀ hn_rpos).mpr (by linarith)) hc_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le one_le_two hc_le)
  rw [← mul_sub, norm_mul]
  by_cases hpp : IsPrimePow n
  · by_cases hEq : (n : ℝ) = x
    · have hdiv1 : x / (n : ℝ) = 1 := by rw [hEq, div_self hx_pos.ne']
      rw [hdiv1]
      have hterm1 : ‖(↗χ * ↗Λ) n‖ *
            ‖TauCeti.truncatedPerronKernel 1 c T - TauCeti.perronStep 1‖ ≤
          (2 * Real.log x) * (c / (π * T)) :=
        mul_le_mul (hcoeff.trans hΛ) (norm_truncatedPerronKernel_one_sub_step_le hc_pos hT_pos)
          (norm_nonneg _) (by positivity)
      have hterm2 : (2 * Real.log x) * (c / (π * T)) ≤ K₃ * (x * (Real.log x) ^ 2 / T) := by
        have h1 : 2 * c ≤ x * (1 + 1 / Real.log 2) := by
          have : 0 < 1 + 1 / Real.log 2 := by positivity
          nlinarith
        have h2 : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
        calc (2 * Real.log x) * (c / (π * T))
            = (2 * c) * (Real.log x / (π * T)) * 1 := by ring
          _ ≤ (x * (1 + 1 / Real.log 2)) * (Real.log x / (π * T)) *
                (Real.log x / Real.log 2) := by gcongr
          _ = K₃ * (x * (Real.log x) ^ 2 / T) := by dsimp only [K₃]; ring
      have hfirst_nn :
          0 ≤ max K₁ K₂ * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) := by
        exact mul_nonneg (le_trans hK₁_pos.le (le_max_left _ _)) hmin_nn
      linarith
    · have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_rpos
      have hdiv_ne : x / (n : ℝ) ≠ 1 := fun h1 ↦
        hEq ((div_eq_one_iff_eq hn_rpos.ne').mp h1).symm
      set y : ℝ := x / (n : ℝ)
      have hbd1 : ‖(↗χ * ↗Λ) n‖ *
            ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤
          K₁ * Real.log x := by
        calc ‖(↗χ * ↗Λ) n‖ * ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖
            ≤ (2 * Real.log x) * (2 * y ^ c + 1) :=
              mul_le_mul (hcoeff.trans hΛ)
                (norm_truncatedPerronKernel_sub_step_le_universal hdiv_pos hc_pos hT_pos)
                (norm_nonneg _) (by positivity)
          _ ≤ (2 * Real.log x) * (2 * (2 : ℝ) ^ (1 + 1 / Real.log 2) + 1) := by gcongr
          _ = K₁ * Real.log x := by dsimp only [K₁]; ring
      have hbd2 : ‖(↗χ * ↗Λ) n‖ *
            ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤
          K₂ * (Real.log x * (x / (T * distOtherPrimePow x))) := by
        have habs_ge : distOtherPrimePow x ≤ |x - (n : ℝ)| :=
          distOtherPrimePow_le_abs_sub hpp hEq
        have habs_pos : 0 < |x - (n : ℝ)| := hdist_pos.trans_le habs_ge
        have hlog_lo := abs_sub_div_le_abs_log_div hx_pos hn_rpos hn_hi
        calc ‖(↗χ * ↗Λ) n‖ * ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖
            ≤ (2 * Real.log x) * (y ^ c / (π * T * |Real.log y|)) :=
              mul_le_mul (hcoeff.trans hΛ)
                (TauCeti.norm_truncatedPerronKernel_sub_step_le hdiv_pos hdiv_ne hc_pos hT_pos)
                (norm_nonneg _) (by positivity)
          _ ≤ (2 * Real.log x) * ((2 : ℝ) ^ (1 + 1 / Real.log 2) /
                (π * T * (|x - (n : ℝ)| / (2 * x)))) := by
              gcongr
          _ = K₂ * (Real.log x * (x / (T * |x - (n : ℝ)|))) := by
              dsimp only [K₂]; field_simp; ring
          _ ≤ K₂ * (Real.log x * (x / (T * distOtherPrimePow x))) := by gcongr
      have hmin_bd : ‖(↗χ * ↗Λ) n‖ *
            ‖TauCeti.truncatedPerronKernel y c T - TauCeti.perronStep y‖ ≤
          max K₁ K₂ * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) := by
        rw [mul_min_of_nonneg _ _ hlogx_pos.le, mul_one,
          mul_min_of_nonneg _ _ (le_trans hK₁_pos.le (le_max_left _ _))]
        exact le_min
          (hbd1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogx_pos.le))
          (hbd2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      have htail_nn : 0 ≤ K₃ * (x * (Real.log x) ^ 2 / T) := by positivity
      linarith
  · have hΛ0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
    simp only [Pi.mul_apply, hΛ0, Complex.ofReal_zero, mul_zero, norm_zero, zero_mul]
    have hfirst_nn :
        0 ≤ max K₁ K₂ * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) :=
      mul_nonneg (le_trans hK₁_pos.le (le_max_left _ _)) hmin_nn
    have htail_nn : 0 ≤ K₃ * (x * (Real.log x) ^ 2 / T) := by positivity
    linarith

/-- **Refined quantitative truncated Perron error bound for twisted von Mangoldt `↗χ * ↗Λ`**
at arbitrary real `x ≥ 2` and `T ≥ 2`, keeping the nearest-prime-power jump saving
`(log x) * min 1 (x / (T * distOtherPrimePow x)) + x * (log x) ^ 2 / T` uniformly in `q`
and `χ`. -/
theorem exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ),
      2 ≤ x → 2 ≤ T →
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
            TauCeti.perronIntegrand x c t) - psiZero x χ‖ ≤
        C * (Real.log x * min 1 (x / (T * distOtherPrimePow x)) +
          x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C_Λ, hC_Λ, hΛsum⟩ := exists_tsum_vonMangoldt_div_rpow_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := 2 * (2 * (2 : ℝ) ^ (1 + 1 / Real.log 2) + 1)
  set K₂ : ℝ := 4 * (2 : ℝ) ^ (1 + 1 / Real.log 2) / π
  set K₃ : ℝ := (1 + 1 / Real.log 2) / (π * Real.log 2)
  set C_jump : ℝ := 2 * max K₁ K₂
  set C_end : ℝ := 2 * K₃
  set C_tail : ℝ := Real.exp 1 * C_Λ / (π * (Real.log 2) ^ 2)
  set C_near : ℝ := (2 : ℝ) ^ (1 + 1 / Real.log 2) * (20 / π) * (1 + 1 / Real.log 2)
  have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
  have hC_jump_pos : 0 < C_jump := by
    dsimp only [C_jump]; exact mul_pos two_pos (lt_of_lt_of_le hK₁_pos (le_max_left _ _))
  refine ⟨C_jump + C_end + C_tail + C_near, by positivity, fun {q} _ χ x T hx2 hT ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx2
  have hlogx_pos : 0 < Real.log x := hlog2.trans_le hlogx_ge
  set c : ℝ := 1 + 1 / Real.log x
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlogx_pos]
  have hc_pos : 0 < c := by linarith
  have hc_le : c ≤ 1 + 1 / Real.log 2 := by dsimp only [c]; gcongr
  have hxc : x ^ c = x * Real.exp 1 := by
    dsimp only [c]
    rw [Real.rpow_add hx_pos, Real.rpow_one, Real.rpow_def_of_pos hx_pos,
      mul_one_div_cancel hlogx_pos.ne']
  have hLsum : LSeriesSummable (↗χ * ↗Λ) (c : ℂ) :=
    LSeriesSummable_twist_vonMangoldt χ (by simpa using hc_gt1)
  have hint_eq : (∫ t in (-T)..T, (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
      TauCeti.perronIntegrand x c t) =
      ∫ t in (-T)..T, LSeries (↗χ * ↗Λ) ((c : ℂ) + (t : ℂ) * I) *
        TauCeti.perronIntegrand x c t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [χ.logDeriv_LFunction_eq_neg_LSeries (by simp [hc_gt1]), neg_neg]
  dsimp only
  rw [hint_eq, TauCeti.truncatedPerron_LSeries hx_pos hc_pos (by linarith) hLsum,
    ← tsum_twist_vonMangoldt_mul_perronStep (by linarith) χ]
  set m : ℕ := ⌊x⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hx2)
  have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hx_lt_m1 : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
  set N_close : Finset ℕ := {m, m + 1}
  set S_near : Finset ℕ := (Finset.Icc 1 (2 * m + 2)).filter fun n ↦
    x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x
  have hN_sub : N_close ⊆ S_near := fun n hn ↦ by
    have hm_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    simp only [N_close, Finset.mem_insert, Finset.mem_singleton] at hn
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (by rcases hn with rfl | rfl <;> omega), ?_⟩
    rcases hn with rfl | rfl <;> [exact ⟨by linarith, by linarith⟩;
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩]
  set D : ℕ → ℂ := fun n ↦
    (↗χ * ↗Λ) n * TauCeti.truncatedPerronKernel (x / (n : ℝ)) c T -
      (↗χ * ↗Λ) n * TauCeti.perronStep (x / (n : ℝ))
  set M : ℕ → ℝ := fun n ↦ if n ∈ N_close then ‖D n‖
    else (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
  have hM_nn : ∀ n : ℕ, 0 ≤ M n := fun n ↦ by
    dsimp only [M]; split_ifs
    · exact norm_nonneg _
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hD_le_M : ∀ n : ℕ, ‖D n‖ ≤ M n := fun n ↦ by
    have hcoeff : ‖(↗χ * ↗Λ) n‖ ≤ (Λ n : ℝ) := by
      rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _)
        ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
    dsimp only [M]
    by_cases hnc : n ∈ N_close
    · simp only [hnc, ↓reduceIte]; exact le_rfl
    · simp only [hnc, ↓reduceIte]
      dsimp only [D]; rw [← mul_sub, norm_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [ArithmeticFunction.map_zero]
      · have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hdiv_pos : 0 < x / (n : ℝ) := div_pos hx_pos hn_rpos
        have hxn_ne : x / (n : ℝ) ≠ 1 := fun h1 ↦ hnc <| by
          have hxn : x = (n : ℝ) := (div_eq_one_iff_eq hn_rpos.ne').mp h1
          simp [N_close, m, hxn]
        exact mul_le_mul hcoeff (TauCeti.norm_truncatedPerronKernel_sub_step_le hdiv_pos hxn_ne
          hc_pos (by linarith)) (norm_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  have hM_out : ∀ n : ℕ, n ∉ S_near →
      M n ≤ (x * Real.exp 1 / (π * T * Real.log 2)) *
        ((Λ n : ℝ) / (n : ℝ) ^ c) := fun n hn ↦ by
    have hnc : n ∉ N_close := fun hc ↦ hn (hN_sub hc)
    dsimp only [M]; simp only [hnc, ↓reduceIte]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp [ArithmeticFunction.map_zero]
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlog_ge : Real.log 2 ≤ |Real.log (x / (n : ℝ))| := by
      have hnot : ¬ (x / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * x) := fun h ↦ hn <|
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn_pos,
          Nat.cast_le.mp (by push_cast; linarith : (n : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ))⟩, h⟩
      rcases lt_or_ge (n : ℝ) (x / 2) with hlt | hge
      · have h2 : 2 ≤ x / (n : ℝ) := (le_div_iff₀ hn_rpos).mpr (by linarith)
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
      · have hgt : 2 * x < (n : ℝ) := by by_contra hle; exact hnot ⟨hge, le_of_not_gt hle⟩
        have h2 : 2 ≤ (n : ℝ) / x := (le_div_iff₀ hx_pos).mpr (by linarith)
        rw [show Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) by
              rw [← Real.log_inv, inv_div],
          abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact Real.log_le_log (by norm_num) h2
    rw [Real.div_rpow hx_pos.le hn_rpos.le, hxc]
    have hle1 : (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * |Real.log (x / (n : ℝ))|) ≤
        (x * Real.exp 1 / (n : ℝ) ^ c) / (π * T * Real.log 2) := by gcongr
    exact (mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg).trans_eq (by ring)
  have hLsum_real : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c :=
    summable_vonMangoldt_div_rpow hc_gt1
  have hfin : Summable fun n : ℕ ↦ if n ∈ S_near then M n else 0 :=
    summable_of_ne_finset_zero (s := S_near) fun n hn ↦ by simp [hn]
  have hM_sum : Summable M :=
    Summable.of_nonneg_of_le hM_nn (fun n ↦ by
      by_cases hn : n ∈ S_near
      · simp only [hn, ↓reduceIte]
        have := mul_nonneg (by positivity : 0 ≤ x * Real.exp 1 / (π * T * Real.log 2))
          (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n))
            (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ c))
        linarith
      · simp only [hn, ↓reduceIte, add_zero]; exact hM_out n hn)
      ((hLsum_real.mul_left _).add hfin)
  have hD_norm_sum : Summable (fun n ↦ ‖D n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hD_le_M hM_sum
  have hstep_sum :
      Summable fun n : ℕ ↦ (↗χ * ↗Λ) n * TauCeti.perronStep (x / (n : ℝ)) :=
    summable_of_ne_finset_zero (s := Finset.Iic m) fun n hn ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [Pi.mul_apply, ArithmeticFunction.map_zero]
      · have hgt : m < n := by simp only [Finset.mem_Iic, not_le] at hn; exact hn
        rw [TauCeti.perronStep_of_lt_one ((div_lt_one (Nat.cast_pos.mpr hn_pos)).mpr
          (lt_of_lt_of_le hx_lt_m1 (by exact_mod_cast hgt))), mul_zero]
  have hK_sum :
      Summable fun n : ℕ ↦ (↗χ * ↗Λ) n * TauCeti.truncatedPerronKernel (x / (n : ℝ)) c T := by
    simpa [D] using (Summable.of_norm hD_norm_sum).add hstep_sum
  rw [← hK_sum.tsum_sub hstep_sum]
  refine ((norm_tsum_le_tsum_norm hD_norm_sum).trans
    (Summable.tsum_le_tsum hD_le_M hD_norm_sum hM_sum)).trans ?_
  have hM_split : ∑' n : ℕ, M n ≤ (∑ n ∈ N_close, M n) + (∑ n ∈ S_near \ N_close, M n) +
      (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
    have hcomp : Summable fun n : ℕ ↦ if n ∈ S_near then 0 else M n :=
      (hM_sum.sub hfin).congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    have hpart : ∑' n : ℕ, M n =
        (∑ n ∈ S_near, M n) + ∑' n : ℕ, (if n ∈ S_near then 0 else M n) := by
      have hite : ∑ n ∈ S_near, M n = ∑' n : ℕ, if n ∈ S_near then M n else 0 := by
        rw [tsum_eq_sum (s := S_near) (fun n hn ↦ by simp [hn])]
        exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
      rw [hite, ← hfin.tsum_add hcomp]
      exact tsum_congr fun n ↦ by by_cases hn : n ∈ S_near <;> simp [hn]
    rw [hpart, (Finset.sum_sdiff hN_sub).symm.trans (add_comm _ _)]
    gcongr; rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) hcomp (hLsum_real.mul_left _)
    by_cases hn : n ∈ S_near
    · simp only [hn, ↓reduceIte]
      exact mul_nonneg (by positivity)
        (div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) (by positivity))
    · simp only [hn, ↓reduceIte]; exact hM_out n hn
  have hS_bounds : ∀ n ∈ S_near,
      (Λ n : ℝ) ≤ 2 * Real.log x ∧ (x / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ (1 + 1 / Real.log 2) := by
    intro n hn; obtain ⟨hIcc, hlo, hhi⟩ := Finset.mem_filter.mp hn
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hIcc).1
    refine ⟨ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hn_rpos hhi).trans
        (by rw [Real.log_mul (by norm_num) hx_pos.ne']; linarith)),
      (Real.rpow_le_rpow (div_nonneg hx_pos.le hn_rpos.le)
        ((div_le_iff₀ hn_rpos).mpr (by linarith)) hc_pos.le).trans
        (Real.rpow_le_rpow_of_exponent_le one_le_two hc_le)⟩
  have hdist_pos : 0 < distOtherPrimePow x := distOtherPrimePow_pos x
  have hjump_nn : 0 ≤ Real.log x * min 1 (x / (T * distOtherPrimePow x)) :=
    mul_nonneg hlogx_pos.le (le_min zero_le_one (by positivity))
  have hclose_bd : ∑ n ∈ N_close, M n ≤
      C_jump * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) +
        C_end * (x * (Real.log x) ^ 2 / T) := by
    set B : ℝ := max K₁ K₂ * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) +
      K₃ * (x * (Real.log x) ^ 2 / T)
    have hB_nn : 0 ≤ B := add_nonneg
      (mul_nonneg (le_trans hK₁_pos.le (le_max_left _ _)) hjump_nn) (by positivity)
    calc ∑ n ∈ N_close, M n
        ≤ ∑ _ ∈ N_close, B := Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp (hN_sub hn)
          dsimp only [M]; simp only [hn, ↓reduceIte]
          exact norm_close_perron_term_le χ hx2 hT hlo hhi
      _ = (N_close.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * B := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_le_two : N_close.card ≤ 2)) hB_nn
      _ = C_jump * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) +
            C_end * (x * (Real.log x) ^ 2 / T) := by dsimp only [B, C_jump, C_end]; ring
  have htail_bd : (x * Real.exp 1 / (π * T * Real.log 2)) *
      ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c ≤ C_tail * (x * (Real.log x) ^ 2 / T) := by
    have hrat : (1 : ℝ) ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
    calc (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c
        ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * (C_Λ * Real.log x) * 1 := by
          rw [mul_one]; gcongr; exact hΛsum x hx2
      _ ≤ (x * Real.exp 1 / (π * T * Real.log 2)) * (C_Λ * Real.log x) *
            (Real.log x / Real.log 2) := by gcongr
      _ = C_tail * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_tail]; ring
  have hnear_bd : ∑ n ∈ S_near \ N_close, M n ≤ C_near * (x * (Real.log x) ^ 2 / T) := by
    have hsub_Icc :
        S_near \ N_close ⊆ Finset.Icc 1 (m - 1) ∪ Finset.Icc (m + 2) (2 * m + 2) := fun n hn ↦ by
      obtain ⟨hS, hnc⟩ := Finset.mem_sdiff.mp hn
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hS).1
      simp only [N_close, Finset.mem_insert, Finset.mem_singleton, not_or] at hnc
      rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]; omega
    calc ∑ n ∈ S_near \ N_close, M n
        ≤ ∑ n ∈ S_near \ N_close,
            ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
              (1 / |x - (n : ℝ)|) := Finset.sum_le_sum fun n hn ↦ by
          obtain ⟨hS, hnc⟩ := Finset.mem_sdiff.mp hn
          obtain ⟨hIcc, _, hhi⟩ := Finset.mem_filter.mp hS
          obtain ⟨hΛ, hxn⟩ := hS_bounds n hS
          have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hIcc).1
          have habs_pos : 0 < |x - (n : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr fun hEq ↦ hnc <| by
            simp [N_close, m, hEq])
          have hlog_lo := abs_sub_div_le_abs_log_div hx_pos hn_rpos hhi
          dsimp only [M]; simp only [hnc, ↓reduceIte]
          calc (Λ n : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
              ≤ (2 * Real.log x) * ((2 : ℝ) ^ (1 + 1 / Real.log 2) /
                  (π * T * (|x - (n : ℝ)| / (2 * x)))) :=
                mul_le_mul hΛ (div_le_div₀ (by positivity) hxn (by positivity) (by gcongr))
                  (by positivity) (by positivity)
            _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
                  (1 / |x - (n : ℝ)|) := by field_simp; ring
      _ = ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            ∑ n ∈ S_near \ N_close, (1 / |x - (n : ℝ)|) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (1 + 1 / Real.log 2) * (4 * x * Real.log x) / (π * T)) *
            (5 * (1 + 1 / Real.log 2) * Real.log x) := by
          gcongr; exact sum_inv_abs_sub_le hx2 hsub_Icc
      _ = C_near * (x * (Real.log x) ^ 2 / T) := by dsimp only [C_near]; ring
  have hfrac_nn : 0 ≤ x * (Real.log x) ^ 2 / T := by positivity
  calc ∑' n : ℕ, M n
      ≤ (∑ n ∈ N_close, M n) + (∑ n ∈ S_near \ N_close, M n) +
          (x * Real.exp 1 / (π * T * Real.log 2)) * ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := hM_split
    _ ≤ (C_jump * (Real.log x * min 1 (x / (T * distOtherPrimePow x))) +
          C_end * (x * (Real.log x) ^ 2 / T)) +
        C_near * (x * (Real.log x) ^ 2 / T) + C_tail * (x * (Real.log x) ^ 2 / T) :=
        add_le_add (add_le_add hclose_bd hnear_bd) htail_bd
    _ ≤ (C_jump + C_end + C_tail + C_near) *
          (Real.log x * min 1 (x / (T * distOtherPrimePow x)) +
            x * (Real.log x) ^ 2 / T) := by
        have h1 : 0 ≤ (C_end + C_tail + C_near) *
            (Real.log x * min 1 (x / (T * distOtherPrimePow x))) := by
          exact mul_nonneg (by positivity) hjump_nn
        have h2 : 0 ≤ C_jump * (x * (Real.log x) ^ 2 / T) := by positivity
        linarith

/-- **Quantitative truncated Perron error bound for twisted von Mangoldt `↗χ * ↗Λ`** at arbitrary
real `x ≥ 2` and `T ≥ 2`, uniformly in the level `q` and Dirichlet character `χ`. -/
theorem exists_perron_twist_vonMangoldt_error_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ),
      2 ≤ x → 2 ≤ T →
      let c : ℝ := 1 + 1 / Real.log x
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, (-logDeriv χ.LFunction ((c : ℂ) + (t : ℂ) * I)) *
            TauCeti.perronIntegrand x c t) - psiZero x χ‖ ≤
        C * (Real.log x + x * (Real.log x) ^ 2 / T) := by
  obtain ⟨C, hC, hbound⟩ := exists_perron_twist_vonMangoldt_error_le_distOtherPrimePow
  refine ⟨C, hC, fun {q} _ χ x T hx2 hT ↦ (hbound χ x T hx2 hT).trans ?_⟩
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmin_le : Real.log x * min 1 (x / (T * distOtherPrimePow x)) ≤ Real.log x :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hlogx_nn).trans_eq (mul_one _)
  gcongr

end Papers.arxiv_2304_13605
