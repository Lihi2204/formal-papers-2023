module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun Hye Lee, Ramin Takloo-Bighash, "A two
   variable zeta function associated to the space of binary forms of degree $d$",
   arXiv:2309.05861, https://arxiv.org/abs/2309.05861. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Order.LeftRight
public import Papers.arxiv_2309_05861.HalfPlaneLBounds
public import Papers.arxiv_2309_05861.ZetaOrthogonality

import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Vertical-Strip Representation and Boundary Polydisc Propagation on $\mathrm{Re}(s_2) = 0$

This module develops the vertical-strip meromorphic quotient representation and boundary polydisc
propagation machinery used to refute global $\mathbb{C}^2$ meromorphy in
Eun Hye Lee and Ramin Takloo-Bighash, *A two variable zeta function associated to the space of
binary forms of degree $d$* (`arXiv:2309.05861v1`), under standard Lean axioms.

Specifically:
1. For primes $p_0 \equiv 3 \pmod{4}$ with $p_0 > 5$, `imagPolePoint p₀ = i π / log p₀`
   accumulates at $0$ on $\mathrm{Re}(s_2) = 0$ and satisfies $L(z_0, \eta_{p_0}) \neq 0$
   (`twistChar_one_LFunction_imagPolePoint_ne_zero`).
2. Uniform vertical-strip growth bounds across all moduli and Dirichlet characters on
   $z_0 + [0, 1/2]$ (`exists_uniform_LFunction_bound_on_segment`).
3. Period-$8$ quotient factorization `zetaTilde A 1 s₁ s₂ = zetaNumer A (s₁, s₂) /
   zetaDenom (s₁, s₂)` on $\{ \mathrm{Re}(s_1) > 1 \} \times \{ \mathrm{Re}(s_2) > 1 \}$, with
   joint complex analyticity of numerator and denominator on `meroStripDomain C₀`
   (`analyticOnNhd_zetaDenom`, `analyticOnNhd_zetaNumer`).
4. Boundary-polydisc quotient propagation (`eventually_eq_div_on_boundary_outside_countable`):
   any global meromorphic continuation of $f$ matching `G / H` for $\mathrm{Re}(s_2) > 1$ agrees
   with `G / H` along $z_0 + \sigma$ as $\sigma \to 0^+$ for all large real $s_1$ outside a
   countable exceptional set.

## Main declarations

* `Papers.arxiv_2309_05861.imagPolePoint`,
  `Papers.arxiv_2309_05861.exists_prime_mod_four_imagPolePoint_mem_ball`,
  `Papers.arxiv_2309_05861.twistChar_one_LFunction_imagPolePoint_ne_zero`: imaginary-axis
  accumulating pole points and nonvanishing of the twisted $L$-value.
* `Papers.arxiv_2309_05861.exists_uniform_LFunction_bound_on_segment`: uniform strip bound across
  moduli and characters along $z_0 + [0, 1/2]$.
* `Papers.arxiv_2309_05861.mod8CharWeight`, `Papers.arxiv_2309_05861.zetaDenom₂`,
  `Papers.arxiv_2309_05861.zetaDenom`, `Papers.arxiv_2309_05861.oddKTerm`,
  `Papers.arxiv_2309_05861.zetaNumer`,
  `Papers.arxiv_2309_05861.zetaTilde_eq_div_of_mod8_periodic`:
  period-$8$ quotient representation of $\tilde\zeta_{A, 1}$.
* `Papers.arxiv_2309_05861.meroStripDomain`,
  `Papers.arxiv_2309_05861.analyticOnNhd_zetaDenom`,
  `Papers.arxiv_2309_05861.analyticOnNhd_zetaNumer`,
  `Papers.arxiv_2309_05861.eventually_eq_div_on_boundary_outside_countable`: joint analyticity
  on the vertical strip and boundary quotient propagation.
-/

public section

namespace Papers.arxiv_2309_05861

open Complex Filter Finset Metric Set
open scoped Topology

/-! ### 1. Infinitely Many Primes `p₀ ≡ 3 (mod 4)` and Imaginary-Axis Nonvanishing -/

private lemma mod_four_eq_one_of_all_prime_factors {m : ℕ} (hm : 1 ≤ m)
    (hall : ∀ p : ℕ, p.Prime → p ∣ m → p % 4 = 1) : m % 4 = 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hlt.ne'
      have hdvd : p ∣ m := Nat.minFac_dvd m
      have hp4 : p % 4 = 1 := hall p hp hdvd
      let q := m / p
      have hmul : p * q = m := Nat.mul_div_cancel' hdvd
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
        · rw [hq0, mul_zero] at hmul; omega
        · exact hq_pos
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      have hq4 : q % 4 = 1 :=
        ih q hq_lt hq_pos fun r hr hrq ↦ hall r hr (hrq.trans (Nat.div_dvd_of_dvd hdvd))
      rw [← hmul, Nat.mul_mod, hp4, hq4]

private lemma exists_prime_gt_mod_four_eq_three (N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 4 = 3 := by
  let F : ℕ := (N + 3).factorial
  have hF_pos : 6 ≤ F := by
    have h3 : (3 : ℕ).factorial ≤ (N + 3).factorial := Nat.factorial_le (by omega)
    have h6 : (3 : ℕ).factorial = 6 := by decide
    omega
  let M : ℕ := 4 * F - 1
  have hM_mod : M % 4 = 3 := by omega
  have hM_gt1 : 1 < M := by omega
  have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p % 4 = 3 := by
    by_contra! hno
    have hall1 : ∀ p : ℕ, p.Prime → p ∣ M → p % 4 = 1 := fun p hp hpM ↦ by
      have hp2 : p ≠ 2 := fun h2 ↦ by
        subst h2
        obtain ⟨k, hk⟩ := hpM
        omega
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hne3 : p % 4 ≠ 3 := hno p hp hpM
      omega
    have h1 := mod_four_eq_one_of_all_prime_factors hM_gt1.le hall1
    omega
  obtain ⟨p, hp, hpM, hp4⟩ := hex_p
  refine ⟨p, ?_, hp, hp4⟩
  by_contra! hp_le
  have hpF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
  have hp4F : p ∣ 4 * F := dvd_mul_of_dvd_right hpF 4
  have hadd : M + 1 = 4 * F := by omega
  rw [← hadd] at hp4F
  exact hp.not_dvd_one ((Nat.dvd_add_right hpM).mp hp4F)

/-- Purely imaginary pole coordinate `i * (π / log p₀)` associated to a prime `p₀`. -/
@[expose] noncomputable def imagPolePoint (p₀ : ℕ) : ℂ :=
  Complex.I * ((Real.pi / Real.log p₀ : ℝ) : ℂ)

/-- Definitional unfolding of `imagPolePoint`. -/
theorem imagPolePoint_def (p₀ : ℕ) :
    imagPolePoint p₀ = Complex.I * ((Real.pi / Real.log p₀ : ℝ) : ℂ) :=
  rfl

/-- Real part of `imagPolePoint p₀` vanishes. -/
theorem imagPolePoint_re (p₀ : ℕ) : (imagPolePoint p₀).re = 0 := by
  rw [imagPolePoint_def, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Imaginary part of `imagPolePoint p₀` equals `π / log p₀`. -/
theorem imagPolePoint_im (p₀ : ℕ) : (imagPolePoint p₀).im = Real.pi / Real.log p₀ := by
  rw [imagPolePoint_def, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- For every `ε > 0`, there is a prime `p₀ > 5` with `p₀ ≡ 3 (mod 4)` such that
`imagPolePoint p₀` lies in `Metric.ball 0 ε` and is nonzero. -/
theorem exists_prime_mod_four_imagPolePoint_mem_ball {ε : ℝ} (hε : 0 < ε) :
    ∃ p₀ : ℕ, 5 < p₀ ∧ p₀.Prime ∧ p₀ % 4 = 3 ∧
      imagPolePoint p₀ ∈ Metric.ball (0 : ℂ) ε ∧ imagPolePoint p₀ ≠ 0 := by
  let N₀ : ℕ := max 5 (⌈Real.exp (Real.pi / ε)⌉₊ + 1)
  obtain ⟨p₀, hp₀N, hp₀, hp₀4⟩ := exists_prime_gt_mod_four_eq_three N₀
  have hp₀5 : 5 < p₀ := lt_of_le_of_lt (le_max_left _ _) hp₀N
  have hp₀_ceil : ⌈Real.exp (Real.pi / ε)⌉₊ + 1 < p₀ := lt_of_le_of_lt (le_max_right _ _) hp₀N
  have hexp_lt : Real.exp (Real.pi / ε) < (p₀ : ℝ) := by
    calc Real.exp (Real.pi / ε) ≤ (⌈Real.exp (Real.pi / ε)⌉₊ : ℝ) := Nat.le_ceil _
      _ < (p₀ : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (Real.pi / ε)⌉₊ < p₀)
  have hp₀_pos : (0 : ℝ) < p₀ := by positivity
  have hlog_gt : Real.pi / ε < Real.log p₀ := (Real.lt_log_iff_exp_lt hp₀_pos).mpr hexp_lt
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have ht_pos : 0 < Real.pi / Real.log p₀ := div_pos Real.pi_pos hlog_pos
  have ht_lt : Real.pi / Real.log p₀ < ε := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul : Real.pi < Real.log p₀ * ε := (div_lt_iff₀ hε).mp hlog_gt
    linarith
  have hnorm : ‖imagPolePoint p₀‖ = Real.pi / Real.log p₀ := by
    rw [imagPolePoint_def, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht_pos]
  refine ⟨p₀, hp₀5, hp₀, hp₀4, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact ht_lt
  · intro h0
    have := congrArg Complex.im h0
    rw [imagPolePoint_im, Complex.zero_im] at this
    linarith

private lemma jacobiDirichletChar_ne_one_of_mod_four_eq_three {p₀ : ℕ} (hp₀ : p₀.Prime)
    (hp₀4 : p₀ % 4 = 3) (hp₀_odd : Odd p₀) :
    jacobiDirichletChar p₀ hp₀_odd ≠ 1 := by
  let _ : NeZero p₀ := ⟨hp₀.ne_zero⟩
  intro h1
  have heval := congrArg (fun χ : DirichletCharacter ℂ p₀ ↦ χ (p₀ - 1 : ℕ)) h1
  rw [jacobiDirichletChar_natCast] at heval
  have hmod : (((p₀ - 1 : ℕ) : ℤ) % (p₀ : ℤ)) = (-1 : ℤ) % (p₀ : ℤ) := by
    have hcast : ((p₀ - 1 : ℕ) : ℤ) = (p₀ : ℤ) - 1 := by omega
    rw [hcast]
    have hpos : (0 : ℤ) < (p₀ : ℤ) := by exact_mod_cast hp₀.pos
    have h1' : ((p₀ : ℤ) - 1) % (p₀ : ℤ) = (p₀ : ℤ) - 1 :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2' : (-1 : ℤ) % (p₀ : ℤ) = (p₀ : ℤ) - 1 := by
      have : (-1 : ℤ) = (p₀ : ℤ) - 1 + (-1) * (p₀ : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right, h1']
    rw [h1', h2']
  have hjac : jacobiSym ((p₀ - 1 : ℕ) : ℤ) p₀ = -1 := by
    rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hp₀_odd,
      ZMod.χ₄_nat_three_mod_four hp₀4]
  have hcop : Nat.Coprime (p₀ - 1) p₀ := by
    have hp_eq : p₀ = (p₀ - 1) + 1 := by omega
    conv_rhs => rw [hp_eq]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hunit : IsUnit (((p₀ - 1 : ℕ) : ZMod p₀)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hone : (1 : DirichletCharacter ℂ p₀) (p₀ - 1 : ℕ) = 1 := MulChar.one_apply hunit
  rw [hjac, Int.cast_neg, Int.cast_one, hone] at heval
  norm_num at heval

private lemma isPrimitive_jacobiDirichletChar_of_mod_four_eq_three {p₀ : ℕ} [NeZero p₀]
    (hp₀ : p₀.Prime) (hp₀4 : p₀ % 4 = 3) (hp₀_odd : Odd p₀) :
    (jacobiDirichletChar p₀ hp₀_odd).IsPrimitive := by
  have hne1 := jacobiDirichletChar_ne_one_of_mod_four_eq_three hp₀ hp₀4 hp₀_odd
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd := (jacobiDirichletChar p₀ hp₀_odd).conductor_dvd_level
  rcases (Nat.dvd_prime hp₀).mp hdvd with hc1 | hcp
  · exact False.elim (hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1))
  · exact hcp

/-- Prime factors of `8` form `{2}`. -/
theorem primeFactors_eight_eq : (8 : ℕ).primeFactors = {2} := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
  exact Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two

/-- For an odd natural number `k`, `(8 * k).primeFactors = insert 2 k.primeFactors`. -/
theorem primeFactors_eight_mul_odd {k : ℕ} (hk : Odd k) :
    (8 * k).primeFactors = insert 2 k.primeFactors := by
  rw [Nat.primeFactors_mul (by decide : 8 ≠ 0) hk.pos.ne',
    primeFactors_eight_eq, Finset.singleton_union]

/-- An odd natural number does not have `2` as a prime factor. -/
theorem two_notMem_primeFactors_of_odd {k : ℕ} (hk : Odd k) :
    2 ∉ k.primeFactors := fun h2 ↦
  (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h2))

/-- For a prime `p₀ > 5` with `p₀ ≡ 3 (mod 4)`, the twisted $L$-value
`L(imagPolePoint p₀, twistChar 1 p₀ hp₀_odd)` is nonzero. -/
theorem twistChar_one_LFunction_imagPolePoint_ne_zero {p₀ : ℕ} [NeZero p₀]
    [NeZero (8 * p₀)] (hp₀5 : 5 < p₀) (hp₀ : p₀.Prime) (hp₀4 : p₀ % 4 = 3)
    (hp₀_odd : Odd p₀) :
    (twistChar (1 : DirichletCharacter ℂ 8) p₀ hp₀_odd).LFunction (imagPolePoint p₀) ≠ 0 := by
  have hprim := isPrimitive_jacobiDirichletChar_of_mod_four_eq_three hp₀ hp₀4 hp₀_odd
  have hne1 := jacobiDirichletChar_ne_one_of_mod_four_eq_three hp₀ hp₀4 hp₀_odd
  have hlog_pos : 0 < Real.log p₀ := Real.log_pos (by exact_mod_cast hp₀.one_lt)
  have ht_ne : Real.pi / Real.log p₀ ≠ 0 := (div_pos Real.pi_pos hlog_pos).ne'
  have hL_prim : (jacobiDirichletChar p₀ hp₀_odd).LFunction (imagPolePoint p₀) ≠ 0 := by
    have hz_eq : imagPolePoint p₀ = ((Real.pi / Real.log p₀ : ℝ) : ℂ) * Complex.I := by
      simp [imagPolePoint_def, mul_comm]
    rw [hz_eq]
    exact LFunction_ne_zero_of_re_eq_zero hprim ht_ne
  have htwist_eq : twistChar (1 : DirichletCharacter ℂ 8) p₀ hp₀_odd =
      (jacobiDirichletChar p₀ hp₀_odd).changeLevel (dvd_mul_left p₀ 8) := by
    ext x
    let n : ℕ := (x : ZMod (8 * p₀)).val
    have hnx : (n : ZMod (8 * p₀)) = x.1 := ZMod.natCast_zmod_val x.1
    have hcop : Nat.Coprime n (8 * p₀) :=
      (ZMod.isUnit_iff_coprime n (8 * p₀)).mp (hnx.symm ▸ x.isUnit)
    have hcop_int : IsCoprime (n : ℤ) ((8 * p₀ : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
      exact hcop
    have hu8 : IsUnit (n : ZMod 8) :=
      (ZMod.isUnit_iff_coprime n 8).mpr hcop.coprime_mul_right_right
    have hcl := DirichletCharacter.changeLevel_eq_cast_of_dvd'
      (jacobiDirichletChar p₀ hp₀_odd) (dvd_mul_left p₀ 8) hcop_int
    simp only [Int.cast_natCast] at hcl
    rw [← hnx, twistChar_natCast, MulChar.one_apply hu8, one_mul,
      ← jacobiDirichletChar_natCast p₀ hp₀_odd n, hcl]
  rw [htwist_eq, DirichletCharacter.LFunction_changeLevel (dvd_mul_left p₀ 8) _ (Or.inl hne1),
    primeFactors_eight_mul_odd hp₀_odd, hp₀.primeFactors,
    Finset.prod_insert (Finset.notMem_singleton.mpr (by omega : 2 ≠ p₀)),
    Finset.prod_singleton]
  have hp₀_zero : jacobiDirichletChar p₀ hp₀_odd p₀ = 0 := by
    rw [jacobiDirichletChar_natCast,
      jacobiSym.eq_zero_iff_not_coprime.mpr (by simp [hp₀.ne_one]), Int.cast_zero]
  rw [hp₀_zero, zero_mul, sub_zero, mul_one]
  refine mul_ne_zero hL_prim ?_
  have hp₀2 : p₀ ≠ 2 := by omega
  have hpm := two_cpow_ne_pm_one hp₀ hp₀2
  have hcop2 : (((2 : ℕ) : ℤ)).gcd p₀ = 1 := by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact Nat.coprime_two_left.mpr hp₀_odd
  rw [jacobiDirichletChar_natCast]
  have hz_def : imagPolePoint p₀ = Complex.I * (Real.pi / Real.log p₀) := by
    rw [imagPolePoint_def, Complex.ofReal_div]
  rw [hz_def]
  rcases jacobiSym.eq_one_or_neg_one hcop2 with h1 | hneg1
  · rw [h1, Int.cast_one, one_mul, sub_ne_zero]
    exact fun h ↦ hpm.1 h.symm
  · rw [hneg1, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add]
    intro h0
    exact hpm.2 (eq_neg_of_add_eq_zero_right h0)

/-! ### 2. Uniform Vertical-Strip Growth Bound Across All Moduli and Characters -/

private lemma prod_primeFactors_norm_one_sub_char_cpow_le {M N : ℕ} (hN : N ≠ 0)
    (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖ ≤ (N : ℝ) := by
  calc ‖∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖
      = ∏ p ∈ N.primeFactors, ‖1 - ψ p * (p : ℂ) ^ (-s)‖ := norm_prod _ _
    _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
        have hpow_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
            Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp_prime.one_le)
            (by linarith)
        have hmul_le : ‖ψ p * (p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [norm_mul]
          simpa only [one_mul] using
            mul_le_mul (ψ.norm_le_one p) hpow_le (norm_nonneg _) zero_le_one
        calc ‖1 - ψ p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖ψ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by rw [norm_one]; linarith
          _ ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

/-- Uniform polynomial-in-modulus bound `‖η.LFunction (z₀ + σ)‖ ≤ C_z * N ^ α` across all
moduli `N ≥ 1`, all Dirichlet characters `η : DirichletCharacter ℂ N`, and `σ ∈ [0, 1/2]`
for any purely imaginary base point `z₀` with `0 < z₀.im`. -/
theorem exists_uniform_LFunction_bound_on_segment {z₀ : ℂ} (hre : z₀.re = 0)
    (him : 0 < z₀.im) :
    ∃ C_z α : ℝ, 0 < C_z ∧ 2 ≤ α ∧
      ∀ (N : ℕ) [NeZero N] (η : DirichletCharacter ℂ N),
        ∀ σ ∈ Set.Icc (0 : ℝ) (1 / 2),
          ‖η.LFunction (z₀ + (σ : ℂ))‖ ≤ C_z * (N : ℝ) ^ α := by
  obtain ⟨C₀, A₀, B₀, hC₀, hA₀, _, hstrip⟩ :=
    DirichletCharacter.exists_norm_LFunction_le_on_strip 0 1
  let seg : Set ℂ := (fun σ : ℝ ↦ z₀ + (σ : ℂ)) '' Set.Icc (0 : ℝ) (1 / 2)
  have hseg_compact : IsCompact seg :=
    isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
  have hseg_cont : ContinuousOn riemannZeta seg := by
    rintro _ ⟨σ, _, rfl⟩
    have hne1 : z₀ + (σ : ℂ) ≠ 1 := by
      intro h1
      have := congrArg Complex.im h1
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, Complex.one_im] at this
      linarith
    exact (differentiableAt_riemannZeta hne1).continuousAt.continuousWithinAt
  obtain ⟨M_ζ, hM_ζ⟩ := hseg_compact.exists_bound_of_continuousOn hseg_cont
  let C_z : ℝ := max (max M_ζ 0) (C₀ * (|z₀.im| + 4) ^ B₀) + 1
  let α : ℝ := A₀ + 1
  have hC_z_pos : 0 < C_z := by
    have : 0 ≤ max (max M_ζ 0) (C₀ * (|z₀.im| + 4) ^ B₀) :=
      (le_max_right M_ζ 0).trans (le_max_left _ _)
    dsimp [C_z]; linarith
  refine ⟨C_z, α, hC_z_pos, by dsimp [α]; linarith, fun N _ η σ hσ ↦ ?_⟩
  let s : ℂ := z₀ + (σ : ℂ)
  have hs_re : s.re = σ := by simp [s, hre]
  have hs_im : s.im = z₀.im := by simp [s]
  have hs_lo : 0 ≤ s.re := by rw [hs_re]; exact hσ.1
  have hs_hi : s.re ≤ 1 := by rw [hs_re]; linarith [hσ.2]
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by
    have := congrArg Complex.im h1
    rw [hs_im, Complex.one_im] at this; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  by_cases hη : η = 1
  · subst hη
    change ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ C_z * (N : ℝ) ^ α
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs_ne1, norm_mul]
    have hprod := prod_primeFactors_norm_one_sub_cpow_le (NeZero.ne N) hs_lo
    have hζ : ‖riemannZeta s‖ ≤ C_z := by
      have h1 : ‖riemannZeta s‖ ≤ M_ζ := hM_ζ s ⟨σ, hσ, rfl⟩
      have h2 : M_ζ ≤ max (max M_ζ 0) (C₀ * (|z₀.im| + 4) ^ B₀) :=
        (le_max_left M_ζ 0).trans (le_max_left _ _)
      dsimp [C_z]; linarith
    have hN_pow : (N : ℝ) ≤ (N : ℝ) ^ α := by
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hN1 (by dsimp [α]; linarith)
    calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
        ≤ (N : ℝ) * C_z := mul_le_mul hprod hζ (norm_nonneg _) (by positivity)
      _ = C_z * (N : ℝ) := mul_comm _ _
      _ ≤ C_z * (N : ℝ) ^ α := mul_le_mul_of_nonneg_left hN_pow hC_z_pos.le
  · let d : ℕ := η.conductor
    have hd_ne : d ≠ 0 := η.conductor_ne_zero
    let _ : NeZero d := ⟨hd_ne⟩
    let ψ : DirichletCharacter ℂ d := η.primitiveCharacter
    have hψ_prim : ψ.IsPrimitive := η.primitiveCharacter_isPrimitive
    have hψ_eq : ψ.changeLevel η.conductor_dvd_level = η := η.changeLevel_primitiveCharacter
    have hψ_ne1 : ψ ≠ 1 := fun h1 ↦ hη (by rw [← hψ_eq, h1, map_one])
    rw [← hψ_eq, DirichletCharacter.LFunction_changeLevel η.conductor_dvd_level ψ (Or.inl hψ_ne1),
      norm_mul]
    have hd_le_N : (d : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos N) η.conductor_dvd_level
    have hL_bd : ‖ψ.LFunction s‖ ≤ C_z * (N : ℝ) ^ A₀ := by
      have h1 := hstrip ψ hψ_prim hψ_ne1 s hs_lo hs_hi
      rw [hs_im] at h1
      have hd_pow : (d : ℝ) ^ A₀ ≤ (N : ℝ) ^ A₀ :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) hd_le_N (by linarith)
      have hC_le : C₀ * (|z₀.im| + 4) ^ B₀ ≤ C_z := by
        have := le_max_right (max M_ζ 0) (C₀ * (|z₀.im| + 4) ^ B₀)
        dsimp [C_z]; linarith
      calc ‖ψ.LFunction s‖
          ≤ (C₀ * (|z₀.im| + 4) ^ B₀) * (d : ℝ) ^ A₀ := by linarith
        _ ≤ C_z * (N : ℝ) ^ A₀ :=
            mul_le_mul hC_le hd_pow (Real.rpow_nonneg (Nat.cast_nonneg d) _) hC_z_pos.le
    have hprod := prod_primeFactors_norm_one_sub_char_cpow_le (NeZero.ne N) ψ hs_lo
    calc ‖ψ.LFunction s‖ * ‖∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))‖
        ≤ (C_z * (N : ℝ) ^ A₀) * (N : ℝ) :=
          mul_le_mul hL_bd hprod (norm_nonneg _) (by positivity)
      _ = C_z * ((N : ℝ) ^ A₀ * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = C_z * (N : ℝ) ^ α := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < N)]

private lemma zmod8_units_sq : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide

private lemma zmod8_unit_mul_self (u : (ZMod 8)ˣ) : (u : ZMod 8) * u = 1 := by
  simpa [sq] using congrArg Units.val (zmod8_units_sq u)

private lemma dirichletChar_mod8_sq_eq_one (χ : DirichletCharacter ℂ 8) : χ ^ 2 = 1 := by
  ext x
  rw [MulChar.pow_apply_coe, sq, ← map_mul χ, zmod8_unit_mul_self, map_one χ,
    MulChar.one_apply x.isUnit]

/-- Every Dirichlet character modulo `8` is quadratic, so `(χ j)⁻¹ = χ j` for `j ∈ (ZMod 8)ˣ`. -/
theorem dirichletChar_mod8_inv_apply (χ : DirichletCharacter ℂ 8) (j : (ZMod 8)ˣ) :
    (χ j.1)⁻¹ = χ j.1 :=
  (eq_inv_of_mul_eq_one_left
    (by rw [← map_mul χ j.1 j.1, zmod8_unit_mul_self j, map_one χ])).symm

private lemma twistChar_mod8_sq_eq_one (χ : DirichletCharacter ℂ 8) {k : ℕ} [NeZero (8 * k)]
    (hk : Odd k) : (twistChar χ k hk) ^ 2 = 1 := by
  ext x
  let n : ℕ := (x : ZMod (8 * k)).val
  have hnx : (n : ZMod (8 * k)) = x.1 := ZMod.natCast_zmod_val x.1
  have hcop : Nat.Coprime n (8 * k) :=
    (ZMod.isUnit_iff_coprime n (8 * k)).mp (hnx.symm ▸ x.isUnit)
  have hu8 : IsUnit (n : ZMod 8) :=
    (ZMod.isUnit_iff_coprime n 8).mpr hcop.coprime_mul_right_right
  have hχn : χ (n : ZMod 8) ^ 2 = 1 := by
    rw [sq, ← map_mul, ← hu8.unit_spec, zmod8_unit_mul_self, map_one]
  have hgk : (n : ℤ).gcd k = 1 := by
    rw [Int.gcd_natCast_natCast, ← Nat.coprime_iff_gcd_eq_one]
    exact hcop.coprime_mul_left_right
  rw [MulChar.pow_apply_coe, MulChar.one_apply x.isUnit, ← hnx, twistChar_natCast, mul_pow,
    hχn, one_mul, ← Int.cast_pow, jacobiSym.sq_one hgk, Int.cast_one]

private lemma twistChar_mod8_sq_LFunction (χ : DirichletCharacter ℂ 8) {k : ℕ} [NeZero (8 * k)]
    (hk : Odd k) {s₂ : ℂ} (hs₂ : 2 * s₂ ≠ 1) :
    ((twistChar χ k hk) ^ 2).LFunction (2 * s₂) =
      ((1 - (2 : ℂ) ^ (-2 * s₂)) * riemannZeta (2 * s₂)) *
        ∏ p ∈ k.primeFactors, (1 - (p : ℂ) ^ (-2 * s₂)) := by
  rw [twistChar_mod8_sq_eq_one χ hk]
  change DirichletCharacter.LFunctionTrivChar (8 * k) (2 * s₂) = _
  rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := 8 * k) hs₂,
    primeFactors_eight_mul_odd hk, Finset.prod_insert (two_notMem_primeFactors_of_odd hk)]
  have hexp : ∀ z : ℂ, z ^ (-(2 * s₂)) = z ^ (-2 * s₂) := fun z ↦ by
    congr 1; ring
  simp only [hexp]
  ring

/-! ### 3. Period-8 Quotient Decomposition and Strip Analyticity -/

/-- Character-orthogonality weight modulo `8` for `corrCoeff · A 1 s₁`:
`4⁻¹ ∑_{j ∈ (ZMod 8)ˣ} (χ j)⁻¹ * corrCoeff j.val A 1 s₁`. -/
@[expose] noncomputable def mod8CharWeight (A : ℤ) (χ : DirichletCharacter ℂ 8) (s₁ : ℂ) : ℂ :=
  (4 : ℂ)⁻¹ * ∑ j : (ZMod 8)ˣ, (χ j.1)⁻¹ * corrCoeff j.1.val A 1 s₁

/-- Definitional unfolding of `mod8CharWeight`. -/
theorem mod8CharWeight_def (A : ℤ) (χ : DirichletCharacter ℂ 8) (s₁ : ℂ) :
    mod8CharWeight A χ s₁ =
      (4 : ℂ)⁻¹ * ∑ j : (ZMod 8)ˣ, (χ j.1)⁻¹ * corrCoeff j.1.val A 1 s₁ :=
  rfl

/-- Single-variable denominator `(1 - 2 ^ (-2 * s₂)) * riemannZeta (2 * s₂)`. -/
@[expose] noncomputable def zetaDenom₂ (s₂ : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (-2 * s₂)) * riemannZeta (2 * s₂)

/-- Definitional unfolding of `zetaDenom₂`. -/
theorem zetaDenom₂_def (s₂ : ℂ) :
    zetaDenom₂ s₂ = (1 - (2 : ℂ) ^ (-2 * s₂)) * riemannZeta (2 * s₂) :=
  rfl

/-- Two-variable denominator `zetaDenom₂ p.2`. -/
@[expose] noncomputable def zetaDenom (p : ℂ × ℂ) : ℂ :=
  zetaDenom₂ p.2

/-- Definitional unfolding of `zetaDenom`. -/
theorem zetaDenom_def (p : ℂ × ℂ) : zetaDenom p = zetaDenom₂ p.2 :=
  rfl

/-- Odd-`k` summand `(jacobiSym (-1) k / k ^ p.1) * L(p.2, twistChar χ k) /
∏_{q ∈ k.primeFactors} (1 - q ^ (-2 * p.2))`. -/
@[expose] noncomputable def oddKTerm (χ : DirichletCharacter ℂ 8) (k : { k : ℕ // Odd k })
    (p : ℂ × ℂ) : ℂ :=
  let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
  ((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
    ((twistChar χ k.1 k.2).LFunction p.2 /
      ∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2)))

/-- Definitional unfolding of `oddKTerm`. -/
theorem oddKTerm_def (χ : DirichletCharacter ℂ 8) (k : { k : ℕ // Odd k }) (p : ℂ × ℂ) :
    oddKTerm χ k p =
      let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
      ((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
        ((twistChar χ k.1 k.2).LFunction p.2 /
          ∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2))) :=
  rfl

/-- Numerator of the strip quotient representation of `zetaTilde A 1 p.1 p.2`. -/
@[expose] noncomputable def zetaNumer (A : ℤ) (p : ℂ × ℂ) : ℂ :=
  (riemannZeta p.1 / riemannZeta (2 * p.1)) *
    ∑ χ : DirichletCharacter ℂ 8,
      mod8CharWeight A χ p.1 * ∑' k : { k : ℕ // Odd k }, oddKTerm χ k p

/-- Definitional unfolding of `zetaNumer`. -/
theorem zetaNumer_def (A : ℤ) (p : ℂ × ℂ) :
    zetaNumer A p =
      (riemannZeta p.1 / riemannZeta (2 * p.1)) *
        ∑ χ : DirichletCharacter ℂ 8,
          mod8CharWeight A χ p.1 * ∑' k : { k : ℕ // Odd k }, oddKTerm χ k p :=
  rfl

/-- Coprimality with `8` characterizes odd natural numbers. -/
theorem coprime_eight_iff_odd (n : ℕ) : Nat.Coprime n 8 ↔ Odd n := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.coprime_pow_right_iff (by norm_num),
    Nat.coprime_two_right]

/-- Summability of `k ^ (-σ)` over odd positive integers `{ k : ℕ // Odd k }` for `1 < σ`. -/
theorem summable_odd_rpow_local {σ : ℝ} (hσ : 1 < σ) :
    Summable fun k : { k : ℕ // Odd k } ↦ (k.1 : ℝ) ^ (-σ) :=
  ((Real.summable_nat_rpow_inv.mpr hσ).comp_injective Subtype.val_injective).congr
    fun k ↦ by simp [Real.rpow_neg (Nat.cast_nonneg k.1)]

/-- Norm bound `‖(jacobiSym a k) * (jacobiSym b k) / k ^ s‖ ≤ k ^ (-s.re)` for `0 < k`. -/
theorem norm_jacobi_div_cpow_le {a b : ℤ} {k : ℕ} (hk : 0 < k) (s : ℂ) :
    ‖(jacobiSym a k : ℂ) * (jacobiSym b k : ℂ) / (k : ℂ) ^ s‖ ≤ (k : ℝ) ^ (-s.re) := by
  have hle : ∀ z : ℤ, ‖(jacobiSym z k : ℂ)‖ ≤ 1 := fun z ↦ by
    rcases jacobiSym.trichotomy z k with h | h | h <;> simp [h]
  have hmul : ‖(jacobiSym a k : ℂ)‖ * ‖(jacobiSym b k : ℂ)‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul (hle a) (hle b) (norm_nonneg _) zero_le_one
  rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos hk, Real.rpow_neg (Nat.cast_nonneg k),
    div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul
    (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg k) _))

private lemma totient_eight_eq : ((8 : ℕ).totient : ℂ) = 4 := by
  have h : (8 : ℕ).totient = 4 := by decide
  exact_mod_cast h

private lemma mod8_corrCoeff_indicator {A : ℤ} {s₁ : ℂ}
    (hper : ∀ n₁ n₂ : ℕ, n₁ ≡ n₂ [MOD 8] → corrCoeff n₁ A 1 s₁ = corrCoeff n₂ A 1 s₁)
    (n : ℕ) :
    (if Odd n then corrCoeff n A 1 s₁ else 0) =
      ∑ χ : DirichletCharacter ℂ 8, mod8CharWeight A χ s₁ * χ n := by
  have h1 : (if Odd n then corrCoeff n A 1 s₁ else 0) =
      ∑ j : (ZMod 8)ˣ,
        (if (n : ZMod 8) = j.1 then (1 : ℂ) else 0) * corrCoeff j.1.val A 1 s₁ := by
    by_cases hodd : Odd n
    · have hu : IsUnit (n : ZMod 8) :=
        (ZMod.isUnit_iff_coprime n 8).mpr ((coprime_eight_iff_odd n).mpr hodd)
      rw [ite_eq_left hodd, Finset.sum_eq_single_of_mem hu.unit (Finset.mem_univ _)]
      · rw [ite_eq_left (IsUnit.unit_spec hu).symm, one_mul]
        exact hper _ _ ((ZMod.natCast_eq_natCast_iff _ _ 8).mp
          (by rw [ZMod.natCast_zmod_val, IsUnit.unit_spec]))
      · intro _ _ hj
        rw [ite_eq_right (fun h ↦ hj (Units.ext (h.symm.trans (IsUnit.unit_spec hu)))), zero_mul]
    · have hnu : ¬ IsUnit (n : ZMod 8) := fun hu ↦
        hodd ((coprime_eight_iff_odd n).mp ((ZMod.isUnit_iff_coprime n 8).mp hu))
      rw [ite_eq_right hodd]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      have hne : (n : ZMod 8) ≠ j.1 := fun h ↦ hnu (h ▸ j.isUnit)
      rw [ite_eq_right hne, zero_mul]
  rw [h1]
  simp_rw [indicator_modEq_eq_sum_dirichletCharacter 8 _ (Units.isUnit _) n, totient_eight_eq,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [mod8CharWeight_def, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dirichletZetaN_odd_eq_mod8_sum {A : ℤ} (hA : 0 < A) {s₁ : ℂ} (s₂ : ℂ)
    (hper : ∀ n₁ n₂ : ℕ, n₁ ≡ n₂ [MOD 8] → corrCoeff n₁ A 1 s₁ = corrCoeff n₂ A 1 s₁)
    (hs₁ : 1 < s₁.re) (n : ℕ) (hn_pos : 0 < n) (hn_sq : Squarefree n) :
    (if Odd n then dirichletZetaN n A 1 s₁ / (n : ℂ) ^ s₂ else 0) =
      (riemannZeta s₁ / riemannZeta (2 * s₁)) *
        ∑ χ : DirichletCharacter ℂ 8,
          mod8CharWeight A χ s₁ *
            (χ n * (∑' k : { k : ℕ // Odd k },
              (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) /
                (n : ℂ) ^ s₂) := by
  by_cases hodd : Odd n
  · rw [ite_eq_left hodd, show dirichletZetaN n A 1 s₁ = dirichletZetaN (1 * n) A 1 s₁ by
        rw [one_mul],
      dirichletZetaN_eq_mul_LFunction hA one_ne_zero isCoprime_one_right
        (mul_pos one_pos hn_pos) (odd_one.mul hodd) (by rwa [one_mul]) hs₁,
      LFunction_kroneckerChar_mul_eq_tsum_odd (t := 1) (n := n) (B := 1)
        one_pos hn_pos one_ne_zero hs₁]
    simp only [Nat.cast_one, neg_one_mul, one_mul]
    set ks : ℂ := ∑' k : { k : ℕ // Odd k },
      (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁
    have hcorr := mod8_corrCoeff_indicator hper n
    rw [ite_eq_left hodd] at hcorr
    rw [hcorr]
    calc (riemannZeta s₁ / riemannZeta (2 * s₁)) *
          (∑ χ : DirichletCharacter ℂ 8, mod8CharWeight A χ s₁ * χ n) * ks / (n : ℂ) ^ s₂
        = (riemannZeta s₁ / riemannZeta (2 * s₁)) *
            ((∑ χ : DirichletCharacter ℂ 8, mod8CharWeight A χ s₁ * χ n) *
              (ks / (n : ℂ) ^ s₂)) := by ring
      _ = (riemannZeta s₁ / riemannZeta (2 * s₁)) *
            ∑ χ : DirichletCharacter ℂ 8,
              mod8CharWeight A χ s₁ * (χ n * ks / (n : ℂ) ^ s₂) := by
            congr 1
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun χ _ ↦ by ring
  · have hnu : ¬ IsUnit (n : ZMod 8) := fun hu ↦
      hodd ((coprime_eight_iff_odd n).mp ((ZMod.isUnit_iff_coprime n 8).mp hu))
    rw [ite_eq_right hodd, Finset.sum_eq_zero (fun χ _ ↦ by
      rw [MulChar.map_nonunit χ hnu, zero_mul, zero_div, mul_zero]), mul_zero]

private lemma mod8_swap_k_n (χ : DirichletCharacter ℂ 8) {s₁ s₂ : ℂ}
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    (∑' n : { n : ℕ // 0 < n ∧ Squarefree n },
        χ n.1 * (∑' k : { k : ℕ // Odd k },
          (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) /
            (n.1 : ℂ) ^ s₂) =
      (∑' k : { k : ℕ // Odd k }, oddKTerm χ k (s₁, s₂)) / zetaDenom (s₁, s₂) := by
  have h1 := summable_odd_rpow_local hs₁
  have h2 := (Real.summable_nat_rpow_inv.mpr hs₂).comp_injective
    (Subtype.val_injective :
      Function.Injective (Subtype.val : { n : ℕ // 0 < n ∧ Squarefree n } → ℕ))
  have hprod_sum : Summable (Function.uncurry fun (k : { k : ℕ // Odd k })
      (n : { n : ℕ // 0 < n ∧ Squarefree n }) ↦
        χ n.1 * ((jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) /
          (k.1 : ℂ) ^ s₁) / (n.1 : ℂ) ^ s₂) := by
    have hmul := h1.mul_of_nonneg h2 (fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k.1) _)
      fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n.1) _)
    refine (hmul.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_).of_norm
    dsimp only [Function.uncurry]
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos p.2.2.1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa only [one_mul] using mul_le_mul (χ.norm_le_one (p.2.1 : ZMod 8))
      (norm_jacobi_div_cpow_le p.1.2.pos s₁) (norm_nonneg _) zero_le_one
  have hinner : ∀ n : { n : ℕ // 0 < n ∧ Squarefree n },
      χ n.1 * (∑' k : { k : ℕ // Odd k },
        (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) /
          (n.1 : ℂ) ^ s₂ =
      ∑' k : { k : ℕ // Odd k }, χ n.1 * ((jacobiSym (-1) k.1 : ℂ) *
        (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) / (n.1 : ℂ) ^ s₂ :=
    fun _ ↦ by rw [← tsum_mul_left, ← tsum_div_const]
  have h2s₂_ne1 : 2 * s₂ ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  rw [tsum_congr hinner, Summable.tsum_comm hprod_sum, ← tsum_div_const]
  refine tsum_congr fun k ↦ ?_
  let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
  have hfac : ∀ n : { n : ℕ // 0 < n ∧ Squarefree n },
      χ n.1 * ((jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) /
        (k.1 : ℂ) ^ s₁) / (n.1 : ℂ) ^ s₂ =
      ((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) *
        (χ n.1 * (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (n.1 : ℂ) ^ s₂) := fun _ ↦ by ring
  rw [tsum_congr hfac, tsum_mul_left, tsum_squarefree_dirichletChar_mul_jacobiSym χ k.2 hs₂,
    twistChar_mod8_sq_LFunction χ k.2 h2s₂_ne1]
  rw [oddKTerm_def, zetaDenom_def, zetaDenom₂_def]
  dsimp only
  rw [mul_div_assoc, div_mul_eq_div_div_swap]

/-- Quotient factorization `zetaTilde A 1 s₁ s₂ = zetaNumer A (s₁, s₂) / zetaDenom (s₁, s₂)` on
`{ 1 < s₁.re ∧ 1 < s₂.re }` whenever `0 < A`, `Nat.Coprime n (2 * A.natAbs) ↔ Odd n`, and
`corrCoeff · A 1 s₁` is periodic modulo `8`. -/
theorem zetaTilde_eq_div_of_mod8_periodic {A : ℤ} (hA : 0 < A)
    (hcopA : ∀ n : ℕ, Nat.Coprime n (2 * A.natAbs) ↔ Odd n)
    {s₁ s₂ : ℂ} (hper : ∀ n₁ n₂ : ℕ, n₁ ≡ n₂ [MOD 8] → corrCoeff n₁ A 1 s₁ = corrCoeff n₂ A 1 s₁)
    (hs₁ : 1 < s₁.re) (hs₂ : 1 < s₂.re) :
    zetaTilde A 1 s₁ s₂ = zetaNumer A (s₁, s₂) / zetaDenom (s₁, s₂) := by
  have hsub_eq : zetaTilde A 1 s₁ s₂ =
      ∑' n : { n : ℕ // 0 < n ∧ Squarefree n },
        if Odd n.1 then dirichletZetaN n.1 A 1 s₁ / (n.1 : ℂ) ^ s₂ else 0 := by
    rw [zetaTilde_eq_tsum_dirichletZetaN hA isCoprime_one_right hs₁ hs₂]
    let e : { n : ℕ // 0 < n ∧ Squarefree n ∧ Nat.Coprime n (2 * A.natAbs) } ≃
        { x : { n : ℕ // 0 < n ∧ Squarefree n } //
          x ∈ ({ y : { n : ℕ // 0 < n ∧ Squarefree n } | Odd y.1 } : Set _) } :=
      { toFun := fun n ↦ ⟨⟨n.1, n.2.1, n.2.2.1⟩, (hcopA n.1).mp n.2.2.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, (hcopA x.1.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← tsum_subtype_eq_of_support_subset
      (s := { y : { n : ℕ // 0 < n ∧ Squarefree n } | Odd y.1 })
      (fun x hx ↦ by by_contra hnot; exact hx (ite_eq_right hnot)), ← e.tsum_eq]
    exact tsum_congr fun n ↦ by dsimp [e]; rw [ite_eq_left ((hcopA n.1).mp n.2.2.2)]
  rw [hsub_eq, tsum_congr fun n : { n : ℕ // 0 < n ∧ Squarefree n } ↦
    dirichletZetaN_odd_eq_mod8_sum hA s₂ hper hs₁ n.1 n.2.1 n.2.2, tsum_mul_left]
  have h1 := summable_odd_rpow_local hs₁
  have h2 := (Real.summable_nat_rpow_inv.mpr hs₂).comp_injective
    (Subtype.val_injective :
      Function.Injective (Subtype.val : { n : ℕ // 0 < n ∧ Squarefree n } → ℕ))
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ n : { n : ℕ // 0 < n ∧ Squarefree n },
      ‖∑' k : { k : ℕ // Odd k },
        (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁‖ ≤ C₁ :=
    ⟨∑' k : { k : ℕ // Odd k }, (k.1 : ℝ) ^ (-s₁.re), fun n ↦
      have hk := h1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k : { k : ℕ // Odd k } ↦
        norm_jacobi_div_cpow_le k.2.pos s₁
      (norm_tsum_le_tsum_norm hk).trans
        (hk.tsum_le_tsum (fun k ↦ norm_jacobi_div_cpow_le k.2.pos s₁) h1)⟩
  have hsum_chi : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 8)),
      Summable fun n : { n : ℕ // 0 < n ∧ Squarefree n } ↦
        mod8CharWeight A χ s₁ *
          (χ n.1 * (∑' k : { k : ℕ // Odd k },
            (jacobiSym (-1) k.1 : ℂ) * (jacobiSym (n.1 : ℤ) k.1 : ℂ) / (k.1 : ℂ) ^ s₁) /
              (n.1 : ℂ) ^ s₂) := fun χ _ ↦ by
    refine (((h2.mul_left C₁).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_).of_norm).mul_left (mod8CharWeight A χ s₁)
    rw [norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos n.2.1, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_
      (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa only [one_mul] using mul_le_mul (χ.norm_le_one (n.1 : ZMod 8)) (hC₁ n)
      (norm_nonneg _) zero_le_one
  rw [Summable.tsum_finsetSum hsum_chi, zetaNumer_def, mul_div_assoc]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [tsum_mul_left, mod8_swap_k_n χ hs₁ hs₂, mul_div_assoc]

/-- Open connected product strip `{ p : ℂ × ℂ | C₀ < p.1.re ∧ 0 < p.2.re ∧ 0 < p.2.im }`. -/
@[expose] def meroStripDomain (C₀ : ℝ) : Set (ℂ × ℂ) :=
  { p : ℂ × ℂ | C₀ < p.1.re ∧ 0 < p.2.re ∧ 0 < p.2.im }

/-- Definitional unfolding of `meroStripDomain`. -/
theorem meroStripDomain_def (C₀ : ℝ) :
    meroStripDomain C₀ = { p : ℂ × ℂ | C₀ < p.1.re ∧ 0 < p.2.re ∧ 0 < p.2.im } :=
  rfl

private lemma isOpen_meroStripDomain (C₀ : ℝ) : IsOpen (meroStripDomain C₀) := by
  rw [meroStripDomain_def]
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter <|
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))

private lemma convex_meroStripDomain (C₀ : ℝ) : Convex ℝ (meroStripDomain C₀) := by
  rw [meroStripDomain_def, convex_iff_forall_pos]
  rintro x ⟨hx1, hx2, hx3⟩ y ⟨hy1, hy2, hy3⟩ a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · change C₀ < (a • x.1 + b • y.1).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linarith [mul_lt_mul_of_pos_left hx1 ha, mul_lt_mul_of_pos_left hy1 hb,
      show a * C₀ + b * C₀ = C₀ by linear_combination C₀ * hab]
  · change 0 < (a • x.2 + b • y.2).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    positivity
  · change 0 < (a • x.2 + b • y.2).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    positivity

private lemma isConnected_meroStripDomain (C₀ : ℝ) : IsConnected (meroStripDomain C₀) :=
  (convex_meroStripDomain C₀).isConnected
    ⟨(((C₀ + 1 : ℝ) : ℂ), 2 + Complex.I), by simp [meroStripDomain_def]⟩

private lemma differentiableOn_zetaDenom₂ :
    DifferentiableOn ℂ zetaDenom₂ { s₂ : ℂ | 0 < s₂.im } := by
  have h1 : Differentiable ℂ (fun s₂ : ℂ ↦ 1 - (2 : ℂ) ^ (-2 * s₂)) :=
    (differentiable_const 1).sub
      (((differentiable_const (-2)).mul differentiable_id).const_cpow (Or.inl two_ne_zero))
  have h2 : DifferentiableOn ℂ (fun s₂ : ℂ ↦ riemannZeta (2 * s₂)) { s₂ : ℂ | 0 < s₂.im } := by
    intro s₂ hs₂
    have hne : 2 * s₂ ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [Complex.mul_im, Complex.im_ofNat, Complex.re_ofNat, zero_mul,
        Complex.one_im] at this
      linarith [show 0 < s₂.im from hs₂]
    exact ((differentiableAt_riemannZeta hne).comp s₂
      ((differentiableAt_const 2).mul differentiableAt_id)).differentiableWithinAt
  have heq : zetaDenom₂ = fun s₂ : ℂ ↦ (1 - (2 : ℂ) ^ (-2 * s₂)) * riemannZeta (2 * s₂) :=
    funext zetaDenom₂_def
  rw [heq]
  exact h1.differentiableOn.mul h2

/-- Joint complex analyticity of `zetaDenom` on `meroStripDomain C₀`. -/
theorem analyticOnNhd_zetaDenom (C₀ : ℝ) :
    AnalyticOnNhd ℂ zetaDenom (meroStripDomain C₀) := by
  let W : Set (ℂ × ℂ) := { p : ℂ × ℂ | 0 < p.2.im }
  have hW_open : IsOpen W :=
    isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd)
  have heq : zetaDenom = fun p : ℂ × ℂ ↦ zetaDenom₂ p.2 := funext zetaDenom_def
  have hdiff : DifferentiableOn ℂ zetaDenom W := by
    rw [heq]
    exact differentiableOn_zetaDenom₂.comp differentiable_snd.differentiableOn fun _ hp ↦ hp
  exact (hdiff.analyticOnNhd_of_finiteDimensional hW_open).mono fun _ hp ↦ by
    rw [meroStripDomain_def] at hp; exact hp.2.2

private lemma differentiableOn_oddKTerm (χ : DirichletCharacter ℂ 8) (k : { k : ℕ // Odd k })
    (C₀ : ℝ) : DifferentiableOn ℂ (oddKTerm χ k) (meroStripDomain C₀) := by
  let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
  have hk_ne : (k.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.2.pos.ne'
  have h1 : Differentiable ℂ (fun p : ℂ × ℂ ↦ (jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) := by
    have hfun : (fun p : ℂ × ℂ ↦ (jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) =
        fun p : ℂ × ℂ ↦ (jacobiSym (-1) k.1 : ℂ) * (k.1 : ℂ) ^ (-p.1) :=
      funext fun p ↦ by rw [Complex.cpow_neg, div_eq_mul_inv]
    rw [hfun]
    exact (differentiable_const _).mul
      (((differentiable_fst : Differentiable ℂ (Prod.fst : ℂ × ℂ → ℂ)).neg).const_cpow
        (Or.inl hk_ne))
  have hL : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ (twistChar χ k.1 k.2).LFunction p.2)
      (meroStripDomain C₀) := fun p hp ↦ by
    rw [meroStripDomain_def] at hp
    have hne1 : p.2 ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      rw [Complex.one_im] at this; linarith [hp.2.2]
    exact ((DirichletCharacter.differentiableAt_LFunction _ p.2
      (Or.inl hne1)).comp p differentiableAt_snd).differentiableWithinAt
  have hprod_diff : Differentiable ℂ
      (fun p : ℂ × ℂ ↦ ∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2))) := by
    classical
    have hgen : ∀ S : Finset ℕ,
        (∀ q ∈ S, Differentiable ℂ (fun p : ℂ × ℂ ↦ 1 - (q : ℂ) ^ (-2 * p.2))) →
        Differentiable ℂ (fun p : ℂ × ℂ ↦ ∏ q ∈ S, (1 - (q : ℂ) ^ (-2 * p.2))) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert q s hqs ih =>
        have hq := hS q (Finset.mem_insert_self q s)
        have hs := ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)
        simpa [Finset.prod_insert hqs] using hq.fun_mul hs
    refine hgen k.1.primeFactors fun q hq ↦ ?_
    have hq_ne : (q : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    exact (differentiable_const 1).sub
      (((differentiable_const (-2)).mul differentiable_snd).const_cpow (Or.inl hq_ne))
  have hprod_ne : ∀ p ∈ meroStripDomain C₀,
      (∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2))) ≠ 0 := fun p hp ↦ by
    rw [meroStripDomain_def] at hp
    rw [Finset.prod_ne_zero_iff]
    intro q hq h0
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hnorm : ‖(q : ℂ) ^ (-2 * p.2)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hq_prime.pos]
      have hre : (-2 * p.2).re = -2 * p.2.re := by simp
      rw [hre]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq_prime.one_lt)
        (by linarith [hp.2.1])
    rw [← sub_eq_zero.mp h0, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have heq : oddKTerm χ k = fun p : ℂ × ℂ ↦
      ((jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1) *
        ((twistChar χ k.1 k.2).LFunction p.2 *
          (∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2)))⁻¹) := by
    ext p
    simp only [oddKTerm_def, div_eq_mul_inv]
  rw [heq]
  exact h1.differentiableOn.fun_mul (hL.fun_mul (hprod_diff.differentiableOn.inv hprod_ne))

private lemma analyticOnNhd_oddKTsum (χ : DirichletCharacter ℂ 8) {C₀ : ℝ} (hC₀ : 4 ≤ C₀) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ ∑' k : { k : ℕ // Odd k }, oddKTerm χ k p)
      (meroStripDomain C₀) := by
  intro q₀ hq₀
  rw [meroStripDomain_def] at hq₀
  let r : ℝ := min ((q₀.1.re - 4) / 2) (min (q₀.2.re / 2) (q₀.2.im / 2))
  have hr_pos : 0 < r := by
    refine lt_min (by linarith [hq₀.1]) (lt_min (by linarith [hq₀.2.1]) (by linarith [hq₀.2.2]))
  have hr1 : r ≤ (q₀.1.re - 4) / 2 := min_le_left _ _
  have hr2 : r ≤ q₀.2.re / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ q₀.2.im / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let σ₁ : ℝ := q₀.1.re - r
  let δ₂ : ℝ := q₀.2.re - r
  let m₂ : ℝ := q₀.2.im - r
  have hσ₁ : 4 < σ₁ := by dsimp [σ₁]; linarith [hq₀.1]
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; linarith [hq₀.2.1]
  have hm₂ : 0 < m₂ := by dsimp [m₂]; linarith [hq₀.2.2]
  let V : Set (ℂ × ℂ) := Metric.ball q₀.1 r ×ˢ Metric.ball q₀.2 r
  have hV_open : IsOpen V := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hq₀V : q₀ ∈ V := ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩
  let K₂ : Set ℂ := Metric.closedBall q₀.2 r
  have hK₂_bounds : ∀ s₂ ∈ K₂, δ₂ ≤ s₂.re ∧ m₂ ≤ s₂.im := fun s₂ hs₂ ↦ by
    have hnorm : ‖s₂ - q₀.2‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hs₂; exact hs₂
    have hre : |s₂.re - q₀.2.re| ≤ r := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (s₂ - q₀.2)).trans hnorm
    have him : |s₂.im - q₀.2.im| ≤ r := by
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (s₂ - q₀.2)).trans hnorm
    exact ⟨by dsimp [δ₂]; linarith [(abs_le.mp hre).1],
      by dsimp [m₂]; linarith [(abs_le.mp him).1]⟩
  have hK₂_pos : K₂ ⊆ { s₂ : ℂ | 0 < s₂.re } :=
    fun s₂ hs₂ ↦ lt_of_lt_of_le hδ₂ (hK₂_bounds s₂ hs₂).1
  obtain ⟨C_K, hC_K_nn, hL_K⟩ :=
    exists_bound_sub_one_mul_LFunction_on_isCompact (isCompact_closedBall q₀.2 r) hK₂_pos
  let η_δ : ℝ := 1 - (2 : ℝ) ^ (-2 * δ₂)
  have hη_pos : 0 < η_δ :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  obtain ⟨A_ω, hA_ω_pos, hω_bd⟩ :=
    TauCeti.exists_pow_card_primeFactors_le_mul_rpow (C := max 1 η_δ⁻¹) (ε := 1 / 2)
      (le_max_left _ _) (by norm_num)
  let M_loc : ℝ := (C_K / m₂ * 64) * A_ω
  let u : { k : ℕ // Odd k } → ℝ := fun k ↦ M_loc * (k.1 : ℝ) ^ (5 / 2 - σ₁)
  have hu_sum : Summable u :=
    (summable_odd_rpow_local (σ := σ₁ - 5 / 2) (by linarith)).mul_left M_loc |>.congr
      fun k ↦ by dsimp [u]; congr 2; ring
  have hbd : ∀ (k : { k : ℕ // Odd k }) (p : ℂ × ℂ), p ∈ V → ‖oddKTerm χ k p‖ ≤ u k := by
    intro k p ⟨hp1, hp2⟩
    let _ : NeZero (8 * k.1) := ⟨mul_ne_zero (by decide) k.2.pos.ne'⟩
    have hp2K : p.2 ∈ K₂ := Metric.ball_subset_closedBall hp2
    obtain ⟨hre2, him2⟩ := hK₂_bounds p.2 hp2K
    have hp1_re : σ₁ ≤ p.1.re := by
      have hnorm : ‖p.1 - q₀.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp1
      have hre : |p.1.re - q₀.1.re| ≤ r := by
        simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (p.1 - q₀.1)).trans hnorm.le
      dsimp [σ₁]; linarith [(abs_le.mp hre).1]
    have hjac_bd : ‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1‖ ≤ (k.1 : ℝ) ^ (-σ₁) := by
      have h1 : ‖(jacobiSym (-1) k.1 : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy (-1) k.1 with h | h | h <;> simp [h]
      rw [norm_div, Complex.norm_natCast_cpow_of_pos k.2.pos, div_eq_mul_inv,
        ← Real.rpow_neg (Nat.cast_nonneg k.1)]
      calc ‖(jacobiSym (-1) k.1 : ℂ)‖ * (k.1 : ℝ) ^ (-p.1.re)
          ≤ 1 * (k.1 : ℝ) ^ (-p.1.re) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (k.1 : ℝ) ^ (-p.1.re) := one_mul _
        _ ≤ (k.1 : ℝ) ^ (-σ₁) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast k.2.pos) (by linarith)
    have hL_bd : ‖(twistChar χ k.1 k.2).LFunction p.2‖ ≤
        (C_K / m₂ * 64) * (k.1 : ℝ) ^ (2 : ℝ) := by
      have hm_le : m₂ ≤ ‖p.2 - 1‖ := by
        calc m₂ ≤ p.2.im := him2
          _ ≤ |p.2.im| := le_abs_self _
          _ = |(p.2 - 1).im| := by simp
          _ ≤ ‖p.2 - 1‖ := Complex.abs_im_le_norm _
      have hmul := hL_K (8 * k.1) (twistChar χ k.1 k.2) p.2 hp2K
      rw [norm_mul] at hmul
      have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast k.2.pos
      have hlog_le : 1 + Real.log ((8 * k.1 : ℕ) : ℝ) ≤ 8 * (k.1 : ℝ) := by
        have hpos : (0 : ℝ) < ((8 * k.1 : ℕ) : ℝ) := by
          exact_mod_cast (mul_pos (by norm_num) k.2.pos)
        have h := Real.log_le_sub_one_of_pos hpos
        push_cast at h ⊢
        linarith
      have hprod_k : ((8 * k.1 : ℕ) : ℝ) * (1 + Real.log ((8 * k.1 : ℕ) : ℝ)) ≤
          64 * (k.1 : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two, sq]
        have hcast : ((8 * k.1 : ℕ) : ℝ) = 8 * (k.1 : ℝ) := by push_cast; ring
        have hmul_k := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 8 * (k.1 : ℝ))
        rw [hcast] at hmul_k ⊢
        linarith
      have h1 : m₂ * ‖(twistChar χ k.1 k.2).LFunction p.2‖ ≤
          C_K * (64 * (k.1 : ℝ) ^ (2 : ℝ)) := by
        calc m₂ * ‖(twistChar χ k.1 k.2).LFunction p.2‖
            ≤ ‖p.2 - 1‖ * ‖(twistChar χ k.1 k.2).LFunction p.2‖ :=
              mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)
          _ ≤ C_K * ((8 * k.1 : ℕ) : ℝ) * (1 + Real.log ((8 * k.1 : ℕ) : ℝ)) := hmul
          _ = C_K * (((8 * k.1 : ℕ) : ℝ) * (1 + Real.log ((8 * k.1 : ℕ) : ℝ))) := by ring
          _ ≤ C_K * (64 * (k.1 : ℝ) ^ (2 : ℝ)) := mul_le_mul_of_nonneg_left hprod_k hC_K_nn
      have hdiv : ‖(twistChar χ k.1 k.2).LFunction p.2‖ ≤
          C_K * (64 * (k.1 : ℝ) ^ (2 : ℝ)) / m₂ :=
        (le_div_iff₀ hm₂).mpr (by linarith)
      exact hdiv.trans_eq (by ring)
    have hden_bd : ‖(∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2)))⁻¹‖ ≤
        A_ω * (k.1 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [norm_inv, norm_prod, ← Finset.prod_inv_distrib]
      have hfac_le : ∀ q ∈ k.1.primeFactors,
          ‖1 - (q : ℂ) ^ (-2 * p.2)‖⁻¹ ≤ max 1 η_δ⁻¹ := fun q hq ↦ by
        have hq_prime := Nat.prime_of_mem_primeFactors hq
        have hpow : ‖(q : ℂ) ^ (-2 * p.2)‖ ≤ (2 : ℝ) ^ (-2 * δ₂) := by
          rw [Complex.norm_natCast_cpow_of_pos hq_prime.pos]
          have hre : (-2 * p.2).re = -2 * p.2.re := by simp
          rw [hre]
          calc (q : ℝ) ^ (-2 * p.2.re)
              ≤ (q : ℝ) ^ (-2 * δ₂) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq_prime.one_le) (by linarith)
            _ ≤ (2 : ℝ) ^ (-2 * δ₂) := by
                rw [show -2 * δ₂ = -(2 * δ₂) by ring,
                  Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_neg zero_le_two]
                refine inv_anti₀ (by positivity) ?_
                exact Real.rpow_le_rpow zero_le_two (by exact_mod_cast hq_prime.two_le)
                  (by linarith)
        have hsub : η_δ ≤ ‖1 - (q : ℂ) ^ (-2 * p.2)‖ := by
          have htri := norm_sub_norm_le (1 : ℂ) ((q : ℂ) ^ (-2 * p.2))
          rw [norm_one] at htri
          dsimp [η_δ]; linarith
        exact (inv_anti₀ hη_pos hsub).trans (le_max_right _ _)
      calc ∏ q ∈ k.1.primeFactors, ‖1 - (q : ℂ) ^ (-2 * p.2)‖⁻¹
          ≤ ∏ _q ∈ k.1.primeFactors, max 1 η_δ⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hfac_le
        _ = (max 1 η_δ⁻¹) ^ k.1.primeFactors.card := Finset.prod_const _
        _ ≤ A_ω * (k.1 : ℝ) ^ (1 / 2 : ℝ) := hω_bd k.1 k.2.pos.ne'
    have hnorm_split : ‖oddKTerm χ k p‖ =
        ‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1‖ *
          (‖(twistChar χ k.1 k.2).LFunction p.2‖ *
            ‖(∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2)))⁻¹‖) := by
      rw [oddKTerm_def]
      dsimp only
      rw [norm_mul, div_eq_mul_inv (a := (twistChar χ k.1 k.2).LFunction p.2), norm_mul]
    rw [hnorm_split]
    have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast k.2.pos
    calc ‖(jacobiSym (-1) k.1 : ℂ) / (k.1 : ℂ) ^ p.1‖ *
          (‖(twistChar χ k.1 k.2).LFunction p.2‖ *
            ‖(∏ q ∈ k.1.primeFactors, (1 - (q : ℂ) ^ (-2 * p.2)))⁻¹‖)
        ≤ (k.1 : ℝ) ^ (-σ₁) *
            (((C_K / m₂ * 64) * (k.1 : ℝ) ^ (2 : ℝ)) * (A_ω * (k.1 : ℝ) ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul hjac_bd (mul_le_mul hL_bd hden_bd (norm_nonneg _) ?_)
            (by positivity) (by positivity)
          have : 0 ≤ C_K / m₂ * 64 := by positivity
          positivity
      _ = M_loc * ((k.1 : ℝ) ^ (-σ₁) * ((k.1 : ℝ) ^ (2 : ℝ) * (k.1 : ℝ) ^ (1 / 2 : ℝ))) := by
          dsimp [M_loc]; ring
      _ = u k := by
          dsimp [u]
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
          congr 2; ring
  have hV_sub : V ⊆ meroStripDomain 3 := fun p ⟨hp1, hp2⟩ ↦ by
    rw [meroStripDomain_def]
    obtain ⟨hre2, him2⟩ := hK₂_bounds p.2 (Metric.ball_subset_closedBall hp2)
    have hnorm : ‖p.1 - q₀.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp1
    have hre1 : |p.1.re - q₀.1.re| ≤ r := by
      simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (p.1 - q₀.1)).trans hnorm.le
    refine ⟨?_, lt_of_lt_of_le hδ₂ hre2, lt_of_lt_of_le hm₂ him2⟩
    have : σ₁ ≤ p.1.re := by dsimp [σ₁]; linarith [(abs_le.mp hre1).1]
    linarith
  have hunif : TendstoUniformlyOn
      (fun (s : Finset { k : ℕ // Odd k }) (p : ℂ × ℂ) ↦ ∑ k ∈ s, oddKTerm χ k p)
      (fun p : ℂ × ℂ ↦ ∑' k : { k : ℕ // Odd k }, oddKTerm χ k p) atTop V :=
    tendstoUniformlyOn_tsum hu_sum hbd
  have hdiff_fin : ∀ s : Finset { k : ℕ // Odd k },
      DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑ k ∈ s, oddKTerm χ k p) V := fun s ↦
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_oddKTerm χ k 3).mono hV_sub
  have hdiff := hunif.differentiableOn (Filter.Eventually.of_forall hdiff_fin) hV_open
  exact (hdiff.analyticOnNhd_of_finiteDimensional hV_open) q₀ hq₀V

/-- Joint complex analyticity of `zetaNumer A` on `meroStripDomain C₀` when `4 ≤ C₀`. -/
theorem analyticOnNhd_zetaNumer (A : ℤ) {C₀ : ℝ} (hC₀ : 4 ≤ C₀) :
    AnalyticOnNhd ℂ (zetaNumer A) (meroStripDomain C₀) := by
  have hζ1 : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ riemannZeta p.1 / riemannZeta (2 * p.1))
      (meroStripDomain C₀) := by
    let U₁ : Set ℂ := { s₁ : ℂ | 1 < s₁.re }
    have hU₁_open : IsOpen U₁ := isOpen_lt continuous_const Complex.continuous_re
    have hd1 : DifferentiableOn ℂ riemannZeta U₁ := fun s₁ hs₁ ↦ by
      have hne1 : s₁ ≠ 1 := fun h ↦ by
        have h1 : 1 < s₁.re := hs₁
        rw [h, Complex.one_re] at h1
        exact lt_irrefl 1 h1
      exact (differentiableAt_riemannZeta hne1).differentiableWithinAt
    have hd2 : DifferentiableOn ℂ (fun s₁ : ℂ ↦ riemannZeta (2 * s₁)) U₁ := fun s₁ hs₁ ↦ by
      have hne1 : 2 * s₁ ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [show 1 < s₁.re from hs₁]
      exact ((differentiableAt_riemannZeta hne1).comp s₁
        ((differentiableAt_const 2).mul differentiableAt_id)).differentiableWithinAt
    have hne0 : ∀ s₁ ∈ U₁, riemannZeta (2 * s₁) ≠ 0 := fun s₁ hs₁ ↦
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith [show 1 < s₁.re from hs₁])
    have han1 := (hd1.div hd2 hne0).analyticOnNhd hU₁_open
    exact fun p hp ↦ by
      rw [meroStripDomain_def] at hp
      exact (han1 p.1 (by linarith [hp.1] : 1 < p.1.re)).comp analyticAt_fst
  have hwt : ∀ χ : DirichletCharacter ℂ 8,
      AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦ mod8CharWeight A χ p.1) (meroStripDomain C₀) := fun χ ↦ by
    intro p hp
    rw [meroStripDomain_def] at hp
    have heq : (fun p : ℂ × ℂ ↦ mod8CharWeight A χ p.1) =
        fun p : ℂ × ℂ ↦ (4 : ℂ)⁻¹ * ∑ j : (ZMod 8)ˣ, (χ j.1)⁻¹ * corrCoeff j.1.val A 1 p.1 :=
      funext fun q ↦ mod8CharWeight_def A χ q.1
    rw [heq]
    refine analyticAt_const.mul ?_
    refine Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul ?_
    have hpos : (0 : ℝ) < p.1.re := by linarith [hp.1]
    exact (analyticOnNhd_corrCoeff j.1.val A 1 p.1 hpos).comp analyticAt_fst
  have heq : zetaNumer A = fun p : ℂ × ℂ ↦
      (riemannZeta p.1 / riemannZeta (2 * p.1)) *
        ∑ χ : DirichletCharacter ℂ 8,
          mod8CharWeight A χ p.1 * ∑' k : { k : ℕ // Odd k }, oddKTerm χ k p :=
    funext (zetaNumer_def A)
  rw [heq]
  intro p hp
  refine (hζ1 p hp).mul ?_
  exact Finset.analyticAt_fun_sum _ fun χ _ ↦
    (hwt χ p hp).mul (analyticOnNhd_oddKTsum χ hC₀ p hp)

/-! ### 4. Boundary-Polydisc Quotient Propagation Along `Re(s₂) = 0` -/

private lemma nonempty_open_ne_zero_of_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V W : Set E} {φ : E → ℂ}
    (hV_conn : IsConnected V) (hφ : AnalyticOnNhd ℂ φ V) (h_ne : ∃ w ∈ V, φ w ≠ 0)
    (hW_open : IsOpen W) (hW_ne : W.Nonempty) (hWV : W ⊆ V) :
    ∃ w ∈ W, φ w ≠ 0 := by
  by_contra! hzero
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hev : φ =ᶠ[𝓝 w₀] 0 := eventually_of_mem (hW_open.mem_nhds hw₀) hzero
  have hvan := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn.isPreconnected
    (hWV hw₀) hev
  obtain ⟨w, hwV, hφw⟩ := h_ne
  exact hφw (hvan hwV)

private lemma exists_three_ne_zero_on_open_connected {V : Set (ℂ × ℂ)}
    (hV_open : IsOpen V) (hV_conn : IsConnected V) {φ₁ φ₂ φ₃ : ℂ × ℂ → ℂ}
    (h1 : AnalyticOnNhd ℂ φ₁ V) (h2 : AnalyticOnNhd ℂ φ₂ V) (h3 : AnalyticOnNhd ℂ φ₃ V)
    (hne1 : ∃ w ∈ V, φ₁ w ≠ 0) (hne2 : ∃ w ∈ V, φ₂ w ≠ 0) (hne3 : ∃ w ∈ V, φ₃ w ≠ 0) :
    ∃ w ∈ V, φ₁ w ≠ 0 ∧ φ₂ w ≠ 0 ∧ φ₃ w ≠ 0 := by
  obtain ⟨w₁, hw₁V, hφ₁⟩ := hne1
  have hnhds₁ : {w ∈ V | φ₁ w ≠ 0} ∈ 𝓝 w₁ :=
    Filter.inter_mem (hV_open.mem_nhds hw₁V) ((h1 w₁ hw₁V).continuousAt.eventually_ne hφ₁)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds₁
  obtain ⟨w₂, hw₂B, hφ₂⟩ := nonempty_open_ne_zero_of_analyticOnNhd hV_conn h2 hne2
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr₁) (hball₁.trans fun _ h ↦ h.1)
  have hw₂V : w₂ ∈ V := (hball₁ hw₂B).1
  have hnhds₂ : {w ∈ Metric.ball w₁ r₁ | φ₂ w ≠ 0} ∈ 𝓝 w₂ :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hw₂B)
      ((h2 w₂ hw₂V).continuousAt.eventually_ne hφ₂)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp hnhds₂
  obtain ⟨w₃, hw₃B, hφ₃⟩ := nonempty_open_ne_zero_of_analyticOnNhd hV_conn h3 hne3
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hr₂)
    (hball₂.trans fun _ h ↦ (hball₁ h.1).1)
  have hw₃_1 := hball₁ (hball₂ hw₃B).1
  exact ⟨w₃, hw₃_1.1, hw₃_1.2, (hball₂ hw₃B).2, hφ₃⟩

private lemma cross_mul_eq_on_meroStripDomain {f G H : ℂ × ℂ → ℂ} {C₀ : ℝ}
    (hf : IsMeromorphicOn f Set.univ)
    (hG : AnalyticOnNhd ℂ G (meroStripDomain C₀))
    (hH : AnalyticOnNhd ℂ H (meroStripDomain C₀))
    (hH_pos : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → H p ≠ 0)
    (heq_far : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → f p = G p / H p) :
    ∀ z ∈ meroStripDomain C₀, ∃ W, IsOpen W ∧ IsConnected W ∧ z ∈ W ∧ W ⊆ meroStripDomain C₀ ∧
      ∃ g h : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ g W ∧ AnalyticOnNhd ℂ h W ∧ (∃ w ∈ W, h w ≠ 0) ∧
        (∀ w ∈ W, h w ≠ 0 → f w = g w / h w) ∧ (∀ w ∈ W, g w * H w = G w * h w) := by
  let U := meroStripDomain C₀
  have hU_open := isOpen_meroStripDomain C₀
  have hU_conn := isConnected_meroStripDomain C₀
  have hfU := hf.mono hU_open (subset_univ U)
  let w_base : ℂ × ℂ := (((C₀ + 1 : ℝ) : ℂ), 2 + Complex.I)
  have hw_base_U : w_base ∈ U := by simp [U, w_base, meroStripDomain_def]
  have hw_base_re : 1 < w_base.2.re := by simp [w_base]
  have hH_ne : ∃ w ∈ U, H w ≠ 0 := ⟨w_base, hw_base_U, hH_pos w_base hw_base_U hw_base_re⟩
  let GoodPt : Set (ℂ × ℂ) := { z ∈ U | ∃ W, IsOpen W ∧ IsConnected W ∧ z ∈ W ∧ W ⊆ U ∧
    ∃ g h : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ g W ∧ AnalyticOnNhd ℂ h W ∧ (∃ w ∈ W, h w ≠ 0) ∧
      (∀ w ∈ W, h w ≠ 0 → f w = g w / h w) ∧ (∀ w ∈ W, g w * H w = G w * h w) }
  have hGood_open : IsOpen GoodPt := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨_, W, hW_open, hW_conn, hzW, hWU, g, h, hg, hh, hh_ne, heq, hcross⟩
    exact ⟨W, fun y hyW ↦ ⟨hWU hyW, W, hW_open, hW_conn, hyW, hWU, g, h, hg, hh, hh_ne, heq,
      hcross⟩, hW_open, hzW⟩
  have hBad_open : IsOpen (U \ GoodPt) := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzU, hzBad⟩
    obtain ⟨V, hV_open, hV_conn, hzV, hVU, g, h, hg, hh, hh_ne, heq⟩ := hfU z hzU
    refine ⟨V, fun y hyV ↦ ⟨hVU hyV, fun hyGood ↦ hzBad ?_⟩, hV_open, hzV⟩
    obtain ⟨_, W, hW_open, hW_conn, hyW, hWU, g₁, h₁, hg₁, hh₁, hh₁_ne, heq₁, hcross₁⟩ := hyGood
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV_open.inter hW_open) y ⟨hyV, hyW⟩
    let B := Metric.ball y r
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hB_ne : B.Nonempty := Metric.nonempty_ball.mpr hr
    have hB_conn : IsConnected B := (convex_ball y r).isConnected hB_ne
    have hBV : B ⊆ V := hball.trans inter_subset_left
    have hBW : B ⊆ W := hball.trans inter_subset_right
    obtain ⟨w₀, hw₀B, hh₀, hh₁₀, _⟩ := exists_three_ne_zero_on_open_connected hB_open hB_conn
      (hh.mono hBV) (hh₁.mono hBW) (hH.mono (hBV.trans hVU))
      (nonempty_open_ne_zero_of_analyticOnNhd hV_conn hh hh_ne hB_open hB_ne hBV)
      (nonempty_open_ne_zero_of_analyticOnNhd hW_conn hh₁ hh₁_ne hB_open hB_ne hBW)
      (nonempty_open_ne_zero_of_analyticOnNhd hU_conn hH hH_ne hB_open hB_ne (hBV.trans hVU))
    have hev : (fun w ↦ g w * H w) =ᶠ[𝓝 w₀] (fun w ↦ G w * h w) := by
      filter_upwards [hB_open.mem_nhds hw₀B, (hh w₀ (hBV hw₀B)).continuousAt.eventually_ne hh₀,
        (hh₁ w₀ (hBW hw₀B)).continuousAt.eventually_ne hh₁₀] with w hwB hhw hh₁w
      have hdiv : g w / h w = g₁ w / h₁ w :=
        (heq w (hBV hwB) hhw).symm.trans (heq₁ w (hBW hwB) hh₁w)
      have hgh₁ : g w * h₁ w = g₁ w * h w := by field_simp [hhw, hh₁w] at hdiv ⊢; exact hdiv
      exact mul_right_cancel₀ hh₁w (by linear_combination H w * hgh₁ + h w * hcross₁ w (hBW hwB))
    exact ⟨hzU, V, hV_open, hV_conn, hzV, hVU, g, h, hg, hh, hh_ne, heq, fun w hwV ↦
      (hg.mul (hH.mono hVU)).eqOn_of_preconnected_of_eventuallyEq ((hG.mono hVU).mul hh)
        hV_conn.isPreconnected (hBV hw₀B) hev hwV⟩
  have hw_base_Good : w_base ∈ GoodPt := by
    obtain ⟨V, hV_open, hV_conn, hwV, hVU, g, h, hg, hh, hh_ne, heq⟩ := hfU w_base hw_base_U
    have hfar_open : IsOpen { p : ℂ × ℂ | 1 < p.2.re } :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp (hV_open.inter hfar_open) w_base ⟨hwV, hw_base_re⟩
    let B := Metric.ball w_base r
    have hBV : B ⊆ V := hball.trans inter_subset_left
    obtain ⟨w₀, hw₀B, hh₀⟩ := nonempty_open_ne_zero_of_analyticOnNhd hV_conn hh hh_ne
      Metric.isOpen_ball (Metric.nonempty_ball.mpr hr) hBV
    have hev : (fun w ↦ g w * H w) =ᶠ[𝓝 w₀] (fun w ↦ G w * h w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀B,
        (hh w₀ (hBV hw₀B)).continuousAt.eventually_ne hh₀] with w hwB hhw
      have hw1 : 1 < w.2.re := (hball hwB).2
      have hHw : H w ≠ 0 := hH_pos w (hVU (hBV hwB)) hw1
      have hdiv : g w / h w = G w / H w :=
        (heq w (hBV hwB) hhw).symm.trans (heq_far w (hVU (hBV hwB)) hw1)
      field_simp [hhw, hHw] at hdiv ⊢
      exact hdiv
    exact ⟨hw_base_U, V, hV_open, hV_conn, hwV, hVU, g, h, hg, hh, hh_ne, heq, fun w hwV ↦
      (hg.mul (hH.mono hVU)).eqOn_of_preconnected_of_eventuallyEq ((hG.mono hVU).mul hh)
        hV_conn.isPreconnected (hBV hw₀B) hev hwV⟩
  intro z hzU
  by_contra hz_not
  have hzBad : z ∈ U \ GoodPt := ⟨hzU, fun h ↦ hz_not h.2⟩
  obtain ⟨y, _, hyG, _, hyNG⟩ := hU_conn.isPreconnected GoodPt (U \ GoodPt) hGood_open hBad_open
    (fun x hx ↦ by
      by_cases h : x ∈ GoodPt
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩)
    ⟨w_base, hw_base_U, hw_base_Good⟩ ⟨z, hzU, hzBad⟩
  exact hyNG hyG

private noncomputable def bdrySliceDeriv₂ (φ : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ φ p ((0 : ℂ), (1 : ℂ))

private lemma analyticOnNhd_bdrySliceDeriv₂ {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) :
    AnalyticOnNhd ℂ (bdrySliceDeriv₂ φ) V :=
  (ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ), (1 : ℂ))).comp_analyticOnNhd
    (hφ.fderiv_of_isOpen hV)

private lemma analyticOnNhd_bdrySliceDeriv₂_iterate {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) (k : ℕ) :
    AnalyticOnNhd ℂ (bdrySliceDeriv₂^[k] φ) V := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    simpa only [Function.iterate_succ', Function.comp_apply] using
      analyticOnNhd_bdrySliceDeriv₂ hV ih

private lemma deriv_bdrySlice_eq {V : Set (ℂ × ℂ)}
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) {s₁ w : ℂ} (hmem : (s₁, w) ∈ V) :
    deriv (fun u : ℂ ↦ φ (s₁, u)) w = bdrySliceDeriv₂ φ (s₁, w) := by
  have hfd : HasFDerivAt φ (fderiv ℂ φ (s₁, w)) (s₁, w) :=
    (hφ (s₁, w) hmem).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun u : ℂ ↦ (s₁, u)) ((0 : ℂ), (1 : ℂ)) w :=
    (hasDerivAt_const w s₁).prodMk (hasDerivAt_id w)
  exact (hfd.comp_hasDerivAt w hline).deriv

private lemma iteratedDeriv_bdrySlice_eq {V : Set (ℂ × ℂ)} (hV : IsOpen V)
    {φ : ℂ × ℂ → ℂ} (hφ : AnalyticOnNhd ℂ φ V) (k : ℕ) {s₁ w : ℂ} (hmem : (s₁, w) ∈ V) :
    iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) w = (bdrySliceDeriv₂^[k] φ) (s₁, w) := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hcont : Continuous (fun u : ℂ ↦ (s₁, u)) := continuous_const.prodMk continuous_id
    have hev : iteratedDeriv k (fun u : ℂ ↦ φ (s₁, u)) =ᶠ[𝓝 w]
        fun u : ℂ ↦ (bdrySliceDeriv₂^[k] φ) (s₁, u) :=
      Filter.eventuallyEq_of_mem ((hV.preimage hcont).mem_nhds hmem) fun u hu ↦ ih hu
    rw [hev.deriv_eq,
      deriv_bdrySlice_eq (analyticOnNhd_bdrySliceDeriv₂_iterate hV hφ k) hmem,
      Function.iterate_succ_apply']

private lemma local_polydisc_finite_exceptions {f G H : ℂ × ℂ → ℂ} {C₀ : ℝ}
    (hf : IsMeromorphicOn f Set.univ)
    (hG : AnalyticOnNhd ℂ G (meroStripDomain C₀))
    (hH : AnalyticOnNhd ℂ H (meroStripDomain C₀))
    (hH_pos : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → H p ≠ 0)
    (heq_far : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → f p = G p / H p)
    {z₀ : ℂ} (hz₀_re : z₀.re = 0) (hz₀_im : 0 < z₀.im)
    (hH_bdry : ∀ s₁ : ℝ, C₀ < s₁ →
      ContinuousAt (fun σ : ℝ ↦ H (↑s₁, z₀ + ↑σ)) 0 ∧ H (↑s₁, z₀) ≠ 0)
    {x : ℝ} (hx : C₀ < x) :
    ∃ r > 0, ∃ F : Set ℝ, F.Finite ∧
      ∀ s₁ ∈ Set.Ioo (x - r / 2) (x + r / 2), s₁ ∉ F →
        ∀ᶠ σ : ℝ in 𝓝[>] 0, f (↑s₁, z₀ + ↑σ) = G (↑s₁, z₀ + ↑σ) / H (↑s₁, z₀ + ↑σ) := by
  obtain ⟨V₀, hV₀_open, hV₀_conn, hxV₀, _, g, h, hg₀, hh₀, hh₀_ne, heq₀⟩ :=
    hf ((x : ℂ), z₀) (mem_univ _)
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hV₀_open ((x : ℂ), z₀) hxV₀
  let r : ℝ := min (r₀ / 2) (min ((x - C₀) / 2) (z₀.im / 2))
  have hr : 0 < r :=
    lt_min (half_pos hr₀) (lt_min (half_pos (sub_pos.mpr hx)) (half_pos hz₀_im))
  have hr_r₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hr_C₀ : r < x - C₀ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
      (half_lt_self (sub_pos.mpr hx))
  have hr_im : r < z₀.im :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hz₀_im)
  let B₁ := Metric.ball (x : ℂ) r
  let B₂ := Metric.ball z₀ r
  let P := B₁ ×ˢ B₂
  have hPV₀ : P ⊆ V₀ := fun p ⟨hp1, hp2⟩ ↦ hball₀ <| by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (hp1.trans hr_r₀) (hp2.trans hr_r₀)
  have hP_open : IsOpen P := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hP_ne : P.Nonempty := (Metric.nonempty_ball.mpr hr).prod (Metric.nonempty_ball.mpr hr)
  have hg : AnalyticOnNhd ℂ g P := hg₀.mono hPV₀
  have hh : AnalyticOnNhd ℂ h P := hh₀.mono hPV₀
  have hh_ne : ∃ w ∈ P, h w ≠ 0 :=
    nonempty_open_ne_zero_of_analyticOnNhd hV₀_conn hh₀ hh₀_ne hP_open hP_ne hPV₀
  let Wpos := B₂ ∩ { w : ℂ | 0 < w.re }
  let Ppos := B₁ ×ˢ Wpos
  have hPpos_open : IsOpen Ppos := Metric.isOpen_ball.prod
    (Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re))
  have hPpos_sub_P : Ppos ⊆ P := prod_mono Subset.rfl inter_subset_left
  have hPpos_sub_U : Ppos ⊆ meroStripDomain C₀ := fun p ⟨hp1, hp2B, hp2_re⟩ ↦ by
    rw [meroStripDomain_def]
    have h1 : ‖p.1 - (x : ℂ)‖ < r := by simpa [B₁, Metric.mem_ball, dist_eq_norm] using hp1
    have hre1 : |p.1.re - x| ≤ r := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using
        (Complex.abs_re_le_norm (p.1 - (x : ℂ))).trans h1.le
    have h2 : ‖p.2 - z₀‖ < r := by simpa [B₂, Metric.mem_ball, dist_eq_norm] using hp2B
    have him2 : |p.2.im - z₀.im| ≤ r := by
      simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (p.2 - z₀)).trans h2.le
    exact ⟨by linarith [(abs_le.mp hre1).1], hp2_re, by linarith [(abs_le.mp him2).1]⟩
  let p1 : ℂ × ℂ := ((x : ℂ), z₀ + ((r / 2 : ℝ) : ℂ))
  have hp1_Ppos : p1 ∈ Ppos := by
    refine ⟨Metric.mem_ball_self hr, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z₀ + ((r / 2 : ℝ) : ℂ) - z₀ = ((r / 2 : ℝ) : ℂ) by
        ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · dsimp [p1]; simp [hz₀_re, half_pos hr]
  have hPpos_conn : IsConnected Ppos := by
    have hconv_half : Convex ℝ { w : ℂ | 0 < w.re } := by
      rw [convex_iff_forall_pos]
      intro u hu v hv a b ha hb _
      change 0 < (a • u + b • v).re
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have : 0 < u.re := hu
      have : 0 < v.re := hv
      positivity
    exact ((convex_ball (x : ℂ) r).prod ((convex_ball z₀ r).inter hconv_half)).isConnected
      ⟨p1, hp1_Ppos⟩
  have hcross_Ppos : ∀ w ∈ Ppos, g w * H w = G w * h w := by
    obtain ⟨W₁, hW₁_open, hW₁_conn, hp₁W₁, _, g₁, h₁, _, hh₁, hh₁_ne, heq₁, hcr₁⟩ :=
      cross_mul_eq_on_meroStripDomain hf hG hH hH_pos heq_far p1 (hPpos_sub_U hp1_Ppos)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hPpos_open.inter hW₁_open) p1 ⟨hp1_Ppos, hp₁W₁⟩
    let B := Metric.ball p1 ρ
    have hBPpos : B ⊆ Ppos := hball.trans inter_subset_left
    have hBW₁ : B ⊆ W₁ := hball.trans inter_subset_right
    have hP_conn := ((convex_ball (x : ℂ) r).prod (convex_ball z₀ r)).isConnected hP_ne
    have hw_base_re : 1 < (((C₀ + 1 : ℝ) : ℂ), 2 + Complex.I).2.re := by simp
    have hH_ne_U : ∃ w ∈ meroStripDomain C₀, H w ≠ 0 :=
      ⟨(((C₀ + 1 : ℝ) : ℂ), 2 + Complex.I), by simp [meroStripDomain_def],
        hH_pos _ (by simp [meroStripDomain_def]) hw_base_re⟩
    obtain ⟨w₀, hw₀B, hh_w₀, hh₁_w₀, _⟩ := exists_three_ne_zero_on_open_connected
      Metric.isOpen_ball ((convex_ball p1 ρ).isConnected (Metric.nonempty_ball.mpr hρ))
      (hh.mono (hBPpos.trans hPpos_sub_P)) (hh₁.mono hBW₁) (hH.mono (hBPpos.trans hPpos_sub_U))
      (nonempty_open_ne_zero_of_analyticOnNhd hP_conn hh hh_ne Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hρ) (hBPpos.trans hPpos_sub_P))
      (nonempty_open_ne_zero_of_analyticOnNhd hW₁_conn hh₁ hh₁_ne Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hρ) hBW₁)
      (nonempty_open_ne_zero_of_analyticOnNhd (isConnected_meroStripDomain C₀) hH hH_ne_U
        Metric.isOpen_ball (Metric.nonempty_ball.mpr hρ) (hBPpos.trans hPpos_sub_U))
    have hev : (fun w ↦ g w * H w) =ᶠ[𝓝 w₀] (fun w ↦ G w * h w) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw₀B,
        (hh w₀ (hPpos_sub_P (hBPpos hw₀B))).continuousAt.eventually_ne hh_w₀,
        (hh₁ w₀ (hBW₁ hw₀B)).continuousAt.eventually_ne hh₁_w₀] with w hwB hhw hh₁w
      have hdiv : g w / h w = g₁ w / h₁ w :=
        (heq₀ w (hPV₀ (hPpos_sub_P (hBPpos hwB))) hhw).symm.trans (heq₁ w (hBW₁ hwB) hh₁w)
      have hgh₁ : g w * h₁ w = g₁ w * h w := by field_simp [hhw, hh₁w] at hdiv ⊢; exact hdiv
      exact mul_right_cancel₀ hh₁w (by linear_combination H w * hgh₁ + h w * hcr₁ w (hBW₁ hwB))
    exact fun w hw ↦
      ((hg.mono hPpos_sub_P).mul (hH.mono hPpos_sub_U)).eqOn_of_preconnected_of_eventuallyEq
        ((hG.mono hPpos_sub_U).mul (hh.mono hPpos_sub_P)) hPpos_conn.isPreconnected
        (hBPpos hw₀B) hev hw
  have hex_b : ∃ b : ℕ, ∃ u₀ ∈ B₁, iteratedDeriv b (fun w : ℂ ↦ h (u₀, w)) z₀ ≠ 0 := by
    by_contra! hzero
    obtain ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, hval⟩ := hh_ne
    have hψ : AnalyticOnNhd ℂ (fun w : ℂ ↦ h (u₁, w)) B₂ := fun w hw ↦
      (hh (u₁, w) ⟨hu₁, hw⟩).comp (analyticAt_const.prod analyticAt_id)
    have htop : analyticOrderAt (fun w : ℂ ↦ h (u₁, w)) z₀ = ⊤ := by
      by_contra hne
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun w : ℂ ↦ h (u₁, w)) z₀ :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
          (hψ z₀ (Metric.mem_ball_self hr))).mpr fun i _ ↦ hzero i u₁ hu₁
      rw [← hn] at hle
      exact (Nat.not_succ_le_self n) (by exact_mod_cast hle)
    rw [analyticOrderAt_eq_top] at htop
    exact hval (hψ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      ((convex_ball z₀ r).isConnected (Metric.nonempty_ball.mpr hr)).isPreconnected
      (Metric.mem_ball_self hr) htop hw₁)
  obtain ⟨b, u₀, hu₀B₁, hbu₀⟩ := hex_b
  let c : ℂ → ℂ := fun u ↦ (bdrySliceDeriv₂^[b] h) (u, z₀)
  have hc_an : AnalyticOnNhd ℂ c B₁ := fun u hu ↦
    AnalyticAt.comp (g := bdrySliceDeriv₂^[b] h) (f := fun x : ℂ ↦ (x, z₀))
      (analyticOnNhd_bdrySliceDeriv₂_iterate hP_open hh b (u, z₀)
        ⟨hu, Metric.mem_ball_self hr⟩) (analyticAt_id.prod analyticAt_const)
  have hcu₀ : c u₀ ≠ 0 := by
    dsimp only [c]
    rwa [← iteratedDeriv_bdrySlice_eq hP_open hh b ⟨hu₀B₁, Metric.mem_ball_self hr⟩]
  have hIcc_sub : (↑· : ℝ → ℂ) '' Set.Icc (x - r / 2) (x + r / 2) ⊆ B₁ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK_fin : { z ∈ (↑· : ℝ → ℂ) '' Set.Icc (x - r / 2) (x + r / 2) | c z = 0 }.Finite :=
    hc_an.finite_setOf_mem_and_eq_zero_of_isCompact
      ((convex_ball (x : ℂ) r).isConnected (Metric.nonempty_ball.mpr hr)).isPreconnected
      hu₀B₁ hcu₀ (isCompact_Icc.image Complex.continuous_ofReal) hIcc_sub
  let F : Set ℝ := { s₁ ∈ Set.Icc (x - r / 2) (x + r / 2) | c (s₁ : ℂ) = 0 }
  have hF_fin : F.Finite := by
    refine (hK_fin.subset ?_).of_finite_image Complex.ofReal_injective.injOn
    rintro _ ⟨s₁, hs₁, rfl⟩
    exact ⟨⟨s₁, hs₁.1, rfl⟩, hs₁.2⟩
  refine ⟨r, hr, F, hF_fin, fun s₁ hs₁ hs₁F ↦ ?_⟩
  have hs₁_B₁ : (s₁ : ℂ) ∈ B₁ := hIcc_sub ⟨s₁, Ioo_subset_Icc_self hs₁, rfl⟩
  have hcs₁ : c (s₁ : ℂ) ≠ 0 := fun h0 ↦ hs₁F ⟨Ioo_subset_Icc_self hs₁, h0⟩
  have hder_ne : iteratedDeriv b (fun w : ℂ ↦ h (↑s₁, w)) z₀ ≠ 0 := by
    have h_eq := iteratedDeriv_bdrySlice_eq hP_open hh b
      (s₁ := (s₁ : ℂ)) ⟨hs₁_B₁, Metric.mem_ball_self hr⟩
    rwa [h_eq]
  have hψ_at : AnalyticAt ℂ (fun w : ℂ ↦ h (↑s₁, w)) z₀ :=
    (hh (↑s₁, z₀) ⟨hs₁_B₁, Metric.mem_ball_self hr⟩).comp (analyticAt_const.prod analyticAt_id)
  have hnot_zero : ¬ ((fun w : ℂ ↦ h (↑s₁, w)) =ᶠ[𝓝 z₀] 0) := fun hev0 ↦
    hder_ne (by rw [hev0.iteratedDeriv_eq b]; simp)
  have hev_w : ∀ᶠ w : ℂ in 𝓝[≠] z₀, h (↑s₁, w) ≠ 0 :=
    hψ_at.eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_zero
  have htend_z₀ : Tendsto (fun σ : ℝ ↦ z₀ + (σ : ℂ)) (𝓝[>] 0) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun σ hσ ↦ ?_⟩
    · exact ((tendsto_const_nhds.add
        (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
    · intro heq
      have hpos : (0 : ℝ) < σ := hσ
      have heq' : z₀ + (σ : ℂ) = z₀ := Set.mem_singleton_iff.mp heq
      exact hpos.ne' (Complex.ofReal_eq_zero.mp (by linear_combination heq'))
  have hev_h : ∀ᶠ σ : ℝ in 𝓝[>] 0, h (↑s₁, z₀ + ↑σ) ≠ 0 := htend_z₀.eventually hev_w
  obtain ⟨hH_cont, hH_z₀⟩ := hH_bdry s₁ (by linarith [hs₁.1])
  have hev_H : ∀ᶠ σ : ℝ in 𝓝[>] 0, H (↑s₁, z₀ + ↑σ) ≠ 0 :=
    (hH_cont.eventually_ne (by simpa using hH_z₀)).filter_mono nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hr, hev_h, hev_H] with σ hσ hhs hHs
  have hp_Ppos : ((s₁ : ℂ), z₀ + (σ : ℂ)) ∈ Ppos := by
    refine ⟨hs₁_B₁, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show z₀ + (σ : ℂ) - z₀ = (σ : ℂ) by ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ.1]
      exact hσ.2
    · simp [hz₀_re, hσ.1]
  have hcr := hcross_Ppos ((s₁ : ℂ), z₀ + (σ : ℂ)) hp_Ppos
  rw [heq₀ _ (hPV₀ (hPpos_sub_P hp_Ppos)) hhs]
  field_simp [hhs, hHs]
  exact hcr.trans (mul_comm _ _)

/-- Boundary-polydisc quotient propagation: if `f` is globally meromorphic on `ℂ × ℂ` and agrees
with `G / H` on `{ p ∈ meroStripDomain C₀ | 1 < p.2.re }`, then for any boundary point
`z₀` on `Re(z₀) = 0, Im(z₀) > 0` where `H` is continuous and nonzero, `f (s₁, z₀ + σ)` agrees
eventually as `σ → 0⁺` with `G (s₁, z₀ + σ) / H (s₁, z₀ + σ)` for all `s₁ > C₀ + 1` outside
a countable set `E`. -/
theorem eventually_eq_div_on_boundary_outside_countable {f G H : ℂ × ℂ → ℂ} {C₀ : ℝ}
    (hf : IsMeromorphicOn f Set.univ)
    (hG : AnalyticOnNhd ℂ G (meroStripDomain C₀))
    (hH : AnalyticOnNhd ℂ H (meroStripDomain C₀))
    (hH_pos : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → H p ≠ 0)
    (heq_far : ∀ p ∈ meroStripDomain C₀, 1 < p.2.re → f p = G p / H p)
    {z₀ : ℂ} (hz₀_re : z₀.re = 0) (hz₀_im : 0 < z₀.im)
    (hH_bdry : ∀ s₁ : ℝ, C₀ < s₁ →
      ContinuousAt (fun σ : ℝ ↦ H (↑s₁, z₀ + ↑σ)) 0 ∧ H (↑s₁, z₀) ≠ 0) :
    ∃ E : Set ℝ, E.Countable ∧
      ∀ s₁ : ℝ, C₀ + 1 < s₁ → s₁ ∉ E →
        ∀ᶠ σ : ℝ in 𝓝[>] 0, f (↑s₁, z₀ + ↑σ) = G (↑s₁, z₀ + ↑σ) / H (↑s₁, z₀ + ↑σ) := by
  classical
  let Ix := { x : ℝ // C₀ < x }
  have hloc := fun x : Ix ↦
    local_polydisc_finite_exceptions hf hG hH hH_pos heq_far hz₀_re hz₀_im hH_bdry x.2
  let rx : Ix → ℝ := fun x ↦ (hloc x).choose
  let Fx : Ix → Set ℝ := fun x ↦ (hloc x).choose_spec.2.choose
  have hrx : ∀ x : Ix, 0 < rx x := fun x ↦ (hloc x).choose_spec.1
  have hFx_fin : ∀ x : Ix, (Fx x).Finite := fun x ↦ (hloc x).choose_spec.2.choose_spec.1
  have hFx_eq : ∀ (x : Ix) (s₁ : ℝ), s₁ ∈ Set.Ioo (x.1 - rx x / 2) (x.1 + rx x / 2) →
      s₁ ∉ Fx x → ∀ᶠ σ : ℝ in 𝓝[>] 0,
        f (↑s₁, z₀ + ↑σ) = G (↑s₁, z₀ + ↑σ) / H (↑s₁, z₀ + ↑σ) :=
    fun x ↦ (hloc x).choose_spec.2.choose_spec.2
  have hcov_n : ∀ n : ℕ, ∃ E_n : Set ℝ, E_n.Finite ∧
      ∀ s₁ ∈ Set.Icc (C₀ + 1 + n) (C₀ + 2 + n), s₁ ∉ E_n →
        ∀ᶠ σ : ℝ in 𝓝[>] 0, f (↑s₁, z₀ + ↑σ) = G (↑s₁, z₀ + ↑σ) / H (↑s₁, z₀ + ↑σ) := fun n ↦ by
    let K_n := Set.Icc (C₀ + 1 + (n : ℝ)) (C₀ + 2 + (n : ℝ))
    let U_x : ℝ → Set ℝ := fun x ↦
      if hx : C₀ < x then Set.Ioo (x - rx ⟨x, hx⟩ / 2) (x + rx ⟨x, hx⟩ / 2) else Set.univ
    have hnhds : ∀ x ∈ K_n, U_x x ∈ 𝓝 x := fun x hxK ↦ by
      have hxC : C₀ < x := by linarith [hxK.1, Nat.cast_nonneg (α := ℝ) n]
      simp only [U_x, dite_eq_left hxC]
      exact Ioo_mem_nhds (by linarith [hrx ⟨x, hxC⟩]) (by linarith [hrx ⟨x, hxC⟩])
    obtain ⟨t, htK, hsub⟩ := isCompact_Icc.elim_nhds_subcover U_x hnhds
    let E_n : Set ℝ := ⋃ x ∈ t, if hx : C₀ < x then Fx ⟨x, hx⟩ else ∅
    have hE_fin : E_n.Finite := t.finite_toSet.biUnion fun x _ ↦ by
      by_cases hx : C₀ < x
      · simpa [hx] using hFx_fin ⟨x, hx⟩
      · simp [hx]
    refine ⟨E_n, hE_fin, fun s₁ hs₁K hs₁E ↦ ?_⟩
    obtain ⟨x, hxt, hs₁U⟩ := Set.mem_iUnion₂.mp (hsub hs₁K)
    have hxC : C₀ < x := by linarith [(htK x hxt).1, Nat.cast_nonneg (α := ℝ) n]
    simp only [U_x, dite_eq_left hxC] at hs₁U
    have hs₁Fx : s₁ ∉ Fx ⟨x, hxC⟩ := fun hm ↦ hs₁E <|
      Set.mem_iUnion₂.mpr ⟨x, hxt, by simpa [hxC] using hm⟩
    exact hFx_eq ⟨x, hxC⟩ s₁ hs₁U hs₁Fx
  let En : ℕ → Set ℝ := fun n ↦ (hcov_n n).choose
  refine ⟨⋃ n : ℕ, En n, Set.countable_iUnion fun n ↦ (hcov_n n).choose_spec.1.countable,
    fun s₁ hs₁ hs₁E ↦ ?_⟩
  let n : ℕ := ⌊s₁ - (C₀ + 1)⌋₊
  have hs₁_K : s₁ ∈ Set.Icc (C₀ + 1 + (n : ℝ)) (C₀ + 2 + (n : ℝ)) := by
    have hnn : 0 ≤ s₁ - (C₀ + 1) := by linarith
    exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (s₁ - (C₀ + 1))]⟩
  exact (hcov_n n).choose_spec.2 s₁ hs₁_K fun hm ↦ hs₁E (Set.mem_iUnion.mpr ⟨n, hm⟩)

end Papers.arxiv_2309_05861
