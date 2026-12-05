module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafik Belhadef and Henri-Alex Esbelin, "Periodicity of p-adic Expansion of Rational Number",
arXiv:2310.14869 (v1, arXiv:2310.14869v1, 2023-10-23; J. Math. Comput. Sci. 11 (2021), No. 2,
1704-1713, DOI 10.28919/jmcs/5384), https://arxiv.org/abs/2310.14869v1. Original paper copyright
(c) 2021, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_14869/README.md. -/

public import Papers.arxiv_2310_14869.Algorithm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Boundedness of Remainders and Periodicity of Rational $p$-adic Expansions

This module formalizes Section 3 of Belhadef and Esbelin, *Periodicity of $p$-adic Expansion of
Rational Number* (`arXiv:2310.14869v1`), proving the boundedness-to-periodicity reduction,
Main Theorem 3.1 ($p \ge 3$), and Corollary 3.3 ($p = 2$). Concrete examples (Tables 1–10) and
errata counterexamples live in `Papers/arxiv_2310_14869/Examples.lean`.

We first prove that any eventual bound $|\beta_i| \le B$ on the integer remainders forces a
repetition $\beta_i = \beta_j$ by the pigeonhole principle, establishing ultimate periodicity of
both $(\beta_i)$ and $(\alpha_i)$ as well as eventual periodicity of the canonical Laurent base-$p$
digits of $c / d$ and $c / (p^j d)$ in $\mathbb{Q}_p$. We then prove the repaired sharp
case-by-case remainder bounds for odd primes $p \ge 3$ (Main Theorem 3.1) and for $p = 2$
(Corollary 3.3).

## Main declarations

- `Papers.arxiv_2310_14869.ratRemainder_eventually_periodic_of_abs_le`,
  `Papers.arxiv_2310_14869.ratDigit_eventually_periodic_of_abs_le`,
  `Papers.arxiv_2310_14869.hasEventuallyPeriodicDigits_div_of_abs_le`,
  `Papers.arxiv_2310_14869.hasEventuallyPeriodicDigits_div_pow_mul_of_abs_le`: eventual
  periodicity from remainder boundedness via the pigeonhole principle.
- `Papers.arxiv_2310_14869.abs_ratRemainder_lt_of_lt`,
  `Papers.arxiv_2310_14869.abs_ratRemainder_lt_of_lt_mul_prime`: uniform remainder bounds
  $|\beta_i| < d$ in Case 1 ($c < d$) and Case 2.1 ($c > d$, $c < d p$).
- `Papers.arxiv_2310_14869.rankBound`, `Papers.arxiv_2310_14869.rankBoundTwo`,
  `Papers.arxiv_2310_14869.pow_rankBound_le`,
  `Papers.arxiv_2310_14869.lt_pow_rankBound_succ`: logarithmic rank thresholds $m$ in Case 2.2.
- `Papers.arxiv_2310_14869.main_theorem_case2_2`, `Papers.arxiv_2310_14869.main_theorem`:
  repaired sharp remainder bounds for odd primes $p \ge 3$.
- `Papers.arxiv_2310_14869.corollary_two_case2_2`, `Papers.arxiv_2310_14869.corollary_two`,
  `Papers.arxiv_2310_14869.hasEventuallyPeriodicDigits_div_pow_mul`: repaired sharp remainder
  bounds for $p = 2$ and eventual periodicity for $c / (p^j d)$.

## Source correspondence

- `main.tex`:
  - Section 3, boundedness-to-periodicity preamble (lines 248–250):
    `ratRemainder_eventually_periodic_of_abs_le`, `ratDigit_eventually_periodic_of_abs_le`,
    `hasEventuallyPeriodicDigits_div_of_abs_le`,
    `hasEventuallyPeriodicDigits_div_pow_mul_of_abs_le`.
  - Section 3, Main Theorem 3.1 (eq. `\label{fixed-integer}`, lines 251–289):
    `abs_ratRemainder_lt_of_lt`, `abs_ratRemainder_lt_of_ratio_lt_one`, `rankBound`,
    `main_theorem_case2_2`, `main_theorem`.
  - Section 3, Corollary 3.3 (lines 477–515): `rankBoundTwo`, `corollary_two_case2_2`,
    `corollary_two`, `hasEventuallyPeriodicDigits_div_pow_mul`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2310_14869/Examples.lean` for
discrepancies in Main Theorem 3.1 Case 2.2 (line 276) and Corollary 3.3 Cas 2.2 (line 505).
-/

public section

namespace Papers.arxiv_2310_14869

open Padic

section Periodicity

/-! ### Boundedness of remainders implies eventual periodicity -/

/-- If the integer remainders $(\beta_i)$ satisfy $|\beta_i| \le B$ for all $i \ge N_0$, then by
the pigeonhole principle there exist $N \ge N_0$ and $T \ge 1$ such that
$\beta_{n + T} = \beta_n$ for all $n \ge N$. -/
theorem ratRemainder_eventually_periodic_of_abs_le {p c d N₀ B : ℕ}
    (hb : ∀ i ≥ N₀, |ratRemainder p c d i| ≤ (B : ℤ)) :
    ∃ N T : ℕ, N₀ ≤ N ∧ 1 ≤ T ∧ ∀ n ≥ N, ratRemainder p c d (n + T) = ratRemainder p c d n := by
  let S : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let I : Finset ℕ := Finset.Ico N₀ (N₀ + (2 * B + 2))
  have hmaps : ∀ i ∈ I, ratRemainder p c d i ∈ S := by
    intro i hi
    have hi0 : N₀ ≤ i := (Finset.mem_Ico.mp hi).1
    exact Finset.mem_Icc.mpr (abs_le.mp (hb i hi0))
  have hcard : S.card < I.card := by
    have hS : S.card = 2 * B + 1 := by
      simp only [S, Int.card_Icc]
      omega
    have hI : I.card = 2 * B + 2 := by
      simp only [I, Nat.card_Ico]
      omega
    omega
  obtain ⟨a, ha, b, hb', hab, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b - a, (Finset.mem_Ico.mp ha).1, by omega, ?_⟩
    exact ratRemainder_periodic_of_eq (by rw [Nat.add_sub_of_le hlt.le]; exact heq.symm)
  · refine ⟨b, a - b, (Finset.mem_Ico.mp hb').1, by omega, ?_⟩
    exact ratRemainder_periodic_of_eq (by rw [Nat.add_sub_of_le hgt.le]; exact heq)

/-- If $|\beta_i| \le B$ for all $i \ge N_0$, then the algorithm digit sequence $(\alpha_i)$ is
eventually periodic with some preperiod $N \ge N_0$ and period $T \ge 1$. -/
theorem ratDigit_eventually_periodic_of_abs_le {p c d N₀ B : ℕ}
    (hb : ∀ i ≥ N₀, |ratRemainder p c d i| ≤ (B : ℤ)) :
    ∃ N T : ℕ, N₀ ≤ N ∧ 1 ≤ T ∧ ∀ n ≥ N, ratDigit p c d (n + T) = ratDigit p c d n := by
  obtain ⟨N, T, hN, hT, hper⟩ := ratRemainder_eventually_periodic_of_abs_le hb
  refine ⟨N, T, hN, hT, fun n hn ↦ ?_⟩
  rw [ratDigit_def, ratDigit_def, hper n hn]

/-- For prime $p$ and $\gcd(d, p) = 1$, eventual boundedness of $(\beta_i)$ implies eventual
periodicity of the canonical Laurent base-$p$ digits of $c / d \in \mathbb{Q}_p$. -/
theorem hasEventuallyPeriodicDigits_div_of_abs_le {p : ℕ} [Fact p.Prime] {c d N₀ B : ℕ}
    (hdp : Nat.Coprime d p) (hb : ∀ i ≥ N₀, |ratRemainder p c d i| ≤ (B : ℤ)) :
    ((c : ℚ_[p]) / (d : ℚ_[p])).HasEventuallyPeriodicDigits := by
  obtain ⟨N, T, _, hT, hper⟩ := ratDigit_eventually_periodic_of_abs_le hb
  rw [hasEventuallyPeriodicDigits_iff]
  refine ⟨(N : ℤ), T, hT, fun n hn ↦ ?_⟩
  have hm : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hadd : n + (T : ℤ) = (((n.toNat + T : ℕ)) : ℤ) := by push_cast; omega
  rw [hadd, hm, digit_div_eq_ratDigit hdp, digit_div_eq_ratDigit hdp]
  exact hper n.toNat (by omega)

/-- For prime $p$, $\gcd(d, p) = 1$, and $j \in \mathbb{N}$, eventual boundedness of $(\beta_i)$
implies eventual periodicity of the canonical Laurent digits of $c / (p^j d) \in \mathbb{Q}_p$. -/
theorem hasEventuallyPeriodicDigits_div_pow_mul_of_abs_le {p : ℕ} [hp : Fact p.Prime] {c d N₀ B : ℕ}
    (hdp : Nat.Coprime d p) (j : ℕ) (hb : ∀ i ≥ N₀, |ratRemainder p c d i| ≤ (B : ℤ)) :
    ((c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p])).HasEventuallyPeriodicDigits := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have heq : (c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p]) =
      ((c : ℚ_[p]) / (d : ℚ_[p])) * (p : ℚ_[p]) ^ (-(j : ℤ)) := by
    push_cast
    rw [zpow_neg, zpow_natCast]
    field_simp
  rw [heq, hasEventuallyPeriodicDigits_mul_zpow_iff]
  exact hasEventuallyPeriodicDigits_div_of_abs_le hdp hb

/-! ### Auxiliary inequalities for the remainder recurrence -/

private lemma pos_of_coprime_prime {p d : ℕ} [hp : Fact p.Prime] (hdp : Nat.Coprime d p) :
    0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exfalso
    exact hp.out.ne_one (by simpa using hdp)
  · exact hd

private lemma ratRemainder_gt_neg_of_pos {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (hc : 0 < c) (i : ℕ) :
    -(d : ℤ) < ratRemainder p c d i := by
  by_contra hle
  push Not at hle
  have hback : ∀ r ≤ i, ratRemainder p c d (i - r) ≤ -(d : ℤ) := by
    intro r hr
    induction r with
    | zero => simpa using hle
    | succ r ih =>
      have hstep := ratRemainder_eq_ratDigit_mul_add (c := c) hdp (i - (r + 1))
      have hidx : i - (r + 1) + 1 = i - r := by omega
      rw [hidx] at hstep
      have hih := ih (by omega)
      have ha : (ratDigit p c d (i - (r + 1)) : ℤ) ≤ (p : ℤ) - 1 := by
        have := ratDigit_lt (p := p) c d (i - (r + 1))
        omega
      have hd : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (pos_of_coprime_prime hdp)
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hp.out.two_le
      nlinarith
  have h0 := hback i le_rfl
  rw [Nat.sub_self, ratRemainder_zero] at h0
  omega

private lemma ratRemainder_step_bounds_of_lt {p : ℕ} [hp : Fact p.Prime] {c d i : ℕ}
    (hdp : Nat.Coprime d p) (hlo : -(d : ℤ) < ratRemainder p c d i)
    (hhi : ratRemainder p c d i < (d : ℤ)) :
    -(d : ℤ) < ratRemainder p c d (i + 1) ∧ ratRemainder p c d (i + 1) < (d : ℤ) := by
  have hstep := mul_ratRemainder_succ (c := c) hdp i
  have ha0 : (0 : ℤ) ≤ (ratDigit p c d i : ℤ) := Nat.cast_nonneg _
  have hap : (ratDigit p c d i : ℤ) ≤ (p : ℤ) - 1 := by
    have := ratDigit_lt (p := p) c d i
    omega
  have hd : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (pos_of_coprime_prime hdp)
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hp.out.two_le
  constructor <;> nlinarith

/-! ### Case 1 ($c < d$) and Case 2.1 ($c < d p$) -/

/-- For prime $p$ and $\gcd(d, p) = 1$, if $c < d$, then $0 \le |\beta_i| < d$ for all
$i \in \mathbb{N}$. -/
theorem abs_ratRemainder_lt_of_lt {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (hcd : c < d) (i : ℕ) :
    0 ≤ |ratRemainder p c d i| ∧ |ratRemainder p c d i| < (d : ℤ) := by
  have hbounds : ∀ n : ℕ, -(d : ℤ) < ratRemainder p c d n ∧ ratRemainder p c d n < (d : ℤ) := by
    intro n
    induction n with
    | zero =>
      rw [ratRemainder_zero]
      constructor <;> omega
    | succ n ih => exact ratRemainder_step_bounds_of_lt hdp ih.1 ih.2
  exact ⟨abs_nonneg _, abs_lt.mpr (hbounds i)⟩

/-- For prime $p$ and $\gcd(d, p) = 1$, whenever $0 < c < d p$, one has $|\beta_i| < d$ for all
$i \ge 1$. -/
theorem abs_ratRemainder_lt_of_lt_mul_prime {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (hc : 0 < c) (hcdp : c < d * p) {i : ℕ} (hi : 1 ≤ i) :
    |ratRemainder p c d i| < (d : ℤ) := by
  have h1 : -(d : ℤ) < ratRemainder p c d 1 ∧ ratRemainder p c d 1 < (d : ℤ) := by
    have hstep := mul_ratRemainder_succ (c := c) hdp 0
    rw [ratRemainder_zero] at hstep
    have ha0 : (0 : ℤ) ≤ (ratDigit p c d 0 : ℤ) := Nat.cast_nonneg _
    have hap : (ratDigit p c d 0 : ℤ) ≤ (p : ℤ) - 1 := by
      have := ratDigit_lt (p := p) c d 0
      omega
    have hd : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr (pos_of_coprime_prime hdp)
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hp.out.two_le
    have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
    have hcdpZ : (c : ℤ) < (d : ℤ) * (p : ℤ) := by exact_mod_cast hcdp
    constructor <;> nlinarith
  have hall : ∀ k : ℕ,
      -(d : ℤ) < ratRemainder p c d (k + 1) ∧ ratRemainder p c d (k + 1) < (d : ℤ) := by
    intro k
    induction k with
    | zero => exact h1
    | succ k ih => exact ratRemainder_step_bounds_of_lt hdp ih.1 ih.2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm]
  exact abs_lt.mpr (hall k)

/-- For prime $p \ge 3$, $\gcd(d, p) = 1$, $d < c$, and $\frac{c(p-1)}{2dp} < 1$, we have
$|\beta_i| < d$ for all $i \ge 1$. -/
theorem abs_ratRemainder_lt_of_ratio_lt_one {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (hp3 : 3 ≤ p) (hdc : d < c)
    (hratio : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < 1)
    {i : ℕ} (hi : 1 ≤ i) :
    |ratRemainder p c d i| < (d : ℤ) := by
  have hd : 0 < d := pos_of_coprime_prime hdp
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hmul : (c : ℝ) * ((p : ℝ) - 1) < 2 * (d : ℝ) * (p : ℝ) :=
    (div_lt_one (by positivity)).mp hratio
  have hp3R : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
    linarith
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have hcdpR : (c : ℝ) < (d : ℝ) * (p : ℝ) := by nlinarith
  have hcdp : c < d * p := by exact_mod_cast hcdpR
  exact abs_ratRemainder_lt_of_lt_mul_prime hdp (lt_trans hd hdc) hcdp hi

/-! ### Logarithmic threshold $m$ and Case 2.2 ($p \ge 3$) -/

/-- Nonnegative integer threshold $\mathrm{Int.toNat}\,\lfloor \log(c(p-1)/(2dp)) / \log p \rfloor$,
which equals $\lfloor \log(c(p-1)/(2dp)) / \log p \rfloor$ when $p \ge 2$ and
$\frac{c(p-1)}{2dp} > 1$ (clamping negative values to $0$). -/
noncomputable def rankBound (p c d : ℕ) : ℕ :=
  Int.toNat
    ⌊Real.log ((c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))) / Real.log (p : ℝ)⌋

/-- For prime $p$ and $1 < \frac{c(p-1)}{2dp}$, the integer $m = \mathrm{rankBound}\,p\,c\,d$
satisfies $p^m \le \frac{c(p-1)}{2dp}$. -/
theorem pow_rankBound_le {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hratio : 1 < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))) :
    (p : ℝ) ^ rankBound p c d ≤ (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) := by
  set R : ℝ := (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogR : 0 < Real.log R := Real.log_pos hratio
  have hdiv_nn : 0 ≤ Real.log R / Real.log (p : ℝ) := div_nonneg hlogR.le hlogp.le
  have hm_int : (rankBound p c d : ℤ) = ⌊Real.log R / Real.log (p : ℝ)⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hdiv_nn)
  have hm_cast : (rankBound p c d : ℝ) = (⌊Real.log R / Real.log (p : ℝ)⌋ : ℝ) := by
    exact_mod_cast hm_int
  have hfl : (rankBound p c d : ℝ) ≤ Real.log R / Real.log (p : ℝ) := by
    rw [hm_cast]
    exact Int.floor_le _
  have hmul : (rankBound p c d : ℝ) * Real.log (p : ℝ) ≤ Real.log R :=
    (le_div_iff₀ hlogp).mp hfl
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_nat_mul, Real.exp_log (by positivity), Real.exp_log (by linarith)] at hexp
  exact hexp

/-- For prime $p$ and $1 < \frac{c(p-1)}{2dp}$, the integer $m = \mathrm{rankBound}\,p\,c\,d$
satisfies $\frac{c(p-1)}{2dp} < p^{m + 1}$. -/
theorem lt_pow_rankBound_succ {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hratio : 1 < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))) :
    (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < (p : ℝ) ^ (rankBound p c d + 1) := by
  set R : ℝ := (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlogR : 0 < Real.log R := Real.log_pos hratio
  have hdiv_nn : 0 ≤ Real.log R / Real.log (p : ℝ) := div_nonneg hlogR.le hlogp.le
  have hm_int : (rankBound p c d : ℤ) = ⌊Real.log R / Real.log (p : ℝ)⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hdiv_nn)
  have hm_cast : (rankBound p c d : ℝ) = (⌊Real.log R / Real.log (p : ℝ)⌋ : ℝ) := by
    exact_mod_cast hm_int
  have hlt : Real.log R / Real.log (p : ℝ) < (rankBound p c d : ℝ) + 1 := by
    rw [hm_cast]
    exact Int.lt_floor_add_one _
  have hmul : Real.log R < ((rankBound p c d + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    push_cast
    exact (div_lt_iff₀ hlogp).mp hlt
  have hexp := Real.exp_lt_exp.mpr hmul
  rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by positivity)] at hexp
  exact hexp

/-- For prime $p$, characterization of `rankBound p c d = n` by
$p^n \le \frac{c(p-1)}{2dp} < p^{n+1}$. -/
theorem rankBound_eq_of_pow_le_of_lt {p : ℕ} [hp : Fact p.Prime] {c d n : ℕ}
    (hlo : (p : ℝ) ^ n ≤ (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)))
    (hhi : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < (p : ℝ) ^ (n + 1)) :
    rankBound p c d = n := by
  set R : ℝ := (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlo_log : (n : ℝ) ≤ Real.log R / Real.log (p : ℝ) := by
    rw [le_div_iff₀ hlogp, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  have hhi_log : Real.log R / Real.log (p : ℝ) < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hlogp, ← Nat.cast_add_one, ← Real.log_pow]
    exact Real.log_lt_log (lt_of_lt_of_le (by positivity) hlo) hhi
  have hfl : ⌊Real.log R / Real.log (p : ℝ)⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hlo_log, by exact_mod_cast hhi_log⟩
  simp only [rankBound, R, hfl, Int.toNat_natCast]

private lemma sum_ratDigit_mul_pow_lt {p : ℕ} [hp : Fact p.Prime] (c d k : ℕ) :
    (∑ n ∈ Finset.range k, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n) < (p : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have ha : (ratDigit p c d k : ℤ) ≤ (p : ℤ) - 1 := by
      have := ratDigit_lt (p := p) c d k
      omega
    have hpk : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (Nat.cast_pos.mpr hp.out.pos) k
    nlinarith

/-- Sharp remainder bounds for prime $p \ge 3$, $\gcd(c, p) = \gcd(d, p) = 1$, $d < c$, and
$1 < \frac{c(p-1)}{2dp}$; setting $m = \mathrm{rankBound}\,p\,c\,d$:
1. $d < |\beta_i| \le c$ for all $0 \le i < m + 1$, and $|\beta_i| < c$ for $1 \le i < m + 1$;
2. $0 \le |\beta_i| < d$ for all $m + 1 < i$;
3. $0 \le |\beta_{m+1}| < c$. -/
theorem main_theorem_case2_2 {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hcp : Nat.Coprime c p) (hdp : Nat.Coprime d p) (hp3 : 3 ≤ p) (hdc : d < c)
    (hratio : 1 < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ))) :
    let m := rankBound p c d
    (∀ i < m + 1, (d : ℤ) < |ratRemainder p c d i| ∧ |ratRemainder p c d i| ≤ (c : ℤ) ∧
      (1 ≤ i → |ratRemainder p c d i| < (c : ℤ))) ∧
    (∀ i, m + 1 < i → 0 ≤ |ratRemainder p c d i| ∧ |ratRemainder p c d i| < (d : ℤ)) ∧
    (0 ≤ |ratRemainder p c d (m + 1)| ∧ |ratRemainder p c d (m + 1)| < (c : ℤ)) := by
  intro m
  have hd : 0 < d := pos_of_coprime_prime hdp
  have hc : 0 < c := lt_trans hd hdc
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpow_lo : (p : ℝ) ^ m ≤ (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) :=
    pow_rankBound_le hratio
  have hpow_hi : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < (p : ℝ) ^ (m + 1) :=
    lt_pow_rankBound_succ hratio
  have hgt_d : ∀ i ≤ m, (d : ℤ) < ratRemainder p c d i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ratRemainder_zero]; exact Nat.cast_lt.mpr hdc
    · by_contra hle
      push Not at hle
      have htrunc := eq_mul_sum_ratDigit_add_ratRemainder_mul_pow (c := c) hdp i
      have hsum := sum_ratDigit_mul_pow_lt (p := p) c d i
      have hpi : (0 : ℤ) < (p : ℤ) ^ i := pow_pos (Nat.cast_pos.mpr hp.out.pos) i
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hc_lt : (c : ℤ) < 2 * (d : ℤ) * (p : ℤ) ^ i := by nlinarith
      have hcR : (c : ℝ) < 2 * (d : ℝ) * (p : ℝ) ^ i := by exact_mod_cast hc_lt
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hpiR : (0 : ℝ) < (p : ℝ) ^ i := pow_pos (by linarith) i
      have hR_lt : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < (p : ℝ) ^ i := by
        rw [div_lt_iff₀ (by positivity)]
        have : (p : ℝ) ^ (i + 1) = (p : ℝ) ^ i * (p : ℝ) := pow_succ (p : ℝ) i
        nlinarith
      have hpi_le : (p : ℝ) ^ i ≤ (p : ℝ) ^ m := pow_le_pow_right₀ hp1.le hi
      linarith
  have hle_c :
      ∀ i ≤ m, ratRemainder p c d i ≤ (c : ℤ) ∧ (1 ≤ i → ratRemainder p c d i < (c : ℤ)) := by
    intro i hi
    induction i with
    | zero =>
      rw [ratRemainder_zero]
      exact ⟨le_rfl, fun h ↦ by omega⟩
    | succ i ih =>
      have ⟨hlei, _⟩ := ih (by omega)
      have hgti : (d : ℤ) < ratRemainder p c d i := hgt_d i (by omega)
      have hstep := mul_ratRemainder_succ (c := c) hdp i
      have ha0 : (0 : ℤ) ≤ (ratDigit p c d i : ℤ) := Nat.cast_nonneg _
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hp.out.two_le
      have hlt_succ : ratRemainder p c d (i + 1) < (c : ℤ) := by nlinarith
      exact ⟨hlt_succ.le, fun _ ↦ hlt_succ⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp hi
    have hgtd := hgt_d i hi'
    have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
    have habs : |ratRemainder p c d i| = ratRemainder p c d i := abs_of_pos (lt_trans hdZ hgtd)
    rw [habs]
    exact ⟨hgtd, (hle_c i hi').1, (hle_c i hi').2⟩
  · intro i hi
    refine ⟨abs_nonneg _, abs_lt.mpr ⟨ratRemainder_gt_neg_of_pos hdp hc i, ?_⟩⟩
    by_contra hge
    push Not at hge
    have htrunc := eq_mul_sum_ratDigit_add_ratRemainder_mul_pow (c := c) hdp i
    have ha0 : 1 ≤ ratDigit p c d 0 := Nat.one_le_iff_ne_zero.mpr (ratDigit_zero_ne_zero hcp hdp)
    have hsum_ge : (1 : ℤ) ≤ ∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n := by
      have h0mem : 0 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
      calc (1 : ℤ) ≤ (ratDigit p c d 0 : ℤ) * (p : ℤ) ^ 0 := by simp; omega
        _ ≤ ∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n :=
          Finset.single_le_sum (f := fun n ↦ (ratDigit p c d n : ℤ) * (p : ℤ) ^ n)
            (fun n _ ↦ by positivity) h0mem
    have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
    have hpi : (0 : ℤ) < (p : ℤ) ^ i := pow_pos (Nat.cast_pos.mpr hp.out.pos) i
    have hc_gt : (d : ℤ) * (p : ℤ) ^ i < (c : ℤ) := by nlinarith
    have hcR : (d : ℝ) * (p : ℝ) ^ i < (c : ℝ) := by exact_mod_cast hc_gt
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp3
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hpi_eq : (p : ℝ) ^ i = (p : ℝ) ^ (i - 1) * (p : ℝ) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    have hR_gt : (p : ℝ) ^ (i - 1) < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hpm1_le : (p : ℝ) ^ (m + 1) ≤ (p : ℝ) ^ (i - 1) :=
      pow_le_pow_right₀ hp1.le (by omega)
    linarith
  · refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩⟩
    · exact lt_trans (by exact_mod_cast (show -(c : ℤ) < -(d : ℤ) by omega))
        (ratRemainder_gt_neg_of_pos hdp hc (m + 1))
    · have hlem := (hle_c m le_rfl).1
      have hstep := mul_ratRemainder_succ (c := c) hdp m
      have ha0 : (0 : ℤ) ≤ (ratDigit p c d m : ℤ) := Nat.cast_nonneg _
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
      have hp2 : (2 : ℤ) ≤ (p : ℤ) := Nat.cast_le.mpr hp.out.two_le
      nlinarith

private lemma ratRemainder_self_eq_zero {p : ℕ} [hp : Fact p.Prime] {d : ℕ}
    (hdp : Nat.Coprime d p) {i : ℕ} (hi : 1 ≤ i) :
    ratRemainder p d d i = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro h
    exact hp.out.not_dvd_one
      ((Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff d p).mp h) dvd_rfl).trans (by rw [hdp.gcd_eq_one]))
  have h1 : ratRemainder p d d 1 = 0 := by
    have hd1 : ratDigit p d d 0 = 1 := by
      rw [ratDigit_def, ratRemainder_zero, Int.cast_natCast, mul_inv_cancel₀ hd0, ZMod.val_one]
    rw [ratRemainder_succ, hd1, ratRemainder_zero]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  clear hi
  rw [add_comm]
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    have hdig : ratDigit p d d (k + 1) = 0 := by
      rw [ratDigit_def, ih, Int.cast_zero, zero_mul, ZMod.val_zero]
    rw [ratRemainder_succ, hdig, ih]
    simp

/-- Complete odd-prime remainder bounds and ultimate periodicity for prime $p \ge 3$ with
$\gcd(c, p) = \gcd(d, p) = 1$: gives sharp bounds on $|\beta_i|$ when $c < d$, when $d < c$ and
$\frac{c(p-1)}{2dp} < 1$, and when $d < c$ and $1 < \frac{c(p-1)}{2dp}$ (with
$m = \mathrm{rankBound}\,p\,c\,d$), and proves that the canonical Laurent base-$p$ digits of
$c / d \in \mathbb{Q}_p$ are eventually periodic. -/
theorem main_theorem {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hcp : Nat.Coprime c p) (hdp : Nat.Coprime d p) (hp3 : 3 ≤ p) :
    (c < d → ∀ i : ℕ, 0 ≤ |ratRemainder p c d i| ∧ |ratRemainder p c d i| < (d : ℤ)) ∧
    (d < c → (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < 1 →
      ∀ i ≥ 1, |ratRemainder p c d i| < (d : ℤ)) ∧
    (d < c → 1 < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) →
      let m := rankBound p c d
      (∀ i < m + 1, (d : ℤ) < |ratRemainder p c d i| ∧ |ratRemainder p c d i| ≤ (c : ℤ) ∧
        (1 ≤ i → |ratRemainder p c d i| < (c : ℤ))) ∧
      (∀ i, m + 1 < i → 0 ≤ |ratRemainder p c d i| ∧ |ratRemainder p c d i| < (d : ℤ)) ∧
      (0 ≤ |ratRemainder p c d (m + 1)| ∧ |ratRemainder p c d (m + 1)| < (c : ℤ))) ∧
    ((c : ℚ_[p]) / (d : ℚ_[p])).HasEventuallyPeriodicDigits := by
  refine ⟨fun hcd i ↦ abs_ratRemainder_lt_of_lt hdp hcd i,
    fun hdc hr i hi ↦ abs_ratRemainder_lt_of_ratio_lt_one hdp hp3 hdc hr hi,
    fun hdc hr ↦ main_theorem_case2_2 hcp hdp hp3 hdc hr, ?_⟩
  have hd : 0 < d := pos_of_coprime_prime hdp
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 0) (B := d) hdp
      fun i _ ↦ (abs_ratRemainder_lt_of_lt hdp hcd i).2.le
  · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 1) (B := 0) hdp
      fun i hi ↦ by rw [ratRemainder_self_eq_zero hdp hi, abs_zero]; norm_num
  · by_cases hlt1 : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) < 1
    · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 1) (B := d) hdp
        fun i hi ↦ (abs_ratRemainder_lt_of_ratio_lt_one hdp hp3 hdc hlt1 hi).le
    · push Not at hlt1
      have hne1 : (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) ≠ 1 := by
        intro heq1
        have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hmulR : (c : ℝ) * ((p : ℝ) - 1) = 2 * (d : ℝ) * (p : ℝ) :=
          (div_eq_one_iff_eq (by positivity)).mp heq1
        have hmulN : c * (p - 1) = 2 * d * p := by
          have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          rw [← hsub] at hmulR
          exact_mod_cast hmulR
        have hp_dvd : p ∣ c * (p - 1) := ⟨2 * d, by linarith⟩
        rcases hp.out.dvd_mul.mp hp_dvd with hpc | hpp1
        · exact hp.out.not_dvd_one ((Nat.dvd_gcd hpc dvd_rfl).trans (by rw [hcp.gcd_eq_one]))
        · have hle := Nat.le_of_dvd (by omega) hpp1
          omega
      have hgt1 : 1 < (c : ℝ) * ((p : ℝ) - 1) / (2 * (d : ℝ) * (p : ℝ)) :=
        lt_of_le_of_ne hlt1 hne1.symm
      have h22 := main_theorem_case2_2 hcp hdp hp3 hdc hgt1
      exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := rankBound p c d + 2) (B := d) hdp
        fun i hi ↦ (h22.2.1 i (by omega)).2.le

/-! ### Base $p = 2$ remainder bounds and periodicity -/

/-- Nonnegative integer threshold $\mathrm{Int.toNat}\,\lfloor \log(c / (2d)) / \log 2 \rfloor$,
which equals $\lfloor \log(c / (2d)) / \log 2 \rfloor$ when $\frac{c}{2d} > 1$ (clamping negative
values to $0$). -/
noncomputable def rankBoundTwo (c d : ℕ) : ℕ :=
  Int.toNat ⌊Real.log ((c : ℝ) / (2 * (d : ℝ))) / Real.log 2⌋

/-- When $1 < \frac{c}{2d}$, the integer $m = \mathrm{rankBoundTwo}\,c\,d$ satisfies
$2^m \le \frac{c}{2d} < 2^{m + 1}$. -/
theorem pow_rankBoundTwo_le_and_lt {c d : ℕ} (hratio : 1 < (c : ℝ) / (2 * (d : ℝ))) :
    (2 : ℝ) ^ rankBoundTwo c d ≤ (c : ℝ) / (2 * (d : ℝ)) ∧
      (c : ℝ) / (2 * (d : ℝ)) < (2 : ℝ) ^ (rankBoundTwo c d + 1) := by
  set R : ℝ := (c : ℝ) / (2 * (d : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogR : 0 < Real.log R := Real.log_pos hratio
  have hdiv_nn : 0 ≤ Real.log R / Real.log 2 := div_nonneg hlogR.le hlog2.le
  have hm_int : (rankBoundTwo c d : ℤ) = ⌊Real.log R / Real.log 2⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr hdiv_nn)
  have hm_cast : (rankBoundTwo c d : ℝ) = (⌊Real.log R / Real.log 2⌋ : ℝ) := by
    exact_mod_cast hm_int
  constructor
  · have hfl : (rankBoundTwo c d : ℝ) ≤ Real.log R / Real.log 2 := by
      rw [hm_cast]; exact Int.floor_le _
    have hexp := Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp hfl)
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by linarith)] at hexp
    exact hexp
  · have hlt : Real.log R / Real.log 2 < (rankBoundTwo c d : ℝ) + 1 := by
      rw [hm_cast]; exact Int.lt_floor_add_one _
    have hmul : Real.log R < ((rankBoundTwo c d + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_lt_iff₀ hlog2).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by linarith), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact hexp

/-- Characterization of `rankBoundTwo c d = n` by $2^n \le \frac{c}{2d} < 2^{n + 1}$. -/
theorem rankBoundTwo_eq_of_pow_le_of_lt {c d n : ℕ}
    (hlo : (2 : ℝ) ^ n ≤ (c : ℝ) / (2 * (d : ℝ)))
    (hhi : (c : ℝ) / (2 * (d : ℝ)) < (2 : ℝ) ^ (n + 1)) :
    rankBoundTwo c d = n := by
  set R : ℝ := (c : ℝ) / (2 * (d : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo_log : (n : ℝ) ≤ Real.log R / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  have hhi_log : Real.log R / Real.log 2 < (n : ℝ) + 1 := by
    rw [div_lt_iff₀ hlog2, ← Nat.cast_add_one, ← Real.log_pow]
    exact Real.log_lt_log (lt_of_lt_of_le (by positivity) hlo) hhi
  have hfl : ⌊Real.log R / Real.log 2⌋ = (n : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hlo_log, by exact_mod_cast hhi_log⟩
  simp only [rankBoundTwo, R, hfl, Int.toNat_natCast]

/-- Sharp remainder bounds for $p = 2$ when $\gcd(c, 2) = \gcd(d, 2) = 1$, $d < c$, and
$1 < \frac{c}{2d}$; setting $m = \mathrm{rankBoundTwo}\,c\,d$, we have
$d \le |\beta_i| \le c$ for $0 \le i < m + 1$, $0 \le |\beta_i| < d$ for $m + 1 < i$, and
$0 \le |\beta_{m+1}| < c$. -/
theorem corollary_two_case2_2 {c d : ℕ}
    (hcp : Nat.Coprime c 2) (hdp : Nat.Coprime d 2) (hdc : d < c)
    (hratio : 1 < (c : ℝ) / (2 * (d : ℝ))) :
    let m := rankBoundTwo c d
    (∀ i < m + 1, (d : ℤ) ≤ |ratRemainder 2 c d i| ∧ |ratRemainder 2 c d i| ≤ (c : ℤ)) ∧
    (∀ i, m + 1 < i → 0 ≤ |ratRemainder 2 c d i| ∧ |ratRemainder 2 c d i| < (d : ℤ)) ∧
    (0 ≤ |ratRemainder 2 c d (m + 1)| ∧ |ratRemainder 2 c d (m + 1)| < (c : ℤ)) := by
  intro m
  have hd : 0 < d := pos_of_coprime_prime hdp
  have hc : 0 < c := lt_trans hd hdc
  obtain ⟨hpow_lo, hpow_hi⟩ := pow_rankBoundTwo_le_and_lt hratio
  have hge_d : ∀ i ≤ m, (d : ℤ) ≤ ratRemainder 2 c d i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [ratRemainder_zero]; exact Nat.cast_le.mpr hdc.le
    · by_contra hlt
      push Not at hlt
      have htrunc := eq_mul_sum_ratDigit_add_ratRemainder_mul_pow (p := 2) (c := c) hdp i
      have hsum := sum_ratDigit_mul_pow_lt (p := 2) c d i
      norm_num at htrunc hsum
      have h2i : (0 : ℤ) < (2 : ℤ) ^ i := pow_pos (by norm_num) i
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hc_lt : (c : ℤ) < (d : ℤ) * (2 : ℤ) ^ (i + 1) := by
        rw [pow_succ]; nlinarith
      have hcR : (c : ℝ) < (d : ℝ) * (2 : ℝ) ^ (i + 1) := by exact_mod_cast hc_lt
      have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hR_lt : (c : ℝ) / (2 * (d : ℝ)) < (2 : ℝ) ^ i := by
        rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ^ (i + 1) = (2 : ℝ) ^ i * 2 := pow_succ (2 : ℝ) i
        nlinarith
      have h2i_le : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hi
      linarith
  have hle_c : ∀ i ≤ m, ratRemainder 2 c d i ≤ (c : ℤ) := by
    intro i hi
    induction i with
    | zero => rw [ratRemainder_zero]
    | succ i ih =>
      have hlei := ih (by omega)
      have hgei := hge_d i (by omega)
      have hstep := mul_ratRemainder_succ (p := 2) (c := c) hdp i
      norm_num at hstep
      have ha0 : (0 : ℤ) ≤ (ratDigit 2 c d i : ℤ) := Nat.cast_nonneg _
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hi' : i ≤ m := Nat.lt_succ_iff.mp hi
    have hged := hge_d i hi'
    have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
    have habs : |ratRemainder 2 c d i| = ratRemainder 2 c d i :=
      abs_of_pos (lt_of_lt_of_le hdZ hged)
    rw [habs]
    exact ⟨hged, hle_c i hi'⟩
  · intro i hi
    refine ⟨abs_nonneg _, abs_lt.mpr ⟨ratRemainder_gt_neg_of_pos hdp hc i, ?_⟩⟩
    by_contra hge
    push Not at hge
    have htrunc := eq_mul_sum_ratDigit_add_ratRemainder_mul_pow (p := 2) (c := c) hdp i
    have ha0 : 1 ≤ ratDigit 2 c d 0 := Nat.one_le_iff_ne_zero.mpr (ratDigit_zero_ne_zero hcp hdp)
    have hsum_ge : (1 : ℤ) ≤ ∑ n ∈ Finset.range i, (ratDigit 2 c d n : ℤ) * (2 : ℤ) ^ n := by
      have h0mem : 0 ∈ Finset.range i := Finset.mem_range.mpr (by omega)
      calc (1 : ℤ) ≤ (ratDigit 2 c d 0 : ℤ) * (2 : ℤ) ^ 0 := by simp; omega
        _ ≤ ∑ n ∈ Finset.range i, (ratDigit 2 c d n : ℤ) * (2 : ℤ) ^ n :=
          Finset.single_le_sum (f := fun n ↦ (ratDigit 2 c d n : ℤ) * (2 : ℤ) ^ n)
            (fun n _ ↦ by positivity) h0mem
    norm_num at htrunc
    have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
    have h2i : (0 : ℤ) < (2 : ℤ) ^ i := pow_pos (by norm_num) i
    have hc_gt : (d : ℤ) * (2 : ℤ) ^ i < (c : ℤ) := by nlinarith
    have hcR : (d : ℝ) * (2 : ℝ) ^ i < (c : ℝ) := by exact_mod_cast hc_gt
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h2i_eq : (2 : ℝ) ^ i = (2 : ℝ) ^ (i - 1) * 2 := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
    have hR_gt : (2 : ℝ) ^ (i - 1) < (c : ℝ) / (2 * (d : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (i - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  · refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩⟩
    · exact lt_trans (by exact_mod_cast (show -(c : ℤ) < -(d : ℤ) by omega))
        (ratRemainder_gt_neg_of_pos hdp hc (m + 1))
    · have hlem := hle_c m le_rfl
      have hstep := mul_ratRemainder_succ (p := 2) (c := c) hdp m
      norm_num at hstep
      have ha0 : (0 : ℤ) ≤ (ratDigit 2 c d m : ℤ) := Nat.cast_nonneg _
      have hdZ : (0 : ℤ) < (d : ℤ) := Nat.cast_pos.mpr hd
      have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
      nlinarith

/-- Complete remainder bounds and ultimate periodicity at $p = 2$ when
$\gcd(c, 2) = \gcd(d, 2) = 1$: gives sharp bounds on $|\beta_i|$ when $c < d$, when $d < c$ and
$\frac{c}{2d} < 1$, and when $d < c$ and $1 < \frac{c}{2d}$ (with
$m = \mathrm{rankBoundTwo}\,c\,d$), and proves that the canonical Laurent base-$2$ digits of
$c / d \in \mathbb{Q}_2$ are eventually periodic. -/
theorem corollary_two {c d : ℕ} (hcp : Nat.Coprime c 2) (hdp : Nat.Coprime d 2) :
    (c < d → ∀ i : ℕ, 0 ≤ |ratRemainder 2 c d i| ∧ |ratRemainder 2 c d i| < (d : ℤ)) ∧
    (d < c → (c : ℝ) / (2 * (d : ℝ)) < 1 → ∀ i ≥ 1, |ratRemainder 2 c d i| < (d : ℤ)) ∧
    (d < c → 1 < (c : ℝ) / (2 * (d : ℝ)) →
      let m := rankBoundTwo c d
      (∀ i < m + 1, (d : ℤ) ≤ |ratRemainder 2 c d i| ∧ |ratRemainder 2 c d i| ≤ (c : ℤ)) ∧
      (∀ i, m + 1 < i → 0 ≤ |ratRemainder 2 c d i| ∧ |ratRemainder 2 c d i| < (d : ℤ)) ∧
      (0 ≤ |ratRemainder 2 c d (m + 1)| ∧ |ratRemainder 2 c d (m + 1)| < (c : ℤ))) ∧
    ((c : ℚ_[2]) / (d : ℚ_[2])).HasEventuallyPeriodicDigits := by
  have hd : 0 < d := pos_of_coprime_prime hdp
  have hcas21 :
      d < c → (c : ℝ) / (2 * (d : ℝ)) < 1 → ∀ i ≥ 1, |ratRemainder 2 c d i| < (d : ℤ) := by
    intro hdc hr i hi
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hcR : (c : ℝ) < 2 * (d : ℝ) := (div_lt_one (by positivity)).mp hr
    have hcd2 : c < d * 2 := by
      have : c < 2 * d := by exact_mod_cast hcR
      omega
    exact abs_ratRemainder_lt_of_lt_mul_prime hdp (lt_trans hd hdc) hcd2 hi
  refine ⟨fun hcd i ↦ abs_ratRemainder_lt_of_lt hdp hcd i, hcas21,
    fun hdc hr ↦ corollary_two_case2_2 hcp hdp hdc hr, ?_⟩
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 0) (B := d) hdp
      fun i _ ↦ (abs_ratRemainder_lt_of_lt hdp hcd i).2.le
  · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 1) (B := 0) hdp
      fun i hi ↦ by rw [ratRemainder_self_eq_zero hdp hi, abs_zero]; norm_num
  · by_cases hlt1 : (c : ℝ) / (2 * (d : ℝ)) < 1
    · exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := 1) (B := d) hdp
        fun i hi ↦ (hcas21 hdc hlt1 i hi).le
    · push Not at hlt1
      have hne1 : (c : ℝ) / (2 * (d : ℝ)) ≠ 1 := by
        intro heq1
        have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hcN : c = 2 * d := by exact_mod_cast (div_eq_one_iff_eq (by positivity)).mp heq1
        have h2c : 2 ∣ c := ⟨d, hcN⟩
        exact Nat.prime_two.not_dvd_one ((Nat.dvd_gcd h2c dvd_rfl).trans (by rw [hcp.gcd_eq_one]))
      have hgt1 : 1 < (c : ℝ) / (2 * (d : ℝ)) := lt_of_le_of_ne hlt1 hne1.symm
      have h22 := corollary_two_case2_2 hcp hdp hdc hgt1
      exact hasEventuallyPeriodicDigits_div_of_abs_le (N₀ := rankBoundTwo c d + 2) (B := d) hdp
        fun i hi ↦ (h22.2.1 i (by omega)).2.le

/-- For any prime $p$, $j \in \mathbb{N}$, and $c, d \in \mathbb{N}$ with
$\gcd(c, p) = \gcd(d, p) = 1$, the rational $c / (p^j d) \in \mathbb{Q}_p$ has eventually
periodic canonical Laurent base-$p$ digits. -/
theorem hasEventuallyPeriodicDigits_div_pow_mul {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hcp : Nat.Coprime c p) (hdp : Nat.Coprime d p) (j : ℕ) :
    ((c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p])).HasEventuallyPeriodicDigits := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have heq : (c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p]) =
      ((c : ℚ_[p]) / (d : ℚ_[p])) * (p : ℚ_[p]) ^ (-(j : ℤ)) := by
    push_cast
    rw [zpow_neg, zpow_natCast]
    field_simp
  rw [heq, hasEventuallyPeriodicDigits_mul_zpow_iff]
  rcases eq_or_lt_of_le hp.out.two_le with h2 | hp3
  · subst h2; exact (corollary_two hcp hdp).2.2.2
  · exact (main_theorem hcp hdp hp3).2.2.2

end Periodicity

end Papers.arxiv_2310_14869
