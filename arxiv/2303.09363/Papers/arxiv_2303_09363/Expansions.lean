module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran and K Vishnu Namboothiri,
   "Some asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2303.09363 (v1),
   https://arxiv.org/abs/2303.09363. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums
public import Papers.arxiv_2303_09363.Background

/-!
# Cohen–Ramanujan Expansions of Divisor-Power Sums and Jordan Totients (`arXiv:2303.09363v1`)

Formalizes absolutely convergent Cohen–Ramanujan expansions, real-exponent extensions of the
divisor-power sum and Jordan's totient function, their genuine $s$-power divisor/prime analogues,
and the explicit Cohen–Ramanujan expansions proved and used in Section 3 of
Arya Chandran and K Vishnu Namboothiri, *Some asymptotic formulae involving Cohen-Ramanujan
expansions* (`main.tex`, `arXiv:2303.09363v1`):

1. **Cohen–Ramanujan expansion predicate (`ExpansionDef`)**: defines
   `Papers.arxiv_2303_09363.HasAbsConvCohenRamanujanExpansion`, requiring both norm-summability
   and `HasSum` convergence of $\sum_{r} \widehat{f}(r) c_r^s(n)$ to $f(n)$ for every $n \ge 1$,
   together with its characterization and finite-support constructor
   `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_of_finset`.
2. **Real-exponent divisor power sum and Jordan totient (`RealFunctions`)**: defines
   `Papers.arxiv_2303_09363.realSigma` ($\sigma_w(n)$ for $w \in \mathbb{R}$),
   `Papers.arxiv_2303_09363.realJordanTotient` ($J_a(n)$ for $a \in \mathbb{R}$) with the Euler
   product upper bound $1 / J_a(r) \le \zeta(a) / r^a$ for $a > 1$
   (`Papers.arxiv_2303_09363.inv_realJordanTotient_le`), and the genuine $s$-power analogues
   `Papers.arxiv_2303_09363.powDivisorSigma` and `Papers.arxiv_2303_09363.powJordanFactor`.
3. **Divisor-power Cohen–Ramanujan expansion (`DivisorExpansion`)**: proves the corrected
   divisor-power identity
   $\sigma_{ks}(n) / n^{ks} = \zeta((k+1)s) \sum_{r=1}^\infty c_r^s(n^s) / r^{(k+1)s}$
   (`Papers.arxiv_2303_09363.realSigma_div_rpow_eq_tsum_cohenRamanujanSum`,
   `Papers.arxiv_2303_09363.sigma_div_pow_eq_tsum_cohenRamanujanSum`) and the full
   Cohen–Ramanujan expansion of `powDivisorSigma s (-k * s)`
   (`Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powDivisorSigma`).
4. **Jordan-totient Cohen–Ramanujan expansion (`JordanExpansion`)**: proves Theorem 3.5 in
   natural-number and real-exponent forms
   (`Papers.arxiv_2303_09363.jordanTotient_div_pow_eq_tsum_cohenRamanujanSum`,
   `Papers.arxiv_2303_09363.realJordanTotient_div_rpow_eq_tsum_cohenRamanujanSum`) via the
   Möbius Euler product, together with the full Cohen–Ramanujan expansion of `powJordanFactor s a`
   (`Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powJordanFactor`).

## Main declarations

- `Papers.arxiv_2303_09363.HasAbsConvCohenRamanujanExpansion`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_def`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_iff`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_of_finset`: predicate and helpers for
  absolutely convergent Cohen–Ramanujan expansions.
- `Papers.arxiv_2303_09363.realSigma`, `Papers.arxiv_2303_09363.realJordanTotient`,
  `Papers.arxiv_2303_09363.rpow_le_const_mul_realJordanTotient`,
  `Papers.arxiv_2303_09363.inv_realJordanTotient_le`: real-exponent divisor-power sums and
  Jordan totient functions with the reciprocal Euler-product bound.
- `Papers.arxiv_2303_09363.powDivisorSigma`,
  `Papers.arxiv_2303_09363.powDivisorSigma_mul_isPowerFree`,
  `Papers.arxiv_2303_09363.powJordanFactor`,
  `Papers.arxiv_2303_09363.powJordanFactor_mul_isPowerFree`:
  $s$-power divisor sum and Jordan prime-factor functions with $s$-power-free factor invariance.
- `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powDivisorSigma`,
  `Papers.arxiv_2303_09363.summable_norm_realSigma_div_rpow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.hasSum_realSigma_div_rpow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.realSigma_div_rpow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.sigma_div_pow_eq_tsum_cohenRamanujanSum`: Cohen–Ramanujan expansions
  of divisor-power sums.
- `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powJordanFactor`,
  `Papers.arxiv_2303_09363.summable_norm_realJordanTotient_div_rpow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.hasSum_realJordanTotient_div_rpow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.realJordanTotient_div_rpow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.summable_norm_jordanTotient_div_pow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.hasSum_jordanTotient_div_pow_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.jordanTotient_div_pow_eq_tsum_cohenRamanujanSum`:
  Cohen–Ramanujan expansions of Jordan totients and $s$-power Jordan factors.

## Source correspondence

- `main.tex`, Section 1 (page 2, Cohen–Ramanujan expansions):
  `Papers.arxiv_2303_09363.HasAbsConvCohenRamanujanExpansion`.
- `main.tex`, Section 3 (line 450, corrected divisor-power
  expansion and $s$-power analogue):
  `Papers.arxiv_2303_09363.realSigma`, `Papers.arxiv_2303_09363.powDivisorSigma`,
  `Papers.arxiv_2303_09363.realSigma_div_rpow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.sigma_div_pow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powDivisorSigma`.
- `main.tex`, Theorem 3.5 (`\label{coh_sum_J_n}`, lines 480–495):
  `Papers.arxiv_2303_09363.realJordanTotient`, `Papers.arxiv_2303_09363.powJordanFactor`,
  `Papers.arxiv_2303_09363.jordanTotient_div_pow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.realJordanTotient_div_rpow_eq_tsum_cohenRamanujanSum`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powJordanFactor`.

## Formalization Notes

- On line 450 of `main.tex` (`arXiv:2303.09363v1`), the cited
  divisor-power expansion writes $\zeta(k + 1)$ in front of $\sum_{r=1}^\infty c_r^s(n^s) /
  r^{(k+1)s}$. For $s \ge 2$, the Euler product $\sum_{q=1}^\infty \mu(q) / q^{(k+1)s}$ equals
  $1 / \zeta((k + 1)s)$, so the prefactor is $\zeta((k + 1)s)$ rather than $\zeta(k + 1)$
  (`Papers.arxiv_2303_09363.realSigma_div_rpow_eq_tsum_cohenRamanujanSum`).
- Evaluating $c_r^s(n)$ rather than $c_r^s(n^s)$ in the series with coefficients
  $\zeta((k+1)s) / r^{(k+1)s}$ and $\mu(q) / (\zeta(s+a) J_{s+a}(q))$ yields the $s$-power
  functions `Papers.arxiv_2303_09363.powDivisorSigma s (-k * s)` and
  `Papers.arxiv_2303_09363.powJordanFactor s a`
  (`Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powDivisorSigma`,
  `Papers.arxiv_2303_09363.hasAbsConvCohenRamanujanExpansion_powJordanFactor`), which coincide
  with $\sigma_{ks}(n) / n^{ks}$ and $J_a(n) / n^a$ when $s = 1$ or when evaluated at $n^s$.
-/

public section

namespace Papers.arxiv_2303_09363

open Filter Finset PaperLib
open scoped ArithmeticFunction.Moebius Topology

/-! ### Cohen–Ramanujan Expansion Predicate -/

section ExpansionDef

/-- An arithmetic function `f : ℕ → ℂ` admits an absolutely convergent order-`s` Cohen–Ramanujan
expansion with coefficient sequence `fHat : ℕ → ℂ` if for every `n ≥ 1`, the series
`r ↦ fHat r * Complex.cohenRamanujanSum s r n` is norm-summable and sums to `f n`. -/
def HasAbsConvCohenRamanujanExpansion (s : ℕ) (f fHat : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r n‖) ∧
      HasSum (fun r : ℕ ↦ fHat r * Complex.cohenRamanujanSum s r n) (f n)

/-- Definitional equality for `Papers.arxiv_2303_09363.HasAbsConvCohenRamanujanExpansion`. -/
theorem hasAbsConvCohenRamanujanExpansion_def (s : ℕ) (f fHat : ℕ → ℂ) :
    HasAbsConvCohenRamanujanExpansion s f fHat =
      (∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r n‖) ∧
          HasSum (fun r : ℕ ↦ fHat r * Complex.cohenRamanujanSum s r n) (f n)) := by
  unfold HasAbsConvCohenRamanujanExpansion
  rfl

/-- Characterization of `Papers.arxiv_2303_09363.HasAbsConvCohenRamanujanExpansion`. -/
@[simp, grind =]
theorem hasAbsConvCohenRamanujanExpansion_iff (s : ℕ) (f fHat : ℕ → ℂ) :
    HasAbsConvCohenRamanujanExpansion s f fHat ↔
      ∀ n : ℕ, 1 ≤ n →
        Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r n‖) ∧
          HasSum (fun r : ℕ ↦ fHat r * Complex.cohenRamanujanSum s r n) (f n) := by
  unfold HasAbsConvCohenRamanujanExpansion
  rfl

/-- Norm-summability of the terms in an absolutely convergent Cohen–Ramanujan expansion at `n ≥ 1`.
-/
theorem HasAbsConvCohenRamanujanExpansion.summable_norm {s : ℕ} {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun r : ℕ ↦ ‖fHat r * Complex.cohenRamanujanSum s r n‖) :=
  (hf n hn).1

/-- Summability of the terms in an absolutely convergent Cohen–Ramanujan expansion at `n ≥ 1`. -/
theorem HasAbsConvCohenRamanujanExpansion.summable {s : ℕ} {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun r : ℕ ↦ fHat r * Complex.cohenRamanujanSum s r n) :=
  (hf.summable_norm hn).of_norm

/-- `HasSum` convergence of an absolutely convergent Cohen–Ramanujan expansion at `n ≥ 1`. -/
theorem HasAbsConvCohenRamanujanExpansion.hasSum {s : ℕ} {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun r : ℕ ↦ fHat r * Complex.cohenRamanujanSum s r n) (f n) :=
  (hf n hn).2

/-- `tsum` evaluation of an absolutely convergent Cohen–Ramanujan expansion at `n ≥ 1`. -/
theorem HasAbsConvCohenRamanujanExpansion.tsum_eq {s : ℕ} {f fHat : ℕ → ℂ}
    (hf : HasAbsConvCohenRamanujanExpansion s f fHat) {n : ℕ} (hn : 1 ≤ n) :
    ∑' r : ℕ, fHat r * Complex.cohenRamanujanSum s r n = f n :=
  (hf.hasSum hn).tsum_eq

/-- Any finite linear combination `∑ r ∈ S, fHat r * Complex.cohenRamanujanSum s r n` with `fHat`
vanishing outside `S` gives an absolutely convergent Cohen–Ramanujan expansion. -/
theorem hasAbsConvCohenRamanujanExpansion_of_finset {s : ℕ} {f fHat : ℕ → ℂ} (S : Finset ℕ)
    (hsupp : ∀ r ∉ S, fHat r = 0)
    (hsum : ∀ n : ℕ, 1 ≤ n → ∑ r ∈ S, fHat r * Complex.cohenRamanujanSum s r n = f n) :
    HasAbsConvCohenRamanujanExpansion s f fHat := by
  intro n hn
  refine ⟨summable_of_ne_finset_zero (s := S) fun r hr ↦ ?_, ?_⟩
  · rw [hsupp r hr, zero_mul, norm_zero]
  · rw [← hsum n hn]
    exact hasSum_sum_of_ne_finset_zero fun r hr ↦ by rw [hsupp r hr, zero_mul]

end ExpansionDef

/-! ### Real-Exponent Divisor Power Sum, Jordan Totient, and $s$-Power Analogues -/

section RealFunctions

/-- Real-exponent divisor power sum `σ_w(n) = ∑_{d ∣ n} d ^ w` (returning `0` at `n = 0`). -/
noncomputable def realSigma (w : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℝ) ^ w

/-- Definitional expansion of `Papers.arxiv_2303_09363.realSigma`. -/
theorem realSigma_def (w : ℝ) (n : ℕ) :
    realSigma w n = if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℝ) ^ w := by
  unfold realSigma
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_09363.realSigma`. -/
@[simp, grind =]
theorem realSigma_apply (w : ℝ) (n : ℕ) :
    realSigma w n = if n = 0 then 0 else ∑ d ∈ n.divisors, (d : ℝ) ^ w := by
  unfold realSigma
  rfl

/-- At `n = 0`, `realSigma w 0 = 0`. -/
theorem realSigma_zero (w : ℝ) : realSigma w 0 = 0 := by simp

/-- At `n = 1`, `realSigma w 1 = 1` for every real exponent `w`. -/
theorem realSigma_one (w : ℝ) : realSigma w 1 = 1 := by simp

/-- Nonnegativity of `realSigma w n` for all `w : ℝ` and `n : ℕ`. -/
theorem realSigma_nonneg (w : ℝ) (n : ℕ) : 0 ≤ realSigma w n := by
  rw [realSigma_apply]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) w

/-- Strict positivity of `realSigma w n` for `1 ≤ n`. -/
theorem realSigma_pos (w : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 < realSigma w n := by
  rw [realSigma_apply, ite_eq_right (by omega)]
  refine Finset.sum_pos' (fun d _ ↦ Real.rpow_nonneg (Nat.cast_nonneg d) w)
    ⟨1, Nat.one_mem_divisors.mpr (by omega), by simp⟩

/-- At a natural-number exponent `k : ℕ`, `realSigma (k : ℝ) n` equals
`ArithmeticFunction.sigma k n`. -/
theorem realSigma_natCast (k n : ℕ) :
    realSigma (k : ℝ) n = (ArithmeticFunction.sigma k n : ℝ) := by
  rw [realSigma_apply, ArithmeticFunction.sigma_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Real.rpow_natCast, Nat.cast_pow]

/-- Reflection identity: for `1 ≤ n`, `realSigma (-w) n = realSigma w n / (n : ℝ) ^ w`. -/
theorem realSigma_neg_eq_div (w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    realSigma (-w) n = realSigma w n / (n : ℝ) ^ w := by
  have hn0 : n ≠ 0 := by omega
  have hnw : (n : ℝ) ^ w ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) w).ne'
  rw [realSigma_apply, ite_eq_right hn0, realSigma_apply, ite_eq_right hn0, Finset.sum_div,
    ← Nat.sum_div_divisors n (fun d ↦ (d : ℝ) ^ (-w))]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  have hnd_cast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
    Nat.cast_div hd_dvd hd_pos.ne'
  rw [hnd_cast, Real.rpow_neg (div_nonneg (Nat.cast_nonneg n) hd_pos.le), Real.div_rpow
    (Nat.cast_nonneg n) hd_pos.le, inv_div]

/-- Coprime multiplicativity of `Papers.arxiv_2303_09363.realSigma`. -/
theorem realSigma_mul_of_coprime (w : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    realSigma w (m * n) = realSigma w m * realSigma w n := by
  let pw : ArithmeticFunction ℝ := ⟨fun d ↦ if d = 0 then 0 else (d : ℝ) ^ w, rfl⟩
  have hpw : pw.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [pw], fun {a b} ha hb _ ↦ ?_⟩
    simp [pw, ha, hb, mul_ne_zero ha hb, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
  let sig : ArithmeticFunction ℝ := ⟨fun d ↦ realSigma w d, realSigma_zero w⟩
  have hsig : sig = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * pw := by
    ext d
    rw [ArithmeticFunction.coe_mk, ArithmeticFunction.coe_zeta_mul_apply, realSigma_apply]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · rw [ite_eq_right hd0]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [pw, (Nat.pos_of_mem_divisors hk).ne']
  have hmult : sig.IsMultiplicative := by
    rw [hsig]
    exact ArithmeticFunction.isMultiplicative_zeta.natCast.mul hpw
  exact hmult.map_mul_of_coprime hmn

/-- Real-exponent Jordan totient function `J_a(n) = n ^ a * ∏_{p ∣ n} (1 - p ^ (-a))` (returning
`0` at `n = 0`). -/
noncomputable def realJordanTotient (a : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ a * ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-a))

/-- Definitional expansion of `Papers.arxiv_2303_09363.realJordanTotient`. -/
theorem realJordanTotient_def (a : ℝ) (n : ℕ) :
    realJordanTotient a n =
      if n = 0 then 0 else (n : ℝ) ^ a * ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-a)) := by
  unfold realJordanTotient
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_09363.realJordanTotient`. -/
@[simp, grind =]
theorem realJordanTotient_apply (a : ℝ) (n : ℕ) :
    realJordanTotient a n =
      if n = 0 then 0 else (n : ℝ) ^ a * ∏ p ∈ n.primeFactors, (1 - (p : ℝ) ^ (-a)) := by
  unfold realJordanTotient
  rfl

/-- At `n = 0`, `realJordanTotient a 0 = 0`. -/
theorem realJordanTotient_zero (a : ℝ) : realJordanTotient a 0 = 0 := by simp

/-- At `n = 1`, `realJordanTotient a 1 = 1` for every real exponent `a`. -/
theorem realJordanTotient_one (a : ℝ) : realJordanTotient a 1 = 1 := by simp

/-- At a prime `p`, `realJordanTotient a p = (p : ℝ) ^ a - 1`. -/
theorem realJordanTotient_prime (a : ℝ) {p : ℕ} (hp : p.Prime) :
    realJordanTotient a p = (p : ℝ) ^ a - 1 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [realJordanTotient_apply, ite_eq_right hp.ne_zero, hp.primeFactors,
    Finset.prod_singleton, mul_sub, mul_one, ← Real.rpow_add hp_pos, add_neg_cancel,
    Real.rpow_zero]

/-- At a prime power `p ^ r` (`p` prime, `r ≠ 0`), `realJordanTotient a (p ^ r) = p^(a*(r-1)) *
(p^a - 1)`. -/
theorem realJordanTotient_prime_pow (a : ℝ) {p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    realJordanTotient a (p ^ r) = (p : ℝ) ^ (a * ((r - 1 : ℕ) : ℝ)) * ((p : ℝ) ^ a - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  rw [realJordanTotient_apply, ite_eq_right hpr0, Nat.primeFactors_pow p hr, hp.primeFactors,
    Finset.prod_singleton, Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) r,
    ← Real.rpow_mul hp_pos.le]
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
  have hsplit : (r : ℝ) * a = a * ((r - 1 : ℕ) : ℝ) + a := by
    rw [Nat.cast_sub hr1, Nat.cast_one]
    ring
  rw [hsplit, Real.rpow_add hp_pos, mul_assoc, mul_sub, mul_one, ← Real.rpow_add hp_pos,
    add_neg_cancel, Real.rpow_zero]

/-- Positivity of `realJordanTotient a n` for `0 < a` and `1 ≤ n`. -/
theorem realJordanTotient_pos {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < realJordanTotient a n := by
  rw [realJordanTotient_apply, ite_eq_right (by omega)]
  refine mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) a) (Finset.prod_pos fun p hp ↦ ?_)
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp_prime.one_lt
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ha))

/-- Nonnegativity of `realJordanTotient a n` for `0 ≤ a` and all `n : ℕ`. -/
theorem realJordanTotient_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ realJordanTotient a n := by
  rw [realJordanTotient_apply]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) a) (Finset.prod_nonneg fun p hp ↦ ?_)
    have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr ha))

/-- Upper bound `realJordanTotient a n ≤ (n : ℝ) ^ a` for `0 ≤ a` and `1 ≤ n`. -/
theorem realJordanTotient_le_rpow {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    realJordanTotient a n ≤ (n : ℝ) ^ a := by
  rw [realJordanTotient_apply, ite_eq_right (by omega)]
  refine mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg n) a) ?_
  refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
  · have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors hp).one_lt.le
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr ha))
  · exact sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg p) (-a))

/-- Coprime multiplicativity of `Papers.arxiv_2303_09363.realJordanTotient`. -/
theorem realJordanTotient_mul_of_coprime (a : ℝ) {m n : ℕ} (hmn : Nat.Coprime m n) :
    realJordanTotient a (m * n) = realJordanTotient a m * realJordanTotient a n := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [realJordanTotient_apply, ite_eq_right (mul_ne_zero hm0 hn0), realJordanTotient_apply,
    ite_eq_right hm0, realJordanTotient_apply, ite_eq_right hn0, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), Nat.primeFactors_mul hm0 hn0,
    Finset.prod_union hmn.disjoint_primeFactors]
  ring

/-- At a natural-number exponent `k : ℕ`, `realJordanTotient (k : ℝ) n` coincides with
`ArithmeticFunction.jordanTotient k n`. -/
theorem realJordanTotient_natCast (k n : ℕ) :
    realJordanTotient (k : ℝ) n = (ArithmeticFunction.jordanTotient k n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  let f : ℕ → ℝ := fun m ↦ realJordanTotient (k : ℝ) m
  let g : ℕ → ℝ := fun m ↦ (ArithmeticFunction.jordanTotient k m : ℝ)
  have hf_mult : ∀ a b : ℕ, Nat.Coprime a b → f (a * b) = f a * f b :=
    fun _ _ hab ↦ realJordanTotient_mul_of_coprime (k : ℝ) hab
  have hg_mult : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hab
    dsimp only [g]
    rw [(ArithmeticFunction.isMultiplicative_jordanTotient k).map_mul_of_coprime hab,
      Nat.cast_mul]
  have hf1 : f 1 = 1 := realJordanTotient_one (k : ℝ)
  have hg1 : g 1 = 1 := by simp [g]
  change f n = g n
  rw [Nat.multiplicative_factorization f hf_mult hf1 hn0,
    Nat.multiplicative_factorization g hg_mult hg1 hn0]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hv_ne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  dsimp only [f, g]
  rw [realJordanTotient_prime_pow (k : ℝ) hp_prime hv_ne,
    ArithmeticFunction.jordanTotient_apply_prime_pow hp_prime hv_ne, Nat.cast_mul, Nat.cast_pow]
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp_prime.pos
  rw [Nat.cast_sub hpk1, Nat.cast_pow, Nat.cast_one, Real.rpow_natCast, ← Nat.cast_mul,
    Real.rpow_natCast]

/-- Reciprocal Euler-product upper bound: for `1 < a` and `1 ≤ r`,
`r ^ a / realJordanTotient a r ≤ (riemannZeta (a : ℂ)).re`. -/
theorem rpow_div_realJordanTotient_le {a : ℝ} (ha : 1 < a) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ a / realJordanTotient a r ≤ (riemannZeta (a : ℂ)).re := by
  have hr0 : r ≠ 0 := by omega
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hj_pos : 0 < realJordanTotient a r := realJordanTotient_pos ha0 hr
  have hr_pos : (0 : ℝ) < (r : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) a
  let S : Finset Nat.Primes := r.primeFactors.preimage Subtype.val Subtype.coe_injective.injOn
  let f : Nat.Primes → ℝ := fun p ↦ (1 - (p : ℝ) ^ (-a))⁻¹
  have hf_ge_one : ∀ p : Nat.Primes, 1 ≤ f p := by
    intro p
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr p.2.one_lt
    have hlt : (p : ℝ) ^ (-a) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ha0)
    have hpos : 0 < 1 - (p : ℝ) ^ (-a) := sub_pos.mpr hlt
    exact (one_le_inv₀ hpos).mpr (sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg _) (-a)))
  have hf_nonneg : ∀ p ∈ S, 0 ≤ f p := fun p _ ↦ zero_le_one.trans (hf_ge_one p)
  have hprod_le : ∏ p ∈ S, f p ≤ (riemannZeta (a : ℂ)).re :=
    prod_le_hasProd_of_nonneg hf_nonneg (fun p _ ↦ hf_ge_one p)
      (hasProd_riemannZeta_eulerProduct ha)
  have hprod_eq : ∏ p ∈ S, f p = (r : ℝ) ^ a / realJordanTotient a r := by
    have hpre : ∏ p ∈ S, f p = ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-a))⁻¹ := by
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) (fun _ hp ↦ Finset.mem_preimage.mp hp)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, Finset.mem_preimage.mpr hp, rfl⟩
    rw [hpre, Finset.prod_inv_distrib, realJordanTotient_apply, ite_eq_right hr0]
    have hdiv : (r : ℝ) ^ a / ((r : ℝ) ^ a * ∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-a))) =
        (∏ p ∈ r.primeFactors, (1 - (p : ℝ) ^ (-a)))⁻¹ := by
      field_simp [hr_pos.ne']
    exact hdiv.symm
  exact hprod_eq ▸ hprod_le

/-- For `1 < a` and `1 ≤ r`, `(r : ℝ) ^ a ≤ (riemannZeta (a : ℂ)).re * realJordanTotient a r`. -/
theorem rpow_le_const_mul_realJordanTotient {a : ℝ} (ha : 1 < a) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ a ≤ (riemannZeta (a : ℂ)).re * realJordanTotient a r := by
  have hj_pos : 0 < realJordanTotient a r := realJordanTotient_pos (zero_lt_one.trans ha) hr
  exact (div_le_iff₀ hj_pos).mp (rpow_div_realJordanTotient_le ha hr)

/-- For `1 < a` and `1 ≤ r`, `1 / realJordanTotient a r ≤ (riemannZeta (a : ℂ)).re / (r : ℝ) ^ a`.
-/
theorem inv_realJordanTotient_le {a : ℝ} (ha : 1 < a) {r : ℕ} (hr : 1 ≤ r) :
    1 / realJordanTotient a r ≤ (riemannZeta (a : ℂ)).re / (r : ℝ) ^ a := by
  have hj_pos : 0 < realJordanTotient a r := realJordanTotient_pos (zero_lt_one.trans ha) hr
  have hr_pos : 0 < (r : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hr) a
  rw [div_le_div_iff₀ hj_pos hr_pos, one_mul]
  exact rpow_le_const_mul_realJordanTotient ha hr

/-- $s$-power divisor sum `∑_{l^s ∣ n} l ^ w` (returning `0` when `s = 0` or `n = 0`). -/
noncomputable def powDivisorSigma (s : ℕ) (w : ℝ) (n : ℕ) : ℝ :=
  if s = 0 ∨ n = 0 then 0 else ∑ l ∈ n.divisors.filter (fun l ↦ l ^ s ∣ n), (l : ℝ) ^ w

/-- Definitional expansion of `Papers.arxiv_2303_09363.powDivisorSigma`. -/
theorem powDivisorSigma_def (s : ℕ) (w : ℝ) (n : ℕ) :
    powDivisorSigma s w n =
      if s = 0 ∨ n = 0 then 0 else ∑ l ∈ n.divisors.filter (fun l ↦ l ^ s ∣ n), (l : ℝ) ^ w := by
  unfold powDivisorSigma
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_09363.powDivisorSigma`. -/
@[simp, grind =]
theorem powDivisorSigma_apply (s : ℕ) (w : ℝ) (n : ℕ) :
    powDivisorSigma s w n =
      if s = 0 ∨ n = 0 then 0 else ∑ l ∈ n.divisors.filter (fun l ↦ l ^ s ∣ n), (l : ℝ) ^ w := by
  unfold powDivisorSigma
  rfl

/-- At `s = 0`, `powDivisorSigma 0 w n = 0`. -/
theorem powDivisorSigma_zero_left (w : ℝ) (n : ℕ) : powDivisorSigma 0 w n = 0 := by simp

/-- At `n = 0`, `powDivisorSigma s w 0 = 0`. -/
theorem powDivisorSigma_zero_right (s : ℕ) (w : ℝ) : powDivisorSigma s w 0 = 0 := by simp

/-- At `n = 1` and `1 ≤ s`, `powDivisorSigma s w 1 = 1`. -/
theorem powDivisorSigma_one_right {s : ℕ} (hs : 1 ≤ s) (w : ℝ) :
    powDivisorSigma s w 1 = 1 := by
  rw [powDivisorSigma_apply, ite_eq_right (by omega)]
  have hfilt : (1 : ℕ).divisors.filter (fun l ↦ l ^ s ∣ 1) = {1} := by
    ext l
    simp [show s ≠ 0 by omega]
  rw [hfilt, Finset.sum_singleton, Nat.cast_one, Real.one_rpow]

/-- At `s = 1`, `powDivisorSigma 1 w n` coincides with `realSigma w n`. -/
theorem powDivisorSigma_one_left (w : ℝ) (n : ℕ) :
    powDivisorSigma 1 w n = realSigma w n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [powDivisorSigma_apply, ite_eq_right (by omega), realSigma_apply, ite_eq_right hn]
    have hfilt : n.divisors.filter (fun l ↦ l ^ 1 ∣ n) = n.divisors := by
      ext l
      simp only [Finset.mem_filter, pow_one, and_iff_left_iff_imp]
      exact Nat.dvd_of_mem_divisors
    rw [hfilt]

/-- On $s$-th powers (`1 ≤ s`), `powDivisorSigma s w (m ^ s) = realSigma w m`. -/
theorem powDivisorSigma_pow {s : ℕ} (hs : 1 ≤ s) (w : ℝ) (m : ℕ) :
    powDivisorSigma s w (m ^ s) = realSigma w m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  · have hms0 : m ^ s ≠ 0 := pow_ne_zero s hm0
    rw [powDivisorSigma_apply, ite_eq_right (by omega), realSigma_apply, ite_eq_right hm0]
    have hfilt : (m ^ s).divisors.filter (fun l ↦ l ^ s ∣ m ^ s) = m.divisors := by
      ext l
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨fun ⟨_, hl⟩ ↦ ⟨(Nat.pow_dvd_pow_iff (by omega)).mp hl, hm0⟩, fun ⟨hl, _⟩ ↦ ?_⟩
      have hpow : l ^ s ∣ m ^ s := pow_dvd_pow_of_dvd hl s
      exact ⟨⟨(dvd_pow_self l (by omega)).trans hpow, hms0⟩, hpow⟩
    rw [hfilt]

/-- Invariance of `powDivisorSigma` under $s$-power-free factors: for `1 ≤ s`, $s$-power-free `k`,
and `1 ≤ m`, `powDivisorSigma s w (m ^ s * k) = realSigma w m`. -/
theorem powDivisorSigma_mul_isPowerFree {s k m : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k)
    (hm : 1 ≤ m) (w : ℝ) :
    powDivisorSigma s w (m ^ s * k) = realSigma w m := by
  have hm0 : m ≠ 0 := by omega
  have hmk0 : m ^ s * k ≠ 0 := mul_ne_zero (pow_ne_zero s hm0) hk.1
  rw [powDivisorSigma_apply, ite_eq_right (by omega), realSigma_apply, ite_eq_right hm0]
  have hfilt : (m ^ s * k).divisors.filter (fun l ↦ l ^ s ∣ m ^ s * k) = m.divisors := by
    ext l
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨_, hl⟩ ↦ ⟨(Nat.isPowerFree_pow_dvd_iff hs hk hm).mp hl, hm0⟩, fun ⟨hl, _⟩ ↦ ?_⟩
    have hpow : l ^ s ∣ m ^ s * k := (Nat.isPowerFree_pow_dvd_iff hs hk hm).mpr hl
    exact ⟨⟨(dvd_pow_self l (by omega)).trans hpow, hmk0⟩, hpow⟩
  rw [hfilt]

/-- Nonnegativity of `powDivisorSigma s w n`. -/
theorem powDivisorSigma_nonneg (s : ℕ) (w : ℝ) (n : ℕ) : 0 ≤ powDivisorSigma s w n := by
  rw [powDivisorSigma_apply]
  split_ifs
  · exact le_rfl
  · exact Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (Nat.cast_nonneg l) w

/-- Positivity of `powDivisorSigma s w n` for `1 ≤ s` and `1 ≤ n`. -/
theorem powDivisorSigma_pos {s : ℕ} (hs : 1 ≤ s) (w : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    0 < powDivisorSigma s w n := by
  rw [powDivisorSigma_apply, ite_eq_right (by omega)]
  refine Finset.sum_pos' (fun l _ ↦ Real.rpow_nonneg (Nat.cast_nonneg l) w)
    ⟨1, Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), by simp⟩, by simp⟩

/-- $s$-power Jordan prime-factor product `∏_{p^s ∣ n} (1 - p ^ (-a))` (returning `0` when
`s = 0` or `n = 0`). -/
noncomputable def powJordanFactor (s : ℕ) (a : ℝ) (n : ℕ) : ℝ :=
  if s = 0 ∨ n = 0 then 0
  else ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - (p : ℝ) ^ (-a))

/-- Definitional expansion of `Papers.arxiv_2303_09363.powJordanFactor`. -/
theorem powJordanFactor_def (s : ℕ) (a : ℝ) (n : ℕ) :
    powJordanFactor s a n =
      if s = 0 ∨ n = 0 then 0
      else ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - (p : ℝ) ^ (-a)) := by
  unfold powJordanFactor
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2303_09363.powJordanFactor`. -/
@[simp, grind =]
theorem powJordanFactor_apply (s : ℕ) (a : ℝ) (n : ℕ) :
    powJordanFactor s a n =
      if s = 0 ∨ n = 0 then 0
      else ∏ p ∈ n.primeFactors.filter (fun p ↦ p ^ s ∣ n), (1 - (p : ℝ) ^ (-a)) := by
  unfold powJordanFactor
  rfl

/-- At `s = 0`, `powJordanFactor 0 a n = 0`. -/
theorem powJordanFactor_zero_left (a : ℝ) (n : ℕ) : powJordanFactor 0 a n = 0 := by simp

/-- At `n = 0`, `powJordanFactor s a 0 = 0`. -/
theorem powJordanFactor_zero_right (s : ℕ) (a : ℝ) : powJordanFactor s a 0 = 0 := by simp

/-- At `n = 1` and `1 ≤ s`, `powJordanFactor s a 1 = 1`. -/
theorem powJordanFactor_one_right {s : ℕ} (hs : 1 ≤ s) (a : ℝ) :
    powJordanFactor s a 1 = 1 := by
  rw [powJordanFactor_apply, ite_eq_right (by omega)]
  simp

/-- At `s = 1`, `powJordanFactor 1 a n = realJordanTotient a n / (n : ℝ) ^ a`. -/
theorem powJordanFactor_one_left (a : ℝ) (n : ℕ) :
    powJordanFactor 1 a n = realJordanTotient a n / (n : ℝ) ^ a := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hna : (n : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      a).ne'
    have hfilt : n.primeFactors.filter (fun p ↦ p ^ 1 ∣ n) = n.primeFactors := by
      ext p
      simp only [Finset.mem_filter, pow_one, and_iff_left_iff_imp]
      exact Nat.dvd_of_mem_primeFactors
    rw [powJordanFactor_apply, ite_eq_right (by omega), hfilt, realJordanTotient_apply,
      ite_eq_right hn, mul_div_cancel_left₀ _ hna]

/-- On $s$-th powers (`1 ≤ s`), `powJordanFactor s a (m ^ s) = realJordanTotient a m / (m : ℝ) ^ a`.
-/
theorem powJordanFactor_pow {s : ℕ} (hs : 1 ≤ s) (a : ℝ) (m : ℕ) :
    powJordanFactor s a (m ^ s) = realJordanTotient a m / (m : ℝ) ^ a := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [Nat.zero_pow (by omega : 0 < s)]
  · have hms0 : m ^ s ≠ 0 := pow_ne_zero s hm0
    have hma : (m : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0))
      a).ne'
    have hfilt : (m ^ s).primeFactors.filter (fun p ↦ p ^ s ∣ m ^ s) = m.primeFactors := by
      rw [Nat.primeFactors_pow m (by omega)]
      ext p
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hp
      exact pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) s
    rw [powJordanFactor_apply, ite_eq_right (by omega), hfilt, realJordanTotient_apply,
      ite_eq_right hm0, mul_div_cancel_left₀ _ hma]

/-- Invariance of `powJordanFactor` under $s$-power-free factors: for `1 ≤ s`, $s$-power-free `k`,
and `1 ≤ m`, `powJordanFactor s a (m ^ s * k) = realJordanTotient a m / (m : ℝ) ^ a`. -/
theorem powJordanFactor_mul_isPowerFree {s k m : ℕ} (hs : 1 ≤ s) (hk : Nat.IsPowerFree s k)
    (hm : 1 ≤ m) (a : ℝ) :
    powJordanFactor s a (m ^ s * k) = realJordanTotient a m / (m : ℝ) ^ a := by
  have hm0 : m ≠ 0 := by omega
  have hmk0 : m ^ s * k ≠ 0 := mul_ne_zero (pow_ne_zero s hm0) hk.1
  have hma : (m : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) a).ne'
  have hfilt : (m ^ s * k).primeFactors.filter (fun p ↦ p ^ s ∣ m ^ s * k) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    refine ⟨fun ⟨⟨hp, _, _⟩, hpow⟩ ↦ ⟨hp, (Nat.isPowerFree_pow_dvd_iff hs hk hm).mp hpow, hm0⟩,
      fun ⟨hp, hpm, _⟩ ↦ ?_⟩
    have hpow : p ^ s ∣ m ^ s * k := (Nat.isPowerFree_pow_dvd_iff hs hk hm).mpr hpm
    exact ⟨⟨hp, (dvd_pow_self p (by omega)).trans hpow, hmk0⟩, hpow⟩
  rw [powJordanFactor_apply, ite_eq_right (by omega), hfilt, realJordanTotient_apply,
    ite_eq_right hm0, mul_div_cancel_left₀ _ hma]

/-- Positivity of `powJordanFactor s a n` for `1 ≤ s`, `0 < a`, and `1 ≤ n`. -/
theorem powJordanFactor_pos {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < powJordanFactor s a n := by
  rw [powJordanFactor_apply, ite_eq_right (by omega)]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp_prime.one_lt
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr ha))

/-- Nonnegativity of `powJordanFactor s a n` for `0 ≤ a`. -/
theorem powJordanFactor_nonneg (s : ℕ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ powJordanFactor s a n := by
  rw [powJordanFactor_apply]
  split_ifs
  · exact le_rfl
  · refine Finset.prod_nonneg fun p hp ↦ ?_
    have hp1 : (1 : ℝ) ≤ p :=
      Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
    exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr ha))

/-- Upper bound `powJordanFactor s a n ≤ 1` for `0 ≤ a`. -/
theorem powJordanFactor_le_one (s : ℕ) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    powJordanFactor s a n ≤ 1 := by
  rw [powJordanFactor_apply]
  split_ifs
  · exact zero_le_one
  · refine Finset.prod_le_one₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
    · have hp1 : (1 : ℝ) ≤ p :=
        Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le
      exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp1 (neg_nonpos.mpr ha))
    · exact sub_le_self 1 (Real.rpow_nonneg (Nat.cast_nonneg p) (-a))

end RealFunctions

/-! ### Private Bounds and Real/Complex Zeta Helpers -/

section Helpers

private lemma cohenRamanujanSum_eq_sum_pow_divisors {s r n : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hn : 1 ≤ n) :
    Complex.cohenRamanujanSum s r n =
      ∑ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n),
        if d ∣ r then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0 := by
  rw [Complex.cohenRamanujanSum_eq_int, Int.cohenRamanujanSum_def, ite_eq_right (by omega),
    Int.cast_sum]
  let Sn := n.divisors.filter (fun d ↦ d ^ s ∣ n)
  let Sr := r.divisors.filter (fun d ↦ ((d ^ s : ℕ) : ℤ) ∣ n)
  have h1 : ∑ d ∈ Sr, ((μ (r / d) * ((d ^ s : ℕ) : ℤ) : ℤ) : ℂ) =
      ∑ d ∈ Sn ∪ Sr, if d ∈ Sr then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Int.cast_mul, Int.cast_natCast]
  have hSrSub : Sr ⊆ Sn := by
    intro d hd
    have hSr := Finset.mem_filter.mp hd
    have hdn : d ^ s ∣ n := Int.natCast_dvd_natCast.mp hSr.2
    have hd_dvd : d ∣ n := (dvd_pow_self d (by omega)).trans hdn
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩, hdn⟩
  have h2 : ∑ d ∈ Sn, (if d ∣ r then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0) =
      ∑ d ∈ Sn ∪ Sr, if d ∈ Sr then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0 := by
    conv_rhs => rw [← Finset.sum_filter]
    have hfilt : (Sn ∪ Sr).filter (· ∈ Sr) = Sr := by
      ext d; simp
    rw [hfilt, ← Finset.sum_subset hSrSub]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd_r : d ∣ r := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
      rw [ite_eq_left hd_dvd_r]
    · intro d hd hnSr
      have hnot : ¬ d ∣ r := fun hdr ↦ hnSr (Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdr, by omega⟩,
          Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hd).2⟩)
      rw [ite_eq_right hnot]
  exact h1.trans h2.symm

private lemma norm_cohenRamanujanSum_le_mul_powDivisorCount {s n : ℕ} (hs : 1 ≤ s)
    (hn : 1 ≤ n) (r : ℕ) :
    ‖Complex.cohenRamanujanSum s r n‖ ≤ (n : ℝ) * ArithmeticFunction.powDivisorCount s n := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Complex.cohenRamanujanSum_zero_right, norm_zero]
    positivity
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    rw [cohenRamanujanSum_eq_sum_pow_divisors hs hr hn]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n),
        ‖if d ∣ r then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0‖ ≤ (n : ℝ) := by
      intro d hd
      have hds_le : d ^ s ≤ n := Nat.le_of_dvd hn (Finset.mem_filter.mp hd).2
      split_ifs
      · rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast]
        have hmu : |(μ (r / d) : ℝ)| ≤ 1 := by
          have hsq : μ (r / d) ^ 2 ≤ 1 := by
            rw [ArithmeticFunction.moebius_sq]
            split_ifs <;> norm_num
          exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |μ (r / d)| ≤ 1)
        calc
          |(μ (r / d) : ℝ)| * ((d ^ s : ℕ) : ℝ)
            ≤ 1 * ((d ^ s : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hmu (by positivity)
          _ = ((d ^ s : ℕ) : ℝ) := one_mul _
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hds_le
      · rw [norm_zero]
        exact Nat.cast_nonneg n
    calc
      ∑ d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n),
          ‖if d ∣ r then (μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ) else 0‖
        ≤ ∑ _d ∈ n.divisors.filter (fun d ↦ d ^ s ∣ n), (n : ℝ) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * ArithmeticFunction.powDivisorCount s n := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ArithmeticFunction.powDivisorCount_apply,
            ite_eq_right (by omega)]

private lemma ofReal_riemannZeta_re {x : ℝ} (hx : 1 < x) :
    ((riemannZeta (x : ℂ)).re : ℂ) = riemannZeta (x : ℂ) :=
  Complex.ext rfl (riemannZeta_ofReal_im_eq_zero hx).symm

end Helpers

/-! ### Divisor-Power Cohen–Ramanujan Expansion (Line 450 Corrected & $s$-Power Analogue) -/

section DivisorExpansion

private lemma hasSum_divisor_moebius_branch {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) {k : ℝ}
    (hk : 0 < k) :
    let w : ℝ := (k + 1) * (s : ℝ)
    let g : ℕ → ℂ := fun r ↦
      if r = 0 then 0
      else if d ∣ r then
        (riemannZeta (w : ℂ) / ((r : ℂ) ^ (w : ℂ))) * ((μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ))
      else 0
    Summable (fun r ↦ ‖g r‖) ∧ HasSum g (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) := by
  intro w g
  have hw : 1 < w := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    dsimp [w]
    nlinarith
  have hw_re : 1 < (w : ℂ).re := by simpa using hw
  have hd_pos : 0 < d := hd
  have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let h : ℕ → ℂ := fun q ↦
    if q = 0 then 0
    else (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) * riemannZeta (w : ℂ) *
      ((μ q : ℂ) / ((q : ℂ) ^ (w : ℂ)))
  have hterm : ∀ q : ℕ, g (d * q) = h q := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [g, h]
    · have hdq0 : d * q ≠ 0 := Nat.mul_ne_zero hd_pos.ne' hq0
      have hdiv : d * q / d = q := Nat.mul_div_right q hd_pos
      dsimp only [g, h]
      rw [ite_eq_right hdq0, ite_eq_left (dvd_mul_right d q), ite_eq_right hq0, hdiv]
      have hd_cast : ((d ^ s : ℕ) : ℂ) = (((d : ℝ) ^ (s : ℝ) : ℝ) : ℂ) := by
        rw [Nat.cast_pow, Real.rpow_natCast]
        push_cast
        rfl
      have hpow_mul : ((d * q : ℕ) : ℂ) ^ (w : ℂ) = (d : ℂ) ^ (w : ℂ) * (q : ℂ) ^ (w : ℂ) := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.ofReal_mul,
          ← Complex.ofReal_cpow (mul_nonneg hd_real_pos.le (Nat.cast_nonneg q)),
          ← Complex.ofReal_cpow hd_real_pos.le, ← Complex.ofReal_cpow (Nat.cast_nonneg q),
          Real.mul_rpow hd_real_pos.le (Nat.cast_nonneg q), Complex.ofReal_mul]
      have hd_pow_sub : (((d : ℝ) ^ (s : ℝ) : ℝ) : ℂ) / (d : ℂ) ^ (w : ℂ) =
          (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hd_real_pos.le, ← Complex.ofReal_div,
          ← Real.rpow_sub hd_real_pos]
        congr 1
        dsimp [w]
        ring_nf
      have hdw0 : (d : ℂ) ^ (w : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hd_real_pos.le]
        exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hd_real_pos w).ne'
      have hqw0 : (q : ℂ) ^ (w : ℂ) ≠ 0 := by
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hq_pos.le]
        exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos w).ne'
      rw [hpow_mul, hd_cast]
      calc
        riemannZeta (w : ℂ) / ((d : ℂ) ^ (w : ℂ) * (q : ℂ) ^ (w : ℂ)) *
            ((μ q : ℂ) * (((d : ℝ) ^ (s : ℝ) : ℝ) : ℂ))
          = ((((d : ℝ) ^ (s : ℝ) : ℝ) : ℂ) / (d : ℂ) ^ (w : ℂ)) * riemannZeta (w : ℂ) *
              ((μ q : ℂ) / (q : ℂ) ^ (w : ℂ)) := by field_simp [hdw0, hqw0]
        _ = (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) * riemannZeta (w : ℂ) *
              ((μ q : ℂ) / (q : ℂ) ^ (w : ℂ)) := by rw [hd_pow_sub]
  have hsupp : ∀ r ∉ Set.range (fun q : ℕ ↦ d * q), g r = 0 := by
    intro r hr
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [g]
    · have hndvd : ¬ d ∣ r := fun hdr ↦ by
        obtain ⟨q, rfl⟩ := hdr
        exact hr ⟨q, rfl⟩
      simp [g, hr0, hndvd]
  have hsupp_norm : ∀ r ∉ Set.range (fun q : ℕ ↦ d * q), ‖g r‖ = 0 :=
    fun r hr ↦ by rw [hsupp r hr, norm_zero]
  have hinj : Function.Injective (fun q : ℕ ↦ d * q) :=
    mul_right_injective₀ hd_pos.ne'
  have hLsum : LSeriesSummable (fun q : ℕ ↦ (μ q : ℂ)) (w : ℂ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hw_re
  have hLhas : HasSum (LSeries.term (fun q : ℕ ↦ (μ q : ℂ)) (w : ℂ))
      (LSeries (fun q : ℕ ↦ (μ q : ℂ)) (w : ℂ)) := hLsum.LSeriesHasSum
  have hmu_val : riemannZeta (w : ℂ) * LSeries (fun q : ℕ ↦ (μ q : ℂ)) (w : ℂ) = 1 := by
    have h1 := LSeries_one_mul_Lseries_moebius hw_re
    rw [LSeries_one_eq_riemannZeta hw_re] at h1
    exact h1
  have h_has : HasSum h (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) := by
    have hmul := hLhas.mul_left ((((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) * riemannZeta (w : ℂ))
    rw [mul_assoc, hmu_val, mul_one] at hmul
    refine hmul.congr_fun fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [h]
    · dsimp only [h]
      rw [ite_eq_right hq0, LSeries.term_of_ne_zero hq0, mul_assoc]
  have h_norm : Summable (fun q ↦ ‖h q‖) := by
    refine hLsum.norm.mul_left ‖(((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) * riemannZeta (w : ℂ)‖
      |>.congr fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [h]
    · dsimp only [h]
      rw [ite_eq_right hq0, LSeries.term_of_ne_zero hq0]
      simp only [norm_mul]
  refine ⟨(hinj.summable_iff hsupp_norm).mp ?_, (hinj.hasSum_iff hsupp).mp ?_⟩
  · exact h_norm.congr fun q ↦ by dsimp [Function.comp_def]; rw [hterm]
  · exact h_has.congr_fun fun q ↦ by dsimp [Function.comp_def]; rw [hterm]

/-- **Corrected $s$-power divisor expansion**: for `1 ≤ s` and `0 < k`, the function
`n ↦ powDivisorSigma s (-k * s) n` admits an absolutely convergent order-`s` Cohen–Ramanujan
expansion with coefficients `r ↦ ζ((k + 1) s) / r ^ ((k + 1) s)`. -/
theorem hasAbsConvCohenRamanujanExpansion_powDivisorSigma {s : ℕ} (hs : 1 ≤ s)
    {k : ℝ} (hk : 0 < k) :
    HasAbsConvCohenRamanujanExpansion s
      (fun n ↦ (powDivisorSigma s (-k * (s : ℝ)) n : ℂ))
      (fun r ↦ if r = 0 then 0 else
        riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ) /
          ((r : ℂ) ^ (((k + 1) * (s : ℝ) : ℝ) : ℂ))) := by
  intro n hn
  let w : ℝ := (k + 1) * (s : ℝ)
  let Sn := n.divisors.filter (fun d ↦ d ^ s ∣ n)
  let g : ℕ → ℕ → ℂ := fun d r ↦
    if r = 0 then 0
    else if d ∣ r then
      (riemannZeta (w : ℂ) / ((r : ℂ) ^ (w : ℂ))) * ((μ (r / d) : ℂ) * ((d ^ s : ℕ) : ℂ))
    else 0
  have hbranch : ∀ d ∈ Sn,
      Summable (fun r ↦ ‖g d r‖) ∧ HasSum (g d) (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    exact hasSum_divisor_moebius_branch hs hd1 hk
  have hterm_eq : ∀ r : ℕ,
      (if r = 0 then (0 : ℂ) else riemannZeta (w : ℂ) / ((r : ℂ) ^ (w : ℂ))) *
        Complex.cohenRamanujanSum s r n = ∑ d ∈ Sn, g d r := by
    intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [g]
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      rw [ite_eq_right hr0, cohenRamanujanSum_eq_sum_pow_divisors hs hr1 hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [g]
      rw [ite_eq_right hr0]
      split_ifs <;> simp
  have hsum_norm : Summable (fun r : ℕ ↦
      ‖(if r = 0 then (0 : ℂ) else riemannZeta (w : ℂ) / ((r : ℂ) ^ (w : ℂ))) *
        Complex.cohenRamanujanSum s r n‖) := by
    have hfin : Summable (fun r : ℕ ↦ ∑ d ∈ Sn, ‖g d r‖) :=
      summable_sum fun d hd ↦ (hbranch d hd).1
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hfin
    rw [hterm_eq r]
    exact norm_sum_le _ _
  have hhas : HasSum (fun r : ℕ ↦
      (if r = 0 then (0 : ℂ) else riemannZeta (w : ℂ) / ((r : ℂ) ^ (w : ℂ))) *
        Complex.cohenRamanujanSum s r n)
      (powDivisorSigma s (-k * (s : ℝ)) n : ℂ) := by
    have hfin := hasSum_sum (f := g) fun d hd ↦ (hbranch d hd).2
    have hval : ∑ d ∈ Sn, (((d : ℝ) ^ (-k * (s : ℝ)) : ℝ) : ℂ) =
        (powDivisorSigma s (-k * (s : ℝ)) n : ℂ) := by
      rw [powDivisorSigma_apply, ite_eq_right (by omega), Complex.ofReal_sum]
    rw [hval] at hfin
    exact hfin.congr_fun fun r ↦ hterm_eq r
  exact ⟨hsum_norm, hhas⟩

/-- Norm-summability for the corrected divisor-power Cohen–Ramanujan expansion at `n ^ s`. -/
theorem summable_norm_realSigma_div_rpow_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s) {k : ℝ}
    (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    let zetaKS : ℝ := (riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ)).re
    Summable (fun r : ℕ ↦ ‖(if r = 0 then 0 else (zetaKS : ℂ) /
      ((r : ℂ) ^ (((k + 1) * (s : ℝ) : ℝ) : ℂ))) *
        Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ)‖) := by
  intro zetaKS
  have hw : 1 < (k + 1) * (s : ℝ) := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    nlinarith
  have hzeta : (zetaKS : ℂ) = riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ) :=
    ofReal_riemannZeta_re hw
  have h := (hasAbsConvCohenRamanujanExpansion_powDivisorSigma hs hk).summable_norm
    (Nat.one_le_pow s n hn)
  simpa only [hzeta] using h

/-- `HasSum` form of the corrected divisor-power Cohen–Ramanujan expansion: for `1 ≤ s`,
`0 < k`, and `1 ≤ n`, the series `r ↦ (ζ((k+1)s) / r^((k+1)s)) * c_r^s(n^s)` sums to
`realSigma (k * s) n / n ^ (k * s)`. -/
theorem hasSum_realSigma_div_rpow_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s) {k : ℝ} (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    let zetaKS : ℝ := (riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ)).re
    HasSum (fun r : ℕ ↦ (if r = 0 then 0 else (zetaKS : ℂ) /
      ((r : ℂ) ^ (((k + 1) * (s : ℝ) : ℝ) : ℂ))) *
        Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ))
      ((realSigma (k * (s : ℝ)) n / (n : ℝ) ^ (k * (s : ℝ)) : ℝ) : ℂ) := by
  intro zetaKS
  have hw : 1 < (k + 1) * (s : ℝ) := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    nlinarith
  have hzeta : (zetaKS : ℂ) = riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ) :=
    ofReal_riemannZeta_re hw
  have h := (hasAbsConvCohenRamanujanExpansion_powDivisorSigma hs hk).hasSum
    (Nat.one_le_pow s n hn)
  have hpow : powDivisorSigma s (-k * (s : ℝ)) (n ^ s) =
      realSigma (k * (s : ℝ)) n / (n : ℝ) ^ (k * (s : ℝ)) := by
    rw [powDivisorSigma_pow hs, neg_mul, realSigma_neg_eq_div _ hn]
  simpa only [hzeta, hpow] using h

/-- Corrected divisor-power Cohen–Ramanujan expansion (`tsum` form): for `1 ≤ s`, `0 < k`, and
`1 ≤ n`, `realSigma (k * s) n / n ^ (k * s) = ∑' r, (ζ((k+1)s) / r^((k+1)s)) * c_r^s(n^s)`. -/
theorem realSigma_div_rpow_eq_tsum_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s) {k : ℝ} (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    let zetaKS : ℝ := (riemannZeta (((k + 1) * (s : ℝ) : ℝ) : ℂ)).re
    ((realSigma (k * (s : ℝ)) n / (n : ℝ) ^ (k * (s : ℝ)) : ℝ) : ℂ) =
      ∑' r : ℕ, (if r = 0 then 0 else (zetaKS : ℂ) /
        ((r : ℂ) ^ (((k + 1) * (s : ℝ) : ℝ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ) :=
  (hasSum_realSigma_div_rpow_cohenRamanujanSum hs hk hn).tsum_eq.symm

/-- Natural-number-exponent specialization of `realSigma_div_rpow_eq_tsum_cohenRamanujanSum`:
for `1 ≤ s`, `1 ≤ k`, and `1 ≤ n`,
`σ_{k*s}(n) / n^(k*s) = ∑' r, (ζ((k+1)*s) / r^((k+1)*s)) * c_r^s(n^s)`. -/
theorem sigma_div_pow_eq_tsum_cohenRamanujanSum {s k n : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    (ArithmeticFunction.sigma (k * s) n : ℂ) / ((n ^ (k * s) : ℕ) : ℂ) =
      ∑' r : ℕ, (if r = 0 then 0 else
        riemannZeta (((k + 1) * s : ℕ) : ℂ) / ((r : ℂ) ^ (((k + 1) * s : ℕ) : ℂ))) *
          Complex.cohenRamanujanSum s r ((n ^ s : ℕ) : ℤ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := realSigma_div_rpow_eq_tsum_cohenRamanujanSum hs hkpos hn
  have hw : 1 < (((k + 1) * s : ℕ) : ℝ) := by
    have hks : 1 < (k + 1) * s := by nlinarith
    exact_mod_cast hks
  have hcast_exp : ((((k : ℝ) + 1) * (s : ℝ) : ℝ) : ℂ) = (((k + 1) * s : ℕ) : ℂ) := by
    push_cast
    rfl
  have hzeta : ((riemannZeta (((k + 1) * s : ℕ) : ℂ)).re : ℂ) =
      riemannZeta (((k + 1) * s : ℕ) : ℂ) := by
    have heq : (((((k + 1) * s : ℕ) : ℝ) : ℂ)) = (((k + 1) * s : ℕ) : ℂ) := by
      rw [Complex.ofReal_natCast]
    rw [← heq]
    exact ofReal_riemannZeta_re hw
  have hlhs : ((realSigma ((k : ℝ) * (s : ℝ)) n / (n : ℝ) ^ ((k : ℝ) * (s : ℝ)) : ℝ) : ℂ) =
      (ArithmeticFunction.sigma (k * s) n : ℂ) / ((n ^ (k * s) : ℕ) : ℂ) := by
    have hmul : (k : ℝ) * (s : ℝ) = ((k * s : ℕ) : ℝ) := by push_cast; rfl
    rw [hmul, realSigma_natCast, Real.rpow_natCast, Nat.cast_pow]
    push_cast
    rfl
  rw [hlhs] at h
  dsimp only at h
  rw [hcast_exp, hzeta] at h
  exact h

end DivisorExpansion

/-! ### Jordan-Totient Cohen–Ramanujan Expansion -/

section JordanExpansion

private lemma one_sub_prime_factor_eq_div_real {s : ℕ} {a : ℝ} (ha : 0 < a) {p : ℕ}
    (hp : p.Prime) (n : ℕ) :
    let sa : ℝ := (s : ℝ) + a
    (1 : ℝ) + (-1 : ℝ) * ((if p ^ s ∣ n then (p : ℝ) ^ (s : ℝ) - 1 else -1) /
      ((p : ℝ) ^ sa - 1)) =
      (1 - (p : ℝ) ^ (-sa))⁻¹ * (if p ^ s ∣ n then 1 - (p : ℝ) ^ (-a) else 1) := by
  intro sa
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hsa_pos : 0 < sa := by
    dsimp [sa]
    positivity
  have hden1 : (p : ℝ) ^ sa - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_rpow hp1 hsa_pos)).ne'
  have hden2 : 1 - (p : ℝ) ^ (-sa) ≠ 0 :=
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hsa_pos))).ne'
  have hmul_sa : (p : ℝ) ^ sa = (p : ℝ) ^ (s : ℝ) * (p : ℝ) ^ a :=
    Real.rpow_add hp_pos (s : ℝ) a
  have hinv_sa : (p : ℝ) ^ (-sa) = ((p : ℝ) ^ sa)⁻¹ := Real.rpow_neg hp_pos.le sa
  have hinv_a : (p : ℝ) ^ (-a) = ((p : ℝ) ^ a)⁻¹ := Real.rpow_neg hp_pos.le a
  have hpa0 : (p : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hp_pos a).ne'
  have hpsa0 : (p : ℝ) ^ sa ≠ 0 := (Real.rpow_pos_of_pos hp_pos sa).ne'
  by_cases hdvd : p ^ s ∣ n
  · rw [ite_eq_left hdvd, ite_eq_left hdvd, hinv_sa, hinv_a]
    field_simp [hden1, hden2, hpa0, hpsa0]
    rw [hmul_sa]
    ring
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, hinv_sa]
    field_simp [hden1, hden2, hpsa0]
    ring

private lemma euler_factor_powJordan {s : ℕ} {a : ℝ} (ha : 0 < a) (n : ℕ)
    (p : Nat.Primes) :
    let sa : ℝ := (s : ℝ) + a
    (1 : ℂ) + (μ (p : ℕ) : ℂ) * Complex.cohenRamanujanSum s p n /
        (realJordanTotient sa p : ℂ) =
      (1 - (p : ℂ) ^ (-(sa : ℂ)))⁻¹ *
        (if (p : ℕ) ^ s ∣ n then ((1 - (p : ℝ) ^ (-a) : ℝ) : ℂ) else 1) := by
  intro sa
  have hcr : Complex.cohenRamanujanSum s (p : ℕ) n =
      if (p : ℕ) ^ s ∣ n then ((p : ℂ) ^ (s : ℂ) - 1) else -1 := by
    rw [Complex.cohenRamanujanSum_prime p.2 n]
    have hiff : ((p ^ s : ℕ) : ℤ) ∣ (n : ℤ) ↔ (p : ℕ) ^ s ∣ n := Int.natCast_dvd_natCast
    by_cases hdvd : (p : ℕ) ^ s ∣ n
    · rw [ite_eq_left (hiff.mpr hdvd), ite_eq_left hdvd, Nat.cast_pow, Complex.cpow_natCast]
    · rw [ite_eq_right (mt hiff.mp hdvd), ite_eq_right hdvd]
  have hcast_lhs : (1 : ℂ) + (μ (p : ℕ) : ℂ) * Complex.cohenRamanujanSum s p n /
      (realJordanTotient sa p : ℂ) =
      (((1 : ℝ) + (-1 : ℝ) * ((if (p : ℕ) ^ s ∣ n then ((p : ℝ) ^ (s : ℝ) - 1) else -1) /
        ((p : ℝ) ^ sa - 1)) : ℝ) : ℂ) := by
    rw [hcr, ArithmeticFunction.moebius_apply_prime p.2, realJordanTotient_prime sa p.2]
    have hps_cast : ((p : ℂ) ^ (s : ℂ)) = (((p : ℝ) ^ (s : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast s,
        ← Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ))]
    rw [hps_cast]
    by_cases hdvd : (p : ℕ) ^ s ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      push_cast
      ring
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]
      push_cast
      ring
  have hcast_rhs : (1 - (p : ℂ) ^ (-(sa : ℂ)))⁻¹ *
      (if (p : ℕ) ^ s ∣ n then ((1 - (p : ℝ) ^ (-a) : ℝ) : ℂ) else 1) =
      (((1 - (p : ℝ) ^ (-sa))⁻¹ * (if (p : ℕ) ^ s ∣ n then 1 - (p : ℝ) ^ (-a) else 1) : ℝ) :
        ℂ) := by
    have hpsa_cast : (p : ℂ) ^ (-(sa : ℂ)) = (((p : ℝ) ^ (-sa) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ))]
    rw [hpsa_cast]
    by_cases hdvd : (p : ℕ) ^ s ∣ n
    · rw [ite_eq_left hdvd, ite_eq_left hdvd]
      push_cast
      rfl
    · rw [ite_eq_right hdvd, ite_eq_right hdvd]
      push_cast
      rfl
  rw [hcast_lhs, hcast_rhs, one_sub_prime_factor_eq_div_real ha p.2 n]

private lemma hasProd_localFactor_powJordan {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) (a : ℝ) :
    HasProd (fun p : Nat.Primes ↦
      if (p : ℕ) ^ s ∣ n then ((1 - (p : ℝ) ^ (-a) : ℝ) : ℂ) else 1)
      (powJordanFactor s a n : ℂ) := by
  let S : Finset Nat.Primes :=
    (n.primeFactors.filter (fun p ↦ p ^ s ∣ n)).preimage Subtype.val Subtype.coe_injective.injOn
  have hsupp : ∀ p : Nat.Primes, p ∉ S →
      (if (p : ℕ) ^ s ∣ n then ((1 - (p : ℝ) ^ (-a) : ℝ) : ℂ) else 1) = 1 := by
    intro p hp
    have hndvd : ¬ (p : ℕ) ^ s ∣ n := fun hpow ↦ hp <| by
      refine Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨?_, hpow⟩)
      exact Nat.mem_primeFactors.mpr ⟨p.2, (dvd_pow_self (p : ℕ) (by omega)).trans hpow, by omega⟩
    exact ite_eq_right hndvd
  have hprod : ∏ p ∈ S, (if (p : ℕ) ^ s ∣ n then ((1 - (p : ℝ) ^ (-a) : ℝ) : ℂ) else 1) =
      (powJordanFactor s a n : ℂ) := by
    rw [powJordanFactor_apply, ite_eq_right (by omega), Complex.ofReal_prod]
    refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) (fun _ hp ↦ Finset.mem_preimage.mp hp)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact ⟨⟨p, hp_prime⟩, Finset.mem_preimage.mpr hp, rfl⟩
    · rw [ite_eq_left (Finset.mem_filter.mp (Finset.mem_preimage.mp hp)).2]
  rw [← hprod]
  exact hasProd_prod_of_ne_finset_one hsupp

/-- $s$-power Jordan-factor expansion: for `1 ≤ s` and `0 < a`, the function
`n ↦ powJordanFactor s a n` admits an absolutely convergent order-`s` Cohen–Ramanujan expansion
with coefficients `q ↦ μ(q) / (ζ(s + a) * J_{s + a}(q))`. -/
theorem hasAbsConvCohenRamanujanExpansion_powJordanFactor {s : ℕ} (hs : 1 ≤ s)
    {a : ℝ} (ha : 0 < a) :
    HasAbsConvCohenRamanujanExpansion s
      (fun n ↦ (powJordanFactor s a n : ℂ))
      (fun q ↦ if q = 0 then 0 else
        (μ q : ℂ) / (riemannZeta (((s : ℝ) + a : ℝ) : ℂ) *
          (realJordanTotient ((s : ℝ) + a) q : ℂ))) := by
  intro n hn
  let sa : ℝ := (s : ℝ) + a
  have hsa : 1 < sa := by
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
    dsimp [sa]
    linarith
  have hsa_re : 1 < (sa : ℂ).re := by simpa using hsa
  have hzeta_ne : riemannZeta (sa : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hsa_re
  let F : ℕ → ℂ := fun q ↦
    if q = 0 then 0
    else (μ q : ℂ) * Complex.cohenRamanujanSum s q n / (realJordanTotient sa q : ℂ)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = 1 := by
    simp [F, Complex.cohenRamanujanSum_one_middle hs]
  have hFmul : ∀ {m k : ℕ}, Nat.Coprime m k → F (m * k) = F m * F k := by
    intro m k hmk
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [F]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [F]
    dsimp only [F]
    rw [ite_eq_right (mul_ne_zero hm0 hk0), ite_eq_right hm0, ite_eq_right hk0,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmk, Int.cast_mul,
      Complex.cohenRamanujanSum_mul_of_coprime hmk n, realJordanTotient_mul_of_coprime sa hmk,
      Complex.ofReal_mul]
    ring
  let C : ℝ := (n : ℝ) * ArithmeticFunction.powDivisorCount s n * (riemannZeta (sa : ℂ)).re
  have hF_norm_le : ∀ q : ℕ, ‖F q‖ ≤ C * (if q = 0 then (0 : ℝ) else (q : ℝ) ^ (-sa)) := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [F]
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hj_pos : 0 < realJordanTotient sa q :=
        realJordanTotient_pos (zero_lt_one.trans hsa) hq1
      have hcr_le : ‖Complex.cohenRamanujanSum s q n‖ ≤
          (n : ℝ) * ArithmeticFunction.powDivisorCount s n :=
        norm_cohenRamanujanSum_le_mul_powDivisorCount hs hn q
      have hmu_le : |(μ q : ℝ)| ≤ 1 := by
        have hsq : μ q ^ 2 ≤ 1 := by
          rw [ArithmeticFunction.moebius_sq]
          split_ifs <;> norm_num
        exact_mod_cast (abs_le.mpr ⟨by nlinarith, by nlinarith⟩ : |μ q| ≤ 1)
      have hj_le : 1 / realJordanTotient sa q ≤ (riemannZeta (sa : ℂ)).re / (q : ℝ) ^ sa :=
        inv_realJordanTotient_le hsa hq1
      dsimp only [F]
      rw [ite_eq_right hq0, ite_eq_right hq0, norm_div, norm_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_of_nonneg hj_pos.le, div_eq_mul_inv, ← one_div]
      calc
        |(μ q : ℝ)| * ‖Complex.cohenRamanujanSum s q n‖ * (1 / realJordanTotient sa q)
          ≤ 1 * ((n : ℝ) * ArithmeticFunction.powDivisorCount s n) *
              ((riemannZeta (sa : ℂ)).re / (q : ℝ) ^ sa) := by
            refine mul_le_mul (mul_le_mul hmu_le hcr_le (norm_nonneg _) zero_le_one) hj_le
              (by positivity) (by positivity)
        _ = C * (q : ℝ) ^ (-sa) := by
            rw [Real.rpow_neg (Nat.cast_nonneg q)]
            dsimp [C]
            ring
  have hF_sum_norm : Summable (fun q : ℕ ↦ ‖F q‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_norm_le
      ((summable_one_div_rpow_of_one_lt hsa).mul_left C)
  have hterm_rel : ∀ q : ℕ,
      (if q = 0 then (0 : ℂ) else (μ q : ℂ) / (riemannZeta (sa : ℂ) *
        (realJordanTotient sa q : ℂ))) * Complex.cohenRamanujanSum s q n =
        (riemannZeta (sa : ℂ))⁻¹ * F q := by
    intro q
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [F]
    · dsimp only [F]
      rw [ite_eq_right hq0, ite_eq_right hq0]
      ring
  have hsum_norm : Summable (fun q : ℕ ↦
      ‖(if q = 0 then (0 : ℂ) else (μ q : ℂ) / (riemannZeta (sa : ℂ) *
        (realJordanTotient sa q : ℂ))) * Complex.cohenRamanujanSum s q n‖) := by
    refine (hF_sum_norm.mul_left ‖(riemannZeta (sa : ℂ))⁻¹‖).congr fun q ↦ ?_
    rw [hterm_rel q, norm_mul]
  have hep := EulerProduct.eulerProduct_hasProd hF1 hFmul hF_sum_norm hF0
  have hp_tsum : ∀ p : Nat.Primes, (∑' e : ℕ, F ((p : ℕ) ^ e)) =
      (1 : ℂ) + (μ (p : ℕ) : ℂ) * Complex.cohenRamanujanSum s p n /
        (realJordanTotient sa p : ℂ) := by
    intro p
    have hzero : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → F ((p : ℕ) ^ e) = 0 := by
      intro e he
      have he0 : e ≠ 0 := fun h ↦ he (by simp [h])
      have he1 : e ≠ 1 := fun h ↦ he (by simp [h])
      dsimp only [F]
      rw [ite_eq_right (pow_ne_zero e p.2.ne_zero),
        ArithmeticFunction.moebius_apply_prime_pow p.2 he0, ite_eq_right he1, Int.cast_zero,
        zero_mul, zero_div]
    rw [tsum_eq_sum hzero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one, hF1]
    dsimp only [F]
    rw [ite_eq_right p.2.ne_zero]
  have hprod_target : HasProd (fun p : Nat.Primes ↦
      (1 : ℂ) + (μ (p : ℕ) : ℂ) * Complex.cohenRamanujanSum s p n /
        (realJordanTotient sa p : ℂ))
      (riemannZeta (sa : ℂ) * (powJordanFactor s a n : ℂ)) := by
    have hmul := (riemannZeta_eulerProduct_hasProd hsa_re).mul
      (hasProd_localFactor_powJordan hs hn a)
    exact hmul.congr_fun fun p ↦ euler_factor_powJordan ha n p
  have hhep_eq : HasProd (fun p : Nat.Primes ↦
      (1 : ℂ) + (μ (p : ℕ) : ℂ) * Complex.cohenRamanujanSum s p n /
        (realJordanTotient sa p : ℂ)) (∑' q : ℕ, F q) :=
    hep.congr_fun fun p ↦ (hp_tsum p).symm
  have htsum_F : ∑' q : ℕ, F q = riemannZeta (sa : ℂ) * (powJordanFactor s a n : ℂ) :=
    hhep_eq.unique hprod_target
  have hhas_F : HasSum F (riemannZeta (sa : ℂ) * (powJordanFactor s a n : ℂ)) :=
    htsum_F ▸ hF_sum_norm.of_norm.hasSum
  have hhas : HasSum (fun q : ℕ ↦
      (if q = 0 then (0 : ℂ) else (μ q : ℂ) / (riemannZeta (sa : ℂ) *
        (realJordanTotient sa q : ℂ))) * Complex.cohenRamanujanSum s q n)
      (powJordanFactor s a n : ℂ) := by
    have hmul := hhas_F.mul_left (riemannZeta (sa : ℂ))⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hzeta_ne, one_mul] at hmul
    exact hmul.congr_fun fun q ↦ hterm_rel q
  exact ⟨hsum_norm, hhas⟩

private lemma jordanCoeff_natCast (s k q : ℕ) :
    (if q = 0 then (0 : ℂ) else (μ q : ℂ) / (riemannZeta (((s : ℝ) + (k : ℝ) : ℝ) : ℂ) *
      (realJordanTotient ((s : ℝ) + (k : ℝ)) q : ℂ))) =
      if q = 0 then 0 else (μ q : ℂ) / (riemannZeta ((s + k : ℕ) : ℂ) *
        (ArithmeticFunction.jordanTotient (s + k) q : ℂ)) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · rw [ite_eq_right hq0, ite_eq_right hq0]
    have hsk_c : (((s : ℝ) + (k : ℝ) : ℝ) : ℂ) = ((s + k : ℕ) : ℂ) := by push_cast; rfl
    have hsk_r : (s : ℝ) + (k : ℝ) = ((s + k : ℕ) : ℝ) := by push_cast; rfl
    rw [hsk_c, hsk_r, realJordanTotient_natCast, Complex.ofReal_natCast]

/-- Norm-summability for the real-exponent Jordan-totient Cohen–Ramanujan expansion. -/
theorem summable_norm_realJordanTotient_div_rpow_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s)
    {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun q : ℕ ↦
      ‖(if q = 0 then 0 else (μ q : ℂ) / (riemannZeta (((s : ℝ) + k : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖) :=
  (hasAbsConvCohenRamanujanExpansion_powJordanFactor hs hk).summable_norm (Nat.one_le_pow s n hn)

/-- `HasSum` form of the real-exponent Jordan-totient Cohen–Ramanujan expansion. -/
theorem hasSum_realJordanTotient_div_rpow_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s)
    {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      (if q = 0 then 0 else (μ q : ℂ) / (riemannZeta (((s : ℝ) + k : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ))
      ((realJordanTotient k n / (n : ℝ) ^ k : ℝ) : ℂ) := by
  have h := (hasAbsConvCohenRamanujanExpansion_powJordanFactor hs hk).hasSum
    (Nat.one_le_pow s n hn)
  rw [powJordanFactor_pow hs] at h
  exact h

/-- Real-exponent Jordan-totient Cohen–Ramanujan expansion (`tsum` form):
for `1 ≤ s`, `0 < k`, and `1 ≤ n`,
`J_k(n) / n ^ k = ∑' q, (μ(q) / (ζ(s + k) * J_{s+k}(q))) * c_q^s(n^s)`. -/
theorem realJordanTotient_div_rpow_eq_tsum_cohenRamanujanSum {s : ℕ} (hs : 1 ≤ s)
    {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 1 ≤ n) :
    ((realJordanTotient k n / (n : ℝ) ^ k : ℝ) : ℂ) =
      ∑' q : ℕ, (if q = 0 then 0 else (μ q : ℂ) / (riemannZeta (((s : ℝ) + k : ℝ) : ℂ) *
        (realJordanTotient ((s : ℝ) + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) :=
  (hasSum_realJordanTotient_div_rpow_cohenRamanujanSum hs hk hn).tsum_eq.symm

/-- Norm-summability for the natural-exponent Jordan-totient Cohen–Ramanujan expansion. -/
theorem summable_norm_jordanTotient_div_pow_cohenRamanujanSum {s k n : ℕ} (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    Summable (fun q : ℕ ↦
      ‖(if q = 0 then 0 else (μ q : ℂ) / (riemannZeta ((s + k : ℕ) : ℂ) *
        (ArithmeticFunction.jordanTotient (s + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ)‖) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := summable_norm_realJordanTotient_div_rpow_cohenRamanujanSum hs hkpos hn
  simpa only [jordanCoeff_natCast] using h

/-- `HasSum` form of the natural-exponent Jordan-totient Cohen–Ramanujan expansion:
for `1 ≤ s`, `1 ≤ k`, and `1 ≤ n`,
`∑_{q ≥ 1} (μ(q) / (ζ(s + k) * J_{s + k}(q))) * c_q^s(n^s) = J_k(n) / n^k`. -/
theorem hasSum_jordanTotient_div_pow_cohenRamanujanSum {s k n : ℕ} (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    HasSum (fun q : ℕ ↦
      (if q = 0 then 0 else (μ q : ℂ) / (riemannZeta ((s + k : ℕ) : ℂ) *
        (ArithmeticFunction.jordanTotient (s + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ))
      ((ArithmeticFunction.jordanTotient k n : ℂ) / ((n ^ k : ℕ) : ℂ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := hasSum_realJordanTotient_div_rpow_cohenRamanujanSum hs hkpos hn
  have hrhs : ((realJordanTotient (k : ℝ) n / (n : ℝ) ^ (k : ℝ) : ℝ) : ℂ) =
      (ArithmeticFunction.jordanTotient k n : ℂ) / ((n ^ k : ℕ) : ℂ) := by
    rw [realJordanTotient_natCast, Real.rpow_natCast, Nat.cast_pow]
    push_cast
    rfl
  simpa only [jordanCoeff_natCast, hrhs] using h

/-- Natural-exponent Jordan-totient Cohen–Ramanujan expansion (`tsum` form):
for `1 ≤ s`, `1 ≤ k`, and `1 ≤ n`,
`J_k(n) / n^k = ∑' q, (μ(q) / (ζ(s + k) * J_{s + k}(q))) * c_q^s(n^s)`. -/
theorem jordanTotient_div_pow_eq_tsum_cohenRamanujanSum {s k n : ℕ} (hs : 1 ≤ s)
    (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (ArithmeticFunction.jordanTotient k n : ℂ) / ((n ^ k : ℕ) : ℂ) =
      ∑' q : ℕ, (if q = 0 then 0 else (μ q : ℂ) / (riemannZeta ((s + k : ℕ) : ℂ) *
        (ArithmeticFunction.jordanTotient (s + k) q : ℂ))) *
          Complex.cohenRamanujanSum s q ((n ^ s : ℕ) : ℤ) :=
  (hasSum_jordanTotient_div_pow_cohenRamanujanSum hs hk hn).tsum_eq.symm

end JordanExpansion

end Papers.arxiv_2303_09363
