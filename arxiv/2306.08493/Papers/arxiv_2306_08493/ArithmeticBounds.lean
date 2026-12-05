module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08493.Characters

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-!
# Arithmetic Bounds for Prime Divisors, Totients, and Primitive Characters over $\mathbb{F}_q[T]$

Quantitative upper and lower bounds under standard Lean axioms for polynomial prime divisor
counts $\omega(R)$, logarithmic-derivative prime sums $\sum_{P \mid R} \deg(P) / (|P| - 1)$,
divisor-count bounds $2^{\omega(R)} \ll_\varepsilon |R|^\varepsilon$, Euler totients $\phi(R)$,
primitive Dirichlet character counts $\phi^*(R)$, and the combined off-diagonal arithmetic factor
$2^{\omega(R)} |R|^{1/2} \deg(R) / \phi^*(R)$ over a finite field $\mathbb{F}_q$.

## Main declarations

* `Papers.arxiv_2306_08493.logBaseQ`, `Papers.arxiv_2306_08493.logBaseQ_def`,
  `Papers.arxiv_2306_08493.logBaseQ_polyNorm_of_monic`,
  `Papers.arxiv_2306_08493.logBaseQ_logBaseQ_polyNorm_pos`,
  `Papers.arxiv_2306_08493.one_lt_logBaseQ_logBaseQ_polyNorm`: base-$q$ real logarithm
  $\log_q(x) = \log x / \log q$ and evaluations on polynomial norms $|R| = q^{\deg(R)}$.
* `Papers.arxiv_2306_08493.sum_deg_div_polyNorm_sub_one_le_log_of_two_le`,
  `Papers.arxiv_2306_08493.sum_deg_div_polyNorm_sub_one_le_log_add_two`,
  `Papers.arxiv_2306_08493.not_exists_const_sum_deg_div_polyNorm_sub_one_le_log`: sharp
  repaired prime-divisor sum bound $\le 9 \log \omega(R)$ for $\omega(R) \ge 2$, unconditional
  bound $\le 9 \log(\omega(R) + 2)$ for all monic $R$, and prime-power counterexample over
  $\mathbb{F}_3[T]$ when $\omega(R) = 1$.
* `Papers.arxiv_2306_08493.polyOmega_le_eight_mul_log_div_log_log`,
  `Papers.arxiv_2306_08493.exists_polyOmega_le_log_div_log_log`,
  `Papers.arxiv_2306_08493.exists_two_pow_polyOmega_le_rpow`: universal $q$-independent bound
  $\omega(R) \le 8 \log_q |R| / \log_q \log_q |R|$ for $\deg(R) > 1$ and sub-polynomial growth
  $2^{\omega(R)} \le C_\varepsilon |R|^\varepsilon$.
* `Papers.arxiv_2306_08493.polyNorm_div_log_log_le_polyTotient`,
  `Papers.arxiv_2306_08493.polyTotient_div_log_log_le_polyPrimitiveTotient`,
  `Papers.arxiv_2306_08493.polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd`: explicit
  lower bounds $\phi(R) \ge e^{-4} |R| / \log_q \log_q |R|$ and
  $\phi^*(R) \ge e^{-10} \phi(R) / \log_q \log_q |R|$ for $\deg(R) > q$ (with $q \ge 3$ for
  $\phi^*(R)$).
* `Papers.arxiv_2306_08493.exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le`
  (and `exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le_of_odd`): off-diagonal
  error bound
  $2^{\omega(R)} |R|^{1/2} \deg(R) / \phi^*(R) \le C_\varepsilon |R|^{\varepsilon - 1/2}$.

## Source correspondence

* `main.tex`, Section 2 & Section 3:
  * Lemma 2.4 `\thlabel{Omegaboundsum}` (lines 240–245):
    `sum_deg_div_polyNorm_sub_one_le_log_of_two_le`,
    `exists_sum_deg_div_polyNorm_sub_one_le_log_of_two_le`,
    `sum_deg_div_polyNorm_sub_one_le_log_add_two`,
    `exists_sum_deg_div_polyNorm_sub_one_le_log_add_two`,
    `not_exists_const_sum_deg_div_polyNorm_sub_one_le_log`.
  * Lemma 2.5 `\thlabel{omegabound}` (lines 247–253):
    `polyOmega_le_eight_mul_log_div_log_log`, `exists_polyOmega_le_log_div_log_log`.
  * Lemma 2.6 `\thlabel{2omega(R)result}`, eq. (2.6) (lines 260–264):
    `exists_two_pow_polyOmega_le_rpow`.
  * Lemma 2.7 `\thlabel{phi(R)bound}` (lines 266–271):
    `polyNorm_div_log_log_le_polyTotient`, `exists_polyNorm_div_log_log_le_polyTotient`.
  * Lemma 2.8 `\thlabel{phi*(R)bound}` (lines 273–278):
    `polyTotient_mul_prod_le_polyPrimitiveTotient`,
    `polyTotient_div_log_log_le_polyPrimitiveTotient`,
    `polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd`,
    `exists_polyTotient_div_log_log_le_polyPrimitiveTotient`,
    `exists_polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd`.
  * Lemma 3.5 `\thlabel{arithmeticbound}` (lines 408–436):
    `exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le`,
    `exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le_of_odd`.

## Formalization Notes

* In `arXiv:2306.08493v1`, Lemma 2.4 (`\thlabel{Omegaboundsum}`, lines 240–245) states
  $\sum_{P \mid R} \deg(P) / (|P| - 1) \ll \log \omega(R)$ for all monic $R \in \mathbb{F}_q[T]$.
  When $\omega(R) = 1$, $\log \omega(R) = \log 1 = 0$ whereas the sum over the unique monic
  irreducible divisor of $R$ is strictly positive; in particular, over $\mathbb{F}_3[T]$ ($q = 3$
  odd), the monic prime powers $R = T^k$ ($k \ge 1$) have arbitrarily large degree $k$ while
  $\omega(T^k) = 1$ and $\sum_{P \mid T^k} \deg(P) / (|P| - 1) = 1 / 2 > 0$
  (`not_exists_const_sum_deg_div_polyNorm_sub_one_le_log`). For $\omega(R) \ge 2$ the bound holds
  with explicit constant $9$ (`sum_deg_div_polyNorm_sub_one_le_log_of_two_le`), and for all monic
  $R$ shifting the argument gives $\le 9 \log(\omega(R) + 2)$
  (`sum_deg_div_polyNorm_sub_one_le_log_add_two`).
* Section 2 (line 190) assumes throughout that $q$ is a power of an odd prime, which implies
  $q \ge 3$ (`three_le_natCard_of_odd`). Lemmas 2.8 and 3.5 make $3 \le q$ (or `Odd q`) explicit,
  as at $q = 2$ a linear prime dividing $R$ to exact exponent $1$ forces $\phi^*(R) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Base-$q$ Logarithm and Prime-Divisor Degree Preliminaries -/

section LogBaseQ

/-- Base-$q$ real logarithm $\log_q(x) = \log x / \log q$ associated to a type `Fq` of
cardinality $q = \mathrm{card}(Fq)$. -/
noncomputable def logBaseQ (Fq : Type*) (x : ℝ) : ℝ :=
  Real.log x / Real.log (Nat.card Fq : ℝ)

/-- Definitional unfolding of `logBaseQ`. -/
theorem logBaseQ_def (Fq : Type*) (x : ℝ) :
    logBaseQ Fq x = Real.log x / Real.log (Nat.card Fq : ℝ) := rfl

/-- For any finite field `Fq`, `Real.log (Nat.card Fq : ℝ)` is strictly positive. -/
theorem log_natCard_pos (Fq : Type*) [Field Fq] [Finite Fq] :
    0 < Real.log (Nat.card Fq : ℝ) := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  exact Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.card Fq))

@[simp, grind =]
theorem logBaseQ_one (Fq : Type*) : logBaseQ Fq 1 = 0 := by
  simp [logBaseQ_def]

@[simp, grind =]
theorem logBaseQ_natCard (Fq : Type*) [Field Fq] [Finite Fq] :
    logBaseQ Fq (Nat.card Fq : ℝ) = 1 :=
  div_self (log_natCard_pos Fq).ne'

/-- Every finite field of odd cardinality has at least `3` elements. -/
theorem three_le_natCard_of_odd {Fq : Type*} [Field Fq] [Finite Fq]
    (hodd : Odd (Nat.card Fq)) : 3 ≤ Nat.card Fq := by
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  obtain ⟨k, hk⟩ := hodd; omega

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- `logBaseQ Fq x` is nonnegative for `1 ≤ x`. -/
theorem logBaseQ_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logBaseQ Fq x :=
  div_nonneg (Real.log_nonneg hx) (log_natCard_pos Fq).le

/-- `logBaseQ Fq x` is strictly positive for `1 < x`. -/
theorem logBaseQ_pos {x : ℝ} (hx : 1 < x) : 0 < logBaseQ Fq x :=
  div_pos (Real.log_pos hx) (log_natCard_pos Fq)

/-- `1 < logBaseQ Fq x` whenever `(Nat.card Fq : ℝ) < x`. -/
theorem one_lt_logBaseQ {x : ℝ} (hx : (Nat.card Fq : ℝ) < x) : 1 < logBaseQ Fq x := by
  rw [logBaseQ_def, one_lt_div (log_natCard_pos Fq)]
  exact Real.log_lt_log (Nat.cast_pos.mpr Nat.card_pos) hx

/-- Monotonicity of `logBaseQ Fq` on `(0, ∞)`. -/
theorem logBaseQ_le_logBaseQ {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logBaseQ Fq x ≤ logBaseQ Fq y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (log_natCard_pos Fq).le

/-- For nonzero `R : Fq[X]`, `logBaseQ Fq (polyNorm R) = R.natDegree`. -/
theorem logBaseQ_polyNorm_of_ne_zero {R : Fq[X]} (hR : R ≠ 0) :
    logBaseQ Fq (Polynomial.polyNorm R : ℝ) = (R.natDegree : ℝ) := by
  rw [logBaseQ_def, Polynomial.polyNorm_of_ne_zero hR, Nat.cast_pow, Real.log_pow,
    mul_div_cancel_right₀ _ (log_natCard_pos Fq).ne']

/-- For monic `R : Fq[X]`, `logBaseQ Fq (polyNorm R) = R.natDegree`. -/
theorem logBaseQ_polyNorm_of_monic {R : Fq[X]} (hR : R.Monic) :
    logBaseQ Fq (Polynomial.polyNorm R : ℝ) = (R.natDegree : ℝ) :=
  logBaseQ_polyNorm_of_ne_zero hR.ne_zero

/-- Strict positivity `0 < logBaseQ Fq (logBaseQ Fq (polyNorm R))` for monic `R` with
`1 < R.natDegree`. -/
theorem logBaseQ_logBaseQ_polyNorm_pos {R : Fq[X]} (hR : R.Monic) (hd : 1 < R.natDegree) :
    0 < logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) := by
  rw [logBaseQ_polyNorm_of_monic hR]; exact logBaseQ_pos (by exact_mod_cast hd)

/-- Strict lower bound `1 < logBaseQ Fq (logBaseQ Fq (polyNorm R))` for monic `R` with
`Nat.card Fq < R.natDegree`. -/
theorem one_lt_logBaseQ_logBaseQ_polyNorm {R : Fq[X]} (hR : R.Monic)
    (hd : Nat.card Fq < R.natDegree) :
    1 < logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) := by
  rw [logBaseQ_polyNorm_of_monic hR]; exact one_lt_logBaseQ (by exact_mod_cast hd)

end LogBaseQ

section IrredDivisorPrelims

private theorem prod_dvd_of_subset_monicIrredDivisors {Fq : Type*} [Field Fq] {R : Fq[X]}
    {S : Finset Fq[X]} (hS : S ⊆ monicIrredDivisors R) :
    (∏ P ∈ S, P).Monic ∧ (∏ P ∈ S, P) ∣ R := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨monic_one, one_dvd R⟩
  | insert P T hPT ih =>
    have hPR := hS (Finset.mem_insert_self P T)
    have hTR : T ⊆ monicIrredDivisors R := fun Q hQ ↦ hS (Finset.mem_insert_of_mem hQ)
    obtain ⟨hR0, hPm, hPi, hPdvd⟩ := mem_monicIrredDivisors_iff.mp hPR
    obtain ⟨hTm, hTdvd⟩ := ih hTR
    rw [Finset.prod_insert hPT]
    have hcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right fun Q hQ ↦ by
      obtain ⟨hQm, hQi, _⟩ := (mem_monicIrredDivisors hR0).mp (hTR hQ)
      refine (Irreducible.coprime_iff_not_dvd hPi).mpr fun hdvd ↦ hPT ?_
      exact Polynomial.eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd) ▸ hQ
    exact ⟨hPm.mul hTm, hcop.mul_dvd hPdvd hTdvd⟩

private theorem sum_natDegree_le_of_subset_monicIrredDivisors {Fq : Type*} [Field Fq]
    {R : Fq[X]} (hR : R ≠ 0) {S : Finset Fq[X]} (hS : S ⊆ monicIrredDivisors R) :
    ∑ P ∈ S, P.natDegree ≤ R.natDegree := by
  obtain ⟨_, hdvd⟩ := prod_dvd_of_subset_monicIrredDivisors hS
  have hm : ∀ P ∈ S, P.Monic := fun P hP ↦ ((mem_monicIrredDivisors hR).mp (hS hP)).1
  rw [← Polynomial.natDegree_prod_of_monic S (fun P ↦ P) hm]
  exact Polynomial.natDegree_le_of_dvd hdvd hR

/-- For any polynomial `R : Fq[X]`, the number of distinct monic irreducible factors `polyOmega R`
is at most `R.natDegree`. -/
theorem polyOmega_le_natDegree {Fq : Type*} [Field Fq] (R : Fq[X]) :
    polyOmega R ≤ R.natDegree := by
  by_cases hR : R = 0
  · simp [hR]
  · rw [polyOmega_def]
    calc (monicIrredDivisors R).card
      _ = ∑ _P ∈ monicIrredDivisors R, 1 := by simp
      _ ≤ ∑ P ∈ monicIrredDivisors R, P.natDegree := Finset.sum_le_sum fun P hP ↦
          ((mem_monicIrredDivisors hR).mp hP).2.1.natDegree_pos
      _ ≤ R.natDegree := sum_natDegree_le_of_subset_monicIrredDivisors hR Finset.Subset.rfl

private theorem card_filter_natDegree_gt_mul_le {Fq : Type*} [Field Fq] {R : Fq[X]} (hR : R ≠ 0)
    (m : ℕ) :
    (m + 1) * ((monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ m)).card ≤ R.natDegree := by
  let S := (monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ m)
  calc (m + 1) * S.card
    _ = ∑ _P ∈ S, (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum fun P hP ↦ by
        have := (Finset.mem_filter.mp hP).2; omega
    _ ≤ R.natDegree :=
        sum_natDegree_le_of_subset_monicIrredDivisors hR (Finset.filter_subset _ _)

private theorem filter_natDegree_le_subset_biUnion {Fq : Type*} [Field Fq] [Finite Fq]
    [DecidableEq Fq[X]] (R : Fq[X]) (K : ℕ) :
    (monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K) ⊆
      (Finset.Icc 1 K).biUnion (Polynomial.monicIrreduciblesFinset Fq) := by
  intro P hP
  obtain ⟨hPR, hle⟩ := Finset.mem_filter.mp hP
  obtain ⟨_, hPm, hPi, _⟩ := mem_monicIrredDivisors_iff.mp hPR
  exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPi.natDegree_pos, hle⟩,
    Polynomial.mem_monicIrreduciblesFinset.mpr ⟨hPm, hPi, rfl⟩⟩

private theorem sum_filter_natDegree_le_le_sum_Icc {Fq : Type*} [Field Fq] [Finite Fq]
    (R : Fq[X]) (K : ℕ) (g : Fq[X] → ℝ)
    (hg : ∀ k ∈ Finset.Icc 1 K, ∀ P ∈ Polynomial.monicIrreduciblesFinset Fq k, 0 ≤ g P) :
    ∑ P ∈ (monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K), g P ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ P ∈ Polynomial.monicIrreduciblesFinset Fq k, g P := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg (filter_natDegree_le_subset_biUnion R K) ?_).trans
    (Finset.sum_biUnion fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne).le
  intro P hP _
  obtain ⟨k, hk, hPk⟩ := Finset.mem_biUnion.mp hP
  exact hg k hk P hPk

end IrredDivisorPrelims

/-! ### 2. Prime-Divisor Logarithmic-Derivative Sum Bound -/

section OmegaBoundSum

private theorem nat_div_two_pow_antitone {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (d : ℝ) / (2 : ℝ) ^ d ≤ (m : ℝ) / (2 : ℝ) ^ m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmd
  clear hmd
  induction t with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ ih
    have hp : (0 : ℝ) < (2 : ℝ) ^ (m + j) := pow_pos two_pos _
    rw [div_le_div_iff₀ (pow_pos two_pos _) hp, ← add_assoc, pow_succ]
    have : (1 : ℝ) ≤ (m + j : ℕ) := by exact_mod_cast (by omega : 1 ≤ m + j)
    push_cast at this ⊢; nlinarith

private theorem deg_div_polyNorm_sub_one_le_two_mul_div_two_pow {Fq : Type*} [Field Fq]
    [Finite Fq] {P : Fq[X]} (hPm : P.Monic) (hd : 1 ≤ P.natDegree) :
    (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
      2 * (P.natDegree : ℝ) / (2 : ℝ) ^ P.natDegree := by
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := Fq))
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  have hN_ge : (2 : ℝ) ^ P.natDegree ≤ (Polynomial.polyNorm P : ℝ) := by
    rw [hPm.polyNorm, Nat.cast_pow]; exact pow_le_pow_left₀ two_pos.le hq2 _
  calc (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)
    _ ≤ (P.natDegree : ℝ) / ((2 : ℝ) ^ P.natDegree / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by linarith)
    _ = 2 * (P.natDegree : ℝ) / (2 : ℝ) ^ P.natDegree := by ring

/-- **Sharp prime-divisor logarithmic-derivative bound**: for any monic `R : Fq[X]` over a finite
field `Fq` with `2 ≤ polyOmega R`,
`∑ P ∈ monicIrredDivisors R, deg(P) / (|P| - 1) ≤ 9 * log(ω(R))`. -/
theorem sum_deg_div_polyNorm_sub_one_le_log_of_two_le {Fq : Type*} [Field Fq] [Finite Fq]
    {R : Fq[X]} (hR : R.Monic) (hω : 2 ≤ polyOmega R) :
    ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
      9 * Real.log (polyOmega R : ℝ) := by
  classical
  set ω := polyOmega R
  set K := Nat.log 2 ω
  have hK1 : 1 ≤ K := Nat.log_pos one_lt_two hω
  have hpow_le : (2 : ℝ) ^ K ≤ (ω : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ω ≠ 0)
  have hK_log : (K : ℝ) * Real.log 2 ≤ Real.log (ω : ℝ) := by
    rw [← Real.log_pow]; exact Real.log_le_log (pow_pos two_pos K) hpow_le
  have hω_le_succ : (ω : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two ω).le
  let f : Fq[X] → ℝ := fun P ↦ (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1)
  change ∑ P ∈ monicIrredDivisors R, f P ≤ 9 * Real.log (ω : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not (monicIrredDivisors R) (fun P ↦ P.natDegree ≤ K)]
  have hlow : ∑ P ∈ (monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K), f P ≤ 2 * (K : ℝ) := by
    refine (sum_filter_natDegree_le_le_sum_Icc R K f fun k _ P hPk ↦ ?_).trans ?_
    · obtain ⟨_, hPi, _⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hPk
      have hN2 : (2 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) :=
        by exact_mod_cast Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    · refine (Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) fun k hk ↦ ?_).trans_eq ?_
      · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) :=
          by exact_mod_cast (Finite.one_lt_card (α := Fq))
        have hqk_ge2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) ^ k :=
          le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk1)
            (pow_le_pow_left₀ two_pos.le hq2 k)
        have hqk_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ k := by positivity
        have hcongr : ∀ P ∈ Polynomial.monicIrreduciblesFinset Fq k,
            f P = (k : ℝ) / ((Nat.card Fq : ℝ) ^ k - 1) := fun P hPk ↦ by
          obtain ⟨hPm, _, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hPk
          dsimp only [f]; rw [hPm.polyNorm, hdeg, Nat.cast_pow]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Polynomial.card_monicIrreduciblesFinset, nsmul_eq_mul]
        have hterm_le : (k : ℝ) / ((Nat.card Fq : ℝ) ^ k - 1) ≤
            2 * (k : ℝ) / (Nat.card Fq : ℝ) ^ k := by
          refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
            (show (Nat.card Fq : ℝ) ^ k / 2 ≤ (Nat.card Fq : ℝ) ^ k - 1 by linarith)).trans_eq ?_
          ring
        have hcount : (k : ℝ) * (Polynomial.monicIrreducibleCount Fq k : ℝ) ≤
            (Nat.card Fq : ℝ) ^ k := by
          exact_mod_cast Polynomial.mul_monicIrreducibleCount_le_natCard_pow Fq (by omega)
        calc (Polynomial.monicIrreducibleCount Fq k : ℝ) * ((k : ℝ) / ((Nat.card Fq : ℝ) ^ k - 1))
          _ ≤ (Polynomial.monicIrreducibleCount Fq k : ℝ) *
                (2 * (k : ℝ) / (Nat.card Fq : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hterm_le (Nat.cast_nonneg _)
          _ = 2 * ((k : ℝ) * (Polynomial.monicIrreducibleCount Fq k : ℝ)) /
                (Nat.card Fq : ℝ) ^ k := by ring
          _ ≤ 2 * (Nat.card Fq : ℝ) ^ k / (Nat.card Fq : ℝ) ^ k :=
              div_le_div_of_nonneg_right (by linarith) hqk_pos.le
          _ = 2 := mul_div_cancel_right₀ 2 hqk_pos.ne'
      · rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul, mul_comm]
  have hhigh :
      ∑ P ∈ (monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K), f P ≤ 4 * (K : ℝ) := by
    let S := (monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)
    have hScard : (S.card : ℝ) ≤ (ω : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hterm : ∀ P ∈ S, f P ≤ 2 * ((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1) := fun P hP ↦ by
      obtain ⟨hPR, hgt⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hR.ne_zero).mp hPR
      have h1 := deg_div_polyNorm_sub_one_le_two_mul_div_two_pow hPm hPi.natDegree_pos
      have h2 := nat_div_two_pow_antitone (by omega : 1 ≤ K + 1) (by omega : K + 1 ≤ P.natDegree)
      calc f P ≤ 2 * (P.natDegree : ℝ) / (2 : ℝ) ^ P.natDegree := h1
        _ = 2 * ((P.natDegree : ℝ) / (2 : ℝ) ^ P.natDegree) := mul_div_assoc _ _ _
        _ ≤ 2 * (((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1)) := mul_le_mul_of_nonneg_left h2 two_pos.le
        _ = 2 * ((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1) := (mul_div_assoc _ _ _).symm
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := pow_pos two_pos _
    calc ∑ P ∈ S, f P
      _ ≤ ∑ _P ∈ S, 2 * ((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (2 * ((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (K + 1) * (2 * ((K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (K + 1)) :=
          mul_le_mul_of_nonneg_right (hScard.trans hω_le_succ) (by positivity)
      _ = 2 * ((K + 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hpow_pos.ne'
      _ ≤ 4 * (K : ℝ) := by
          have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          push_cast; linarith
  have hlog2 := Real.log_two_gt_d9
  have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  nlinarith

/-- Big-$O$ form of `sum_deg_div_polyNorm_sub_one_le_log_of_two_le` with universal constant. -/
theorem exists_sum_deg_div_polyNorm_sub_one_le_log_of_two_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (R : Fq[X]),
      R.Monic → 2 ≤ polyOmega R →
      ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
        C * Real.log (polyOmega R : ℝ) :=
  ⟨9, by norm_num, fun _ _ _ _ hR hω ↦ sum_deg_div_polyNorm_sub_one_le_log_of_two_le hR hω⟩

/-- **Unconditional prime-divisor logarithmic-derivative bound**: for every monic `R : Fq[X]` over
a finite field `Fq`,
`∑ P ∈ monicIrredDivisors R, deg(P) / (|P| - 1) ≤ 9 * log(ω(R) + 2)`. -/
theorem sum_deg_div_polyNorm_sub_one_le_log_add_two {Fq : Type*} [Field Fq] [Finite Fq]
    {R : Fq[X]} (hR : R.Monic) :
    ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
      9 * Real.log ((polyOmega R : ℝ) + 2) := by
  rcases lt_trichotomy (polyOmega R) 1 with hω0 | hω1 | hω2
  · have h0 : (monicIrredDivisors R).card = 0 := by rw [← polyOmega_def]; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
    have hnn : (0 : ℝ) ≤ Real.log ((polyOmega R : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (polyOmega R)])
    linarith
  · obtain ⟨P, hP_eq⟩ := Finset.card_eq_one.mp (polyOmega_def R ▸ hω1)
    obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hR.ne_zero).mp
      (hP_eq ▸ Finset.mem_singleton_self P)
    rw [hP_eq, Finset.sum_singleton, hω1, Nat.cast_one, show (1 : ℝ) + 2 = 3 by norm_num]
    have h1 := deg_div_polyNorm_sub_one_le_two_mul_div_two_pow hPm hPi.natDegree_pos
    have h2 := nat_div_two_pow_antitone le_rfl hPi.natDegree_pos
    have hle1 : (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤ 1 := by
      have h2' : 2 * (P.natDegree : ℝ) / (2 : ℝ) ^ P.natDegree ≤ 1 := by
        rw [mul_div_assoc]; norm_num at h2; linarith
      exact h1.trans h2'
    have hlog23 : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith
  · refine (sum_deg_div_polyNorm_sub_one_le_log_of_two_le hR hω2).trans ?_
    have hpos : (0 : ℝ) < (polyOmega R : ℝ) := by exact_mod_cast (by omega : 0 < polyOmega R)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by linarith)) (by norm_num)

/-- Big-$O$ form of `sum_deg_div_polyNorm_sub_one_le_log_add_two` with universal constant. -/
theorem exists_sum_deg_div_polyNorm_sub_one_le_log_add_two :
    ∃ C : ℝ, 0 < C ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (R : Fq[X]), R.Monic →
      ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
        C * Real.log ((polyOmega R : ℝ) + 2) :=
  ⟨9, by norm_num, fun _ _ _ _ hR ↦ sum_deg_div_polyNorm_sub_one_le_log_add_two hR⟩

/-- **Prime-power counterexample over $\mathbb{F}_3[T]$**: there do not exist `C : ℝ` and a degree
threshold `N : ℕ` such that `∑ P ∈ monicIrredDivisors R, deg(P) / (|P| - 1) ≤ C * log(ω(R))` holds
for all monic `R : (ZMod 3)[X]` with `N ≤ R.natDegree`, because `R = X ^ max N 1` has
`polyOmega R = 1` (`log 1 = 0`) while the sum equals `1 / 2`. -/
theorem not_exists_const_sum_deg_div_polyNorm_sub_one_le_log :
    ¬ ∃ (C : ℝ) (N : ℕ), ∀ R : (ZMod 3)[X], R.Monic → N ≤ R.natDegree →
      ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
        C * Real.log (polyOmega R : ℝ) := by
  rintro ⟨C, N, hC⟩
  let k := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hle := hC (X ^ k) (monic_X.pow k) (by rw [natDegree_X_pow]; exact le_max_left N 1)
  rw [monicIrredDivisors_monic_irreducible_pow monic_X irreducible_X hk1,
    polyOmega_prime_pow irreducible_X hk1, Finset.sum_singleton, natDegree_X,
    Polynomial.polyNorm_X, Nat.card_zmod] at hle
  norm_num at hle

/-- Specialization refuting the unshifted bound uniformly over all monic `R : (ZMod 3)[X]`. -/
theorem not_exists_const_sum_deg_div_polyNorm_sub_one_le_log_unconditional :
    ¬ ∃ C : ℝ, ∀ R : (ZMod 3)[X], R.Monic →
      ∑ P ∈ monicIrredDivisors R, (P.natDegree : ℝ) / ((Polynomial.polyNorm P : ℝ) - 1) ≤
        C * Real.log (polyOmega R : ℝ) :=
  fun ⟨C, hC⟩ ↦ not_exists_const_sum_deg_div_polyNorm_sub_one_le_log ⟨C, 0, fun R hR _ ↦ hC R hR⟩

end OmegaBoundSum

/-! ### 3. Prime-Factor Count Bound $\omega(R)$ and Sub-Polynomial Growth of $2^{\omega(R)}$ -/

section OmegaAndTwoPowBounds

private theorem sum_Icc_pow_lt_two_mul_pow {q : ℕ} (hq : 2 ≤ q) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, q ^ k < 2 * q ^ K := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp)]
    have h2 : 2 * q ^ m ≤ q ^ (m + 1) := by rw [pow_succ']; exact Nat.mul_le_mul_right (q ^ m) hq
    omega

private theorem log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1; linarith

/-- **Universal $q$-independent upper bound on $\omega(R)$**: for any finite field `Fq` and monic
`R : Fq[X]` with `1 < R.natDegree`,
`(polyOmega R : ℝ) ≤ 8 * (logBaseQ Fq (polyNorm R) / logBaseQ Fq (logBaseQ Fq (polyNorm R)))`. -/
theorem polyOmega_le_eight_mul_log_div_log_log {Fq : Type*} [Field Fq] [Finite Fq] {R : Fq[X]}
    (hR : R.Monic) (hd : 1 < R.natDegree) :
    (polyOmega R : ℝ) ≤
      8 * (logBaseQ Fq (Polynomial.polyNorm R : ℝ) /
        logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) := by
  classical
  rw [logBaseQ_polyNorm_of_monic hR]
  set q := Nat.card Fq
  set d := R.natDegree
  set L := logBaseQ Fq (d : ℝ)
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : 0 < L := logBaseQ_pos (by exact_mod_cast hd)
  by_cases hsmall : d < q ^ 2
  · have hL_lt2 : L < 2 := by
      rw [show L = Real.log (d : ℝ) / Real.log (q : ℝ) from rfl, div_lt_iff₀ (log_natCard_pos Fq)]
      have hlog := Real.log_lt_log hd_pos (show (d : ℝ) < (q : ℝ) ^ 2 by exact_mod_cast hsmall)
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog
    have hd_lt : (d : ℝ) / 2 < (d : ℝ) / L := div_lt_div_of_pos_left hd_pos hL_pos hL_lt2
    have hω_le : (polyOmega R : ℝ) ≤ (d : ℝ) := by exact_mod_cast polyOmega_le_natDegree R
    linarith
  · push Not at hsmall
    set m := Nat.log q d
    set K := m / 2
    have hqK_sqrt : (q : ℝ) ^ K ≤ Real.sqrt (d : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hnat : (q ^ K) ^ 2 ≤ d := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right (by omega) (by omega : K * 2 ≤ m)).trans
          (Nat.pow_log_le_self q (by omega))
      exact_mod_cast hnat
    have hL_le : L ≤ 2 * ((K + 1 : ℕ) : ℝ) := by
      have hd_lt_pow : (d : ℝ) < (q : ℝ) ^ (m + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < q) d
      have hLm : L < ((m + 1 : ℕ) : ℝ) := by
        rw [show L = Real.log (d : ℝ) / Real.log (q : ℝ) from rfl,
          div_lt_iff₀ (log_natCard_pos Fq)]
        have hlog := Real.log_lt_log hd_pos hd_lt_pow
        rwa [Real.log_pow] at hlog
      have hmK : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m + 1 ≤ 2 * (K + 1))
      linarith
    have hlow_nat : ((monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K)).card ≤ 2 * q ^ K := by
      have h1 := Finset.card_le_card (filter_natDegree_le_subset_biUnion R K)
      rw [Finset.card_biUnion
        (fun _ _ _ _ hne ↦ Polynomial.disjoint_monicIrreduciblesFinset hne)] at h1
      have h2 : ∑ k ∈ Finset.Icc 1 K, (Polynomial.monicIrreduciblesFinset Fq k).card ≤
          ∑ k ∈ Finset.Icc 1 K, q ^ k := Finset.sum_le_sum fun k hk ↦ by
        rw [Polynomial.card_monicIrreduciblesFinset]
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        exact (Nat.le_mul_of_pos_left _ (by omega)).trans
          (Polynomial.mul_monicIrreducibleCount_le_natCard_pow Fq (by omega))
      exact (h1.trans h2).trans (sum_Icc_pow_lt_two_mul_pow hq2 K).le
    have hlow_real :
        (((monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K)).card : ℝ) ≤
          2 * Real.sqrt (d : ℝ) := by
      have h1 : (((monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K)).card : ℝ) ≤
          2 * (q : ℝ) ^ K := by exact_mod_cast hlow_nat
      linarith
    have hL_le_sqrt : L ≤ 3 * Real.sqrt (d : ℝ) := by
      have hlog_q_ge : (2 : ℝ) / 3 ≤ Real.log (q : ℝ) := by
        have hle := Real.log_le_log two_pos (show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq2)
        linarith [Real.log_two_gt_d9]
      calc L = Real.log (d : ℝ) / Real.log (q : ℝ) := rfl
        _ ≤ Real.log (d : ℝ) / ((2 : ℝ) / 3) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hd.le))
              (by norm_num) hlog_q_ge
        _ = (3 / 2 : ℝ) * Real.log (d : ℝ) := by ring
        _ ≤ (3 / 2 : ℝ) * (2 * Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt hd_pos) (by norm_num)
        _ = 3 * Real.sqrt (d : ℝ) := by ring
    have hsqrt_le : 2 * Real.sqrt (d : ℝ) ≤ 6 * ((d : ℝ) / L) := by
      rw [show 6 * ((d : ℝ) / L) = 6 * (d : ℝ) / L by ring, le_div_iff₀ hL_pos]
      have hmul := mul_le_mul_of_nonneg_left hL_le_sqrt (Real.sqrt_nonneg (d : ℝ))
      rw [← mul_assoc, mul_comm (Real.sqrt (d : ℝ)) 3, mul_assoc,
        Real.mul_self_sqrt hd_pos.le] at hmul
      linarith
    have hhigh_real :
        (((monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)).card : ℝ) ≤
          2 * ((d : ℝ) / L) := by
      have hcast : ((K + 1 : ℕ) : ℝ) *
          (((monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)).card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast card_filter_natDegree_gt_mul_le hR.ne_zero K
      calc (((monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)).card : ℝ)
        _ ≤ (d : ℝ) / ((K + 1 : ℕ) : ℝ) := (le_div_iff₀' (by positivity)).mpr hcast
        _ = 2 * (d : ℝ) / (2 * ((K + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 2 * (d : ℝ) / L := div_le_div_of_nonneg_left (by positivity) hL_pos hL_le
        _ = 2 * ((d : ℝ) / L) := by ring
    have hcast_split : (polyOmega R : ℝ) =
        (((monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K)).card : ℝ) +
          (((monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)).card : ℝ) := by
      exact_mod_cast (polyOmega_def R).trans
        (Finset.card_filter_add_card_filter_not (fun P ↦ P.natDegree ≤ K)).symm
    linarith

/-- Universal big-$O$ form of `polyOmega_le_eight_mul_log_div_log_log` with constant independent of
`Fq`. -/
theorem exists_polyOmega_le_log_div_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (R : Fq[X]),
      R.Monic → 1 < R.natDegree →
      (polyOmega R : ℝ) ≤
        C * (logBaseQ Fq (Polynomial.polyNorm R : ℝ) /
          logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) :=
  ⟨8, by norm_num, fun _ _ _ _ hR hd ↦ polyOmega_le_eight_mul_log_div_log_log hR hd⟩

/-- **Sub-polynomial growth of $2^{\omega(R)}$**: for any finite field `Fq` and `0 < ε`, there
exists `C > 0` such that `(2 : ℝ) ^ polyOmega R ≤ C * (polyNorm R : ℝ) ^ ε` for all monic
`R : Fq[X]`. -/
theorem exists_two_pow_polyOmega_le_rpow {Fq : Type*} [Field Fq] [Finite Fq] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Fq[X], R.Monic →
      (2 : ℝ) ^ polyOmega R ≤ C * (Polynomial.polyNorm R : ℝ) ^ ε := by
  let D : ℕ := max 2 ⌈Real.exp (8 * Real.log 2 / ε)⌉₊
  refine ⟨(2 : ℝ) ^ D, pow_pos two_pos D, fun R hR ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (Polynomial.polyNorm R : ℝ) := by
    exact_mod_cast Polynomial.one_le_polyNorm hR.ne_zero
  have hN_pos : (0 : ℝ) < (Polynomial.polyNorm R : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  by_cases hdD : R.natDegree < D
  · have hpow : (2 : ℝ) ^ polyOmega R ≤ (2 : ℝ) ^ D :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ((polyOmega_le_natDegree R).trans hdD.le)
    calc (2 : ℝ) ^ polyOmega R ≤ (2 : ℝ) ^ D * 1 := by linarith
      _ ≤ (2 : ℝ) ^ D * (Polynomial.polyNorm R : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1 hε.le) (pow_nonneg two_pos.le D)
  · push Not at hdD
    have hd1 : 1 < R.natDegree := lt_of_lt_of_le one_lt_two ((le_max_left 2 _).trans hdD)
    have hd_pos : (0 : ℝ) < (R.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < R.natDegree)
    have hexp_le : Real.exp (8 * Real.log 2 / ε) ≤ (R.natDegree : ℝ) :=
      (Nat.le_ceil _).trans ((show (⌈Real.exp (8 * Real.log 2 / ε)⌉₊ : ℝ) ≤ (D : ℝ) by
        exact_mod_cast le_max_right 2 _).trans (by exact_mod_cast hdD))
    have hlog_ge : 8 * Real.log 2 / ε ≤ Real.log (R.natDegree : ℝ) :=
      (Real.le_log_iff_exp_le hd_pos).mpr hexp_le
    have hlog_d_pos : 0 < Real.log (R.natDegree : ℝ) := Real.log_pos (by exact_mod_cast hd1)
    have h8_le : 8 * Real.log 2 / Real.log (R.natDegree : ℝ) ≤ ε := by
      rw [div_le_iff₀ hlog_d_pos]; linarith [(div_le_iff₀ hε).mp hlog_ge]
    have hω_bound := polyOmega_le_eight_mul_log_div_log_log hR hd1
    rw [logBaseQ_polyNorm_of_monic hR, logBaseQ_def] at hω_bound
    have hlog_q_pos := log_natCard_pos Fq
    have hexp_arg :
        (polyOmega R : ℝ) * Real.log 2 ≤ Real.log (Polynomial.polyNorm R : ℝ) * ε := by
      rw [hR.polyNorm, Nat.cast_pow, Real.log_pow]
      have hmul := mul_le_mul_of_nonneg_right hω_bound
        (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      have hrhs_eq :
          8 * ((R.natDegree : ℝ) / (Real.log (R.natDegree : ℝ) / Real.log (Nat.card Fq : ℝ))) *
            Real.log 2 =
          ((R.natDegree : ℝ) * Real.log (Nat.card Fq : ℝ)) *
            (8 * Real.log 2 / Real.log (R.natDegree : ℝ)) := by
        field_simp [hlog_d_pos.ne', hlog_q_pos.ne']
      rw [hrhs_eq] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_left h8_le (by positivity))
    have hle1 : (2 : ℝ) ^ polyOmega R ≤ (Polynomial.polyNorm R : ℝ) ^ ε := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, mul_comm, Real.rpow_def_of_pos hN_pos]
      exact Real.exp_le_exp.mpr hexp_arg
    calc (2 : ℝ) ^ polyOmega R ≤ 1 * (Polynomial.polyNorm R : ℝ) ^ ε := by linarith
      _ ≤ (2 : ℝ) ^ D * (Polynomial.polyNorm R : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (Real.rpow_nonneg hN_pos.le ε)

end OmegaAndTwoPowBounds

/-! ### 4. Lower Bounds for $\phi(R)$ and $\phi^*(R)$ -/

section TotientLowerBounds

private theorem exp_neg_add_two_sq_le_one_sub {x : ℝ} (hx_half : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  rw [← mul_le_mul_iff_left₀ (Real.exp_pos (x + 2 * x ^ 2)), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero]
  have h1 : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have h2 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by nlinarith [sq_nonneg x]
  exact h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))

private theorem sum_Icc_inv_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 / (k : ℝ)) ≤ 1 + Real.log (K : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  clear hK
  induction m with
  | zero => simp
  | succ j ih =>
    have hins : Finset.Icc 1 (1 + (j + 1)) = insert (1 + (j + 1)) (Finset.Icc 1 (1 + j)) := by
      ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp)]
    have ha_pos : (0 : ℝ) < ((1 + j : ℕ) : ℝ) := by positivity
    have hb_pos : (0 : ℝ) < ((1 + (j + 1) : ℕ) : ℝ) := by positivity
    have hba : ((1 + (j + 1) : ℕ) : ℝ) = ((1 + j : ℕ) : ℝ) + 1 := by push_cast; ring
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
    rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hlog
    have hsub : ((1 + j : ℕ) : ℝ) / ((1 + (j + 1) : ℕ) : ℝ) - 1 =
        -(1 / ((1 + (j + 1) : ℕ) : ℝ)) := by rw [hba]; field_simp [hb_pos.ne']; ring
    linarith

private theorem sum_Icc_half_pow_le_one (d : ℕ) :
    ∑ k ∈ Finset.Icc 1 d, ((1 / 2 : ℝ) ^ k) ≤ 1 := by
  suffices ∑ k ∈ Finset.Icc 1 d, ((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ d by
    linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d by positivity]
  induction d with
  | zero => simp
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hins, Finset.sum_insert (by simp), ih, pow_succ]; ring

private theorem sum_monicIrredDivisors_inv_polyNorm_sq_le_one {Fq : Type*} [Field Fq] [Finite Fq]
    {R : Fq[X]} (hR : R.Monic) :
    ∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ) ^ 2 ≤ 1 := by
  classical
  have hall : (monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ R.natDegree) =
      monicIrredDivisors R := Finset.filter_true_of_mem fun P hP ↦
    Polynomial.natDegree_le_of_dvd ((mem_monicIrredDivisors hR.ne_zero).mp hP).2.2 hR.ne_zero
  rw [← hall]
  refine (sum_filter_natDegree_le_le_sum_Icc R R.natDegree _ fun _ _ _ _ ↦ by positivity).trans
    ((Finset.sum_le_sum fun k hk ↦ ?_).trans (sum_Icc_half_pow_le_one R.natDegree))
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hq2 : (2 : ℝ) ≤ (Nat.card Fq : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := Fq))
  have hqk_pos : (0 : ℝ) < (Nat.card Fq : ℝ) ^ k := by positivity
  have hcongr : ∀ P ∈ Polynomial.monicIrreduciblesFinset Fq k,
      1 / (Polynomial.polyNorm P : ℝ) ^ 2 = 1 / ((Nat.card Fq : ℝ) ^ k) ^ 2 := fun P hP ↦ by
    obtain ⟨hPm, _, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
    rw [hPm.polyNorm, hdeg, Nat.cast_pow]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Polynomial.card_monicIrreduciblesFinset,
    nsmul_eq_mul]
  have hcount : (Polynomial.monicIrreducibleCount Fq k : ℝ) ≤ (Nat.card Fq : ℝ) ^ k := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (by omega)).trans
      (Polynomial.mul_monicIrreducibleCount_le_natCard_pow Fq (by omega))
  calc (Polynomial.monicIrreducibleCount Fq k : ℝ) * (1 / ((Nat.card Fq : ℝ) ^ k) ^ 2)
    _ ≤ (Nat.card Fq : ℝ) ^ k * (1 / ((Nat.card Fq : ℝ) ^ k) ^ 2) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (1 / (Nat.card Fq : ℝ)) ^ k := by rw [one_div_pow]; field_simp [hqk_pos.ne']
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos hq2) k

private theorem sum_monicIrredDivisors_inv_polyNorm_le {Fq : Type*} [Field Fq] [Finite Fq]
    {R : Fq[X]} (hR : R.Monic) (hd : Nat.card Fq < R.natDegree) :
    ∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ) ≤
      2 + Real.log (logBaseQ Fq (R.natDegree : ℝ)) := by
  classical
  set q := Nat.card Fq
  set d := R.natDegree
  set K := Nat.log q d
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hK1 : 1 ≤ K := Nat.log_pos (by omega) (by omega)
  have hK_le_L : (K : ℝ) ≤ logBaseQ Fq (d : ℝ) := by
    rw [logBaseQ_def, le_div_iff₀ (log_natCard_pos Fq), ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self q (by omega : d ≠ 0))
  rw [← Finset.sum_filter_add_sum_filter_not (monicIrredDivisors R) (fun P ↦ P.natDegree ≤ K)]
  have hlow : ∑ P ∈ (monicIrredDivisors R).filter (fun P ↦ P.natDegree ≤ K),
      1 / (Polynomial.polyNorm P : ℝ) ≤ 1 + Real.log (logBaseQ Fq (d : ℝ)) := by
    refine (sum_filter_natDegree_le_le_sum_Icc R K _ fun _ _ _ _ ↦ by positivity).trans ?_
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans ((sum_Icc_inv_le_one_add_log hK1).trans ?_)
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hcongr : ∀ P ∈ Polynomial.monicIrreduciblesFinset Fq k,
          1 / (Polynomial.polyNorm P : ℝ) = 1 / (q : ℝ) ^ k := fun P hP ↦ by
        obtain ⟨hPm, _, hdeg⟩ := Polynomial.mem_monicIrreduciblesFinset.mp hP
        rw [hPm.polyNorm, hdeg, Nat.cast_pow]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Polynomial.card_monicIrreduciblesFinset,
        nsmul_eq_mul, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcount : (k : ℝ) * (Polynomial.monicIrreducibleCount Fq k : ℝ) ≤ (q : ℝ) ^ k := by
        exact_mod_cast Polynomial.mul_monicIrreducibleCount_le_natCard_pow Fq (by omega)
      linarith
    · linarith [Real.log_le_log (show (0 : ℝ) < (K : ℝ) by exact_mod_cast hK1) hK_le_L]
  have hhigh : ∑ P ∈ (monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K),
      1 / (Polynomial.polyNorm P : ℝ) ≤ 1 := by
    let S := (monicIrredDivisors R).filter (fun P ↦ ¬ P.natDegree ≤ K)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hd_le_pow : (d : ℝ) ≤ (q : ℝ) ^ (K + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by omega : 1 < q) d).le
    have hterm : ∀ P ∈ S, 1 / (Polynomial.polyNorm P : ℝ) ≤ 1 / (d : ℝ) := fun P hP ↦ by
      obtain ⟨hPR, hgt⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPm, _, _⟩ := (mem_monicIrredDivisors hR.ne_zero).mp hPR
      have hpow_le : (q : ℝ) ^ (K + 1) ≤ (Polynomial.polyNorm P : ℝ) := by
        rw [hPm.polyNorm, Nat.cast_pow]
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
      exact one_div_le_one_div_of_le hd_pos (hd_le_pow.trans hpow_le)
    have hScard : (S.card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (polyOmega_le_natDegree R)
    calc ∑ P ∈ S, 1 / (Polynomial.polyNorm P : ℝ)
      _ ≤ ∑ _P ∈ S, 1 / (d : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * (1 / (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (1 / (d : ℝ)) := mul_le_mul_of_nonneg_right hScard (by positivity)
      _ = 1 := mul_one_div_cancel hd_pos.ne'
  linarith

/-- **Explicit lower bound on $\phi(R)$**: for any finite field `Fq` and monic `R : Fq[X]` with
`Nat.card Fq < R.natDegree`,
`exp(-4) * (|R| / log_q(log_q(|R|))) ≤ φ(R)`. -/
theorem polyNorm_div_log_log_le_polyTotient {Fq : Type*} [Field Fq] [Finite Fq] {R : Fq[X]}
    (hR : R.Monic) (hd : Nat.card Fq < R.natDegree) :
    Real.exp (-4) *
        ((Polynomial.polyNorm R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
      (Polynomial.polyTotient R : ℝ) := by
  have hL_pos : 0 < logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) :=
    zero_lt_one.trans (one_lt_logBaseQ_logBaseQ_polyNorm hR hd)
  have hN_pos : (0 : ℝ) < (Polynomial.polyNorm R : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hR.ne_zero)
  let x : Fq[X] → ℝ := fun P ↦ 1 / (Polynomial.polyNorm P : ℝ)
  have hsum_le : ∑ P ∈ monicIrredDivisors R, (x P + 2 * x P ^ 2) ≤
      4 + Real.log (logBaseQ Fq (R.natDegree : ℝ)) := by
    have h1 := sum_monicIrredDivisors_inv_polyNorm_le hR hd
    have h2 := sum_monicIrredDivisors_inv_polyNorm_sq_le_one hR
    have heq : ∑ P ∈ monicIrredDivisors R, (x P + 2 * x P ^ 2) =
        (∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ)) +
          2 * ∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by dsimp [x]; ring)
    linarith
  have hprod_ge : Real.exp (-(4 + Real.log (logBaseQ Fq (R.natDegree : ℝ)))) ≤
      ∏ P ∈ monicIrredDivisors R, (1 - 1 / (Polynomial.polyNorm P : ℝ)) := by
    calc Real.exp (-(4 + Real.log (logBaseQ Fq (R.natDegree : ℝ))))
      _ ≤ Real.exp (-∑ P ∈ monicIrredDivisors R, (x P + 2 * x P ^ 2)) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_le)
      _ = ∏ P ∈ monicIrredDivisors R, Real.exp (-(x P + 2 * x P ^ 2)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ P ∈ monicIrredDivisors R, (1 - x P) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun P hP ↦ ?_
          obtain ⟨_, hPi, _⟩ := (mem_monicIrredDivisors hR.ne_zero).mp hP
          have hN2 : (2 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) :=
            by exact_mod_cast Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
          exact exp_neg_add_two_sq_le_one_sub (one_div_le_one_div_of_le two_pos hN2)
  rw [← polyTotient_div_polyNorm_eq_prod hR] at hprod_ge
  have hexp_eq : Real.exp (-(4 + Real.log (logBaseQ Fq (R.natDegree : ℝ)))) =
      Real.exp (-4) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) := by
    rw [logBaseQ_polyNorm_of_monic hR] at hL_pos ⊢
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hL_pos, div_eq_mul_inv]
  rw [hexp_eq, le_div_iff₀ hN_pos] at hprod_ge
  linarith [show Real.exp (-4) *
      ((Polynomial.polyNorm R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) =
    Real.exp (-4) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) *
      (Polynomial.polyNorm R : ℝ) by ring]

/-- Universal big-$\Omega$ form of `polyNorm_div_log_log_le_polyTotient`. -/
theorem exists_polyNorm_div_log_log_le_polyTotient :
    ∃ c : ℝ, 0 < c ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq] (R : Fq[X]),
      R.Monic → Nat.card Fq < R.natDegree →
      c * ((Polynomial.polyNorm R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
        (Polynomial.polyTotient R : ℝ) :=
  ⟨Real.exp (-4), Real.exp_pos _, fun _ _ _ _ hR hd ↦ polyNorm_div_log_log_le_polyTotient hR hd⟩

/-- **Euler-product lower bound for $\phi^*(R)$ in terms of $\phi(R)$**: for any monic `R : Fq[X]`
over a finite field `Fq`,
`φ(R) * ∏ P ∈ monicIrredDivisors R, (1 - 1 / (|P| - 1)) ≤ φ*(R)`. -/
theorem polyTotient_mul_prod_le_polyPrimitiveTotient {Fq : Type*} [Field Fq] [Finite Fq]
    {R : Fq[X]} (hR : R.Monic) :
    (Polynomial.polyTotient R : ℝ) *
        ∏ P ∈ monicIrredDivisors R, (1 - 1 / ((Polynomial.polyNorm P : ℝ) - 1)) ≤
      (polyPrimitiveTotient R : ℝ) := by
  classical
  let g : Fq[X] → ℝ := fun P ↦ 1 - 1 / ((Polynomial.polyNorm P : ℝ) - 1)
  suffices ∀ n : ℕ, ∀ M : Fq[X], M.Monic → M.natDegree = n →
      (Polynomial.polyTotient M : ℝ) * (∏ P ∈ monicIrredDivisors M, g P) ≤
        (polyPrimitiveTotient M : ℝ) from this R.natDegree R hR rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro M hMm hdeg
    by_cases hM1 : M = 1; · subst hM1; simp
    obtain ⟨P, hPm, hPi, hPM⟩ :=
      M.exists_monic_irreducible_factor fun hu ↦ hM1 (monic_eq_one_of_isUnit hMm hu)
    have hex_pow : ∀ d : ℕ, ∀ N : Fq[X], N.Monic → N.natDegree = d →
        ∃ (k : ℕ) (Q : Fq[X]), Q.Monic ∧ ¬ P ∣ Q ∧ N = P ^ k * Q := by
      intro d; induction d using Nat.strongRecOn with
      | ind d ihd =>
        intro N hNm hdN
        by_cases hdvd : P ∣ N
        · obtain ⟨N', rfl⟩ := hdvd
          have hN'm : N'.Monic := monic_of_mul_monic_left hPm hNm
          have hd_lt : N'.natDegree < d := by
            rw [← hdN, hPm.natDegree_mul hN'm]; have := hPi.natDegree_pos; omega
          obtain ⟨k, Q, hQm, hnPQ, rfl⟩ := ihd N'.natDegree hd_lt N' hN'm rfl
          exact ⟨k + 1, Q, hQm, hnPQ, by rw [pow_succ']; ring⟩
        · exact ⟨0, N, hNm, hdvd, by simp⟩
    obtain ⟨k, Q, hQm, hnPQ, rfl⟩ := hex_pow M.natDegree M hMm rfl
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [pow_zero, one_mul] at hPM; exact (hnPQ hPM).elim
      · exact hkpos
    have hcop : IsCoprime (P ^ k) Q := ((Irreducible.coprime_iff_not_dvd hPi).mpr hnPQ).pow_left
    have hPk_ineq :
        (Polynomial.polyTotient (P ^ k) : ℝ) * g P ≤ (polyPrimitiveTotient (P ^ k) : ℝ) := by
      dsimp only [g]
      rw [Polynomial.polyTotient_prime_pow hPi hk1, polyPrimitiveTotient_prime_pow hPm hPi hk1]
      have hN2 : 2 ≤ Polynomial.polyNorm P :=
        Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
      have hN2_r : (2 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) := by exact_mod_cast hN2
      have hN1_ne : (Polynomial.polyNorm P : ℝ) - 1 ≠ 0 := by linarith
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [ite_eq_left rfl, Nat.sub_self, pow_zero, pow_one,
          Nat.cast_sub (by omega : 1 ≤ Polynomial.polyNorm P),
          Nat.cast_sub hN2, Nat.cast_one, Nat.cast_ofNat]
        linarith [show ((Polynomial.polyNorm P : ℝ) - 1) *
          (1 - 1 / ((Polynomial.polyNorm P : ℝ) - 1)) = (Polynomial.polyNorm P : ℝ) - 2 by
            field_simp [hN1_ne]; ring]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
        rw [ite_eq_right (by omega : m + 2 ≠ 1), show m + 2 - 1 = m + 1 from rfl,
          show m + 2 - 2 = m from rfl,
          Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega : m + 1 ≤ m + 2)),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ Polynomial.polyNorm P), Nat.cast_one]
        have hlhs :
            ((Polynomial.polyNorm P : ℝ) ^ (m + 2) - (Polynomial.polyNorm P : ℝ) ^ (m + 1)) *
              (1 - 1 / ((Polynomial.polyNorm P : ℝ) - 1)) =
            (Polynomial.polyNorm P : ℝ) ^ m *
              ((Polynomial.polyNorm P : ℝ) * ((Polynomial.polyNorm P : ℝ) - 2)) := by
          rw [pow_add, pow_succ]; field_simp [hN1_ne]; ring
        rw [hlhs]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (pow_nonneg (Nat.cast_nonneg _) m)
    have hQ_lt : Q.natDegree < n := by
      rw [← hdeg, (hPm.pow k).natDegree_mul hQm, hPm.natDegree_pow]
      have := Nat.mul_pos hk1 hPi.natDegree_pos; omega
    have hQ_ineq := ih Q.natDegree hQ_lt Q hQm rfl
    have hprod_Q_nn : 0 ≤ (Polynomial.polyTotient Q : ℝ) * ∏ P' ∈ monicIrredDivisors Q, g P' := by
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun P' hP' ↦ ?_)
      obtain ⟨_, hP'i, _⟩ := (mem_monicIrredDivisors hQm.ne_zero).mp hP'
      have hN2 : (2 : ℝ) ≤ (Polynomial.polyNorm P' : ℝ) :=
        by exact_mod_cast Polynomial.two_le_polyNorm_of_natDegree_pos hP'i.natDegree_pos
      dsimp only [g]; linarith [show 1 / ((Polynomial.polyNorm P' : ℝ) - 1) ≤ 1 from
        (div_le_one (by linarith)).mpr (by linarith)]
    rw [Polynomial.polyTotient_mul_of_isCoprime hcop,
      polyPrimitiveTotient_mul_of_isCoprime (hPm.pow k) hQm hcop,
      monicIrredDivisors_mul (pow_ne_zero k hPm.ne_zero) hQm.ne_zero,
      Finset.prod_union (disjoint_monicIrredDivisors_of_isCoprime hcop),
      monicIrredDivisors_monic_irreducible_pow hPm hPi hk1, Finset.prod_singleton,
      Nat.cast_mul, Nat.cast_mul]
    calc (Polynomial.polyTotient (P ^ k) : ℝ) * (Polynomial.polyTotient Q : ℝ) *
          (g P * ∏ P' ∈ monicIrredDivisors Q, g P')
      _ = ((Polynomial.polyTotient (P ^ k) : ℝ) * g P) *
            ((Polynomial.polyTotient Q : ℝ) * ∏ P' ∈ monicIrredDivisors Q, g P') := by ring
      _ ≤ (polyPrimitiveTotient (P ^ k) : ℝ) * (polyPrimitiveTotient Q : ℝ) :=
          mul_le_mul hPk_ineq hQ_ineq hprod_Q_nn (Nat.cast_nonneg _)

/-- **Explicit lower bound on $\phi^*(R)$**: for any finite field `Fq` with `3 ≤ Nat.card Fq` and
monic `R : Fq[X]` with `Nat.card Fq < R.natDegree`,
`exp(-10) * (φ(R) / log_q(log_q(|R|))) ≤ φ*(R)`. -/
theorem polyTotient_div_log_log_le_polyPrimitiveTotient {Fq : Type*} [Field Fq] [Finite Fq]
    (hq : 3 ≤ Nat.card Fq) {R : Fq[X]} (hR : R.Monic) (hd : Nat.card Fq < R.natDegree) :
    Real.exp (-10) *
        ((Polynomial.polyTotient R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
      (polyPrimitiveTotient R : ℝ) := by
  have hL_pos : 0 < logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) :=
    zero_lt_one.trans (one_lt_logBaseQ_logBaseQ_polyNorm hR hd)
  let x : Fq[X] → ℝ := fun P ↦ 1 / ((Polynomial.polyNorm P : ℝ) - 1)
  have hN3_of_mem : ∀ P ∈ monicIrredDivisors R, (3 : ℝ) ≤ (Polynomial.polyNorm P : ℝ) :=
    fun P hP ↦ by
      obtain ⟨hPm, hPi, _⟩ := (mem_monicIrredDivisors hR.ne_zero).mp hP
      have hnat : 3 ≤ Polynomial.polyNorm P := by
        rw [hPm.polyNorm]
        exact hq.trans (by simpa using Nat.pow_le_pow_right (by omega) hPi.natDegree_pos)
      exact_mod_cast hnat
  have hterm_bound : ∀ P ∈ monicIrredDivisors R,
      x P + 2 * x P ^ 2 ≤
        1 / (Polynomial.polyNorm P : ℝ) + 6 / (Polynomial.polyNorm P : ℝ) ^ 2 := fun P hP ↦ by
    have hN3 := hN3_of_mem P hP
    set N : ℝ := (Polynomial.polyNorm P : ℝ)
    have hN0 : 0 < N := by linarith
    have hN1 : 0 < N - 1 := by linarith
    have hdiff : 1 / N + 6 / N ^ 2 - (1 / (N - 1) + 2 * (1 / (N - 1)) ^ 2) =
        (3 * N - 2) * (N - 3) / (N ^ 2 * (N - 1) ^ 2) := by field_simp; ring
    have hnn : 0 ≤ (3 * N - 2) * (N - 3) / (N ^ 2 * (N - 1) ^ 2) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    dsimp only [x]; linarith
  have hsum_le : ∑ P ∈ monicIrredDivisors R, (x P + 2 * x P ^ 2) ≤
      10 + Real.log (logBaseQ Fq (R.natDegree : ℝ)) := by
    have h0 := Finset.sum_le_sum hterm_bound
    have h1 := sum_monicIrredDivisors_inv_polyNorm_le hR hd
    have h2 := sum_monicIrredDivisors_inv_polyNorm_sq_le_one hR
    have hsplit : ∑ P ∈ monicIrredDivisors R,
        (1 / (Polynomial.polyNorm P : ℝ) + 6 / (Polynomial.polyNorm P : ℝ) ^ 2) =
        (∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ)) +
          6 * ∑ P ∈ monicIrredDivisors R, 1 / (Polynomial.polyNorm P : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)
    linarith
  have hprod_ge : Real.exp (-(10 + Real.log (logBaseQ Fq (R.natDegree : ℝ)))) ≤
      ∏ P ∈ monicIrredDivisors R, (1 - x P) := by
    calc Real.exp (-(10 + Real.log (logBaseQ Fq (R.natDegree : ℝ))))
      _ ≤ Real.exp (-∑ P ∈ monicIrredDivisors R, (x P + 2 * x P ^ 2)) :=
          Real.exp_le_exp.mpr (neg_le_neg hsum_le)
      _ = ∏ P ∈ monicIrredDivisors R, Real.exp (-(x P + 2 * x P ^ 2)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ P ∈ monicIrredDivisors R, (1 - x P) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun P hP ↦ ?_
          have hN3 := hN3_of_mem P hP
          exact exp_neg_add_two_sq_le_one_sub (one_div_le_one_div_of_le two_pos (by linarith))
  have hexp_eq : Real.exp (-(10 + Real.log (logBaseQ Fq (R.natDegree : ℝ)))) =
      Real.exp (-10) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)) := by
    rw [logBaseQ_polyNorm_of_monic hR] at hL_pos ⊢
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hL_pos, div_eq_mul_inv]
  rw [hexp_eq] at hprod_ge
  calc Real.exp (-10) *
        ((Polynomial.polyTotient R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ)))
    _ = (Polynomial.polyTotient R : ℝ) *
          (Real.exp (-10) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) := by ring
    _ ≤ (Polynomial.polyTotient R : ℝ) * ∏ P ∈ monicIrredDivisors R, (1 - x P) :=
        mul_le_mul_of_nonneg_left hprod_ge (Nat.cast_nonneg _)
    _ ≤ (polyPrimitiveTotient R : ℝ) := polyTotient_mul_prod_le_polyPrimitiveTotient hR

/-- Specialization of `polyTotient_div_log_log_le_polyPrimitiveTotient` under `Odd (Nat.card Fq)`.
-/
theorem polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd {Fq : Type*} [Field Fq] [Finite Fq]
    (hodd : Odd (Nat.card Fq)) {R : Fq[X]} (hR : R.Monic) (hd : Nat.card Fq < R.natDegree) :
    Real.exp (-10) *
        ((Polynomial.polyTotient R : ℝ) / logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
      (polyPrimitiveTotient R : ℝ) :=
  polyTotient_div_log_log_le_polyPrimitiveTotient (three_le_natCard_of_odd hodd) hR hd

/-- Universal big-$\Omega$ form of `polyTotient_div_log_log_le_polyPrimitiveTotient` for
`3 ≤ Nat.card Fq`. -/
theorem exists_polyTotient_div_log_log_le_polyPrimitiveTotient :
    ∃ c : ℝ, 0 < c ∧ ∀ (Fq : Type*) [Field Fq] [Finite Fq], 3 ≤ Nat.card Fq → ∀ R : Fq[X],
      R.Monic → Nat.card Fq < R.natDegree →
      c * ((Polynomial.polyTotient R : ℝ) /
        logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
        (polyPrimitiveTotient R : ℝ) :=
  ⟨Real.exp (-10), Real.exp_pos _, fun _ _ _ hq _ hR hd ↦
    polyTotient_div_log_log_le_polyPrimitiveTotient hq hR hd⟩

/-- Big-$\Omega$ form of `polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd` for a finite
field of odd cardinality. -/
theorem exists_polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd {Fq : Type*} [Field Fq]
    [Finite Fq] (hodd : Odd (Nat.card Fq)) :
    ∃ c : ℝ, 0 < c ∧ ∀ R : Fq[X], R.Monic → Nat.card Fq < R.natDegree →
      c * ((Polynomial.polyTotient R : ℝ) /
        logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))) ≤
        (polyPrimitiveTotient R : ℝ) :=
  ⟨Real.exp (-10), Real.exp_pos _, fun _ hR hd ↦
    polyTotient_div_log_log_le_polyPrimitiveTotient_of_odd hodd hR hd⟩

end TotientLowerBounds

/-! ### 5. Combined Off-Diagonal Arithmetic Bound -/

section ArithmeticBound

private theorem exists_pow_natDegree_le_rpow {Fq : Type*} [Field Fq] [Finite Fq] (k : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Fq[X], R.Monic →
      (R.natDegree : ℝ) ^ k ≤ C * (Polynomial.polyNorm R : ℝ) ^ δ := by
  let a : ℝ := δ * Real.log (Nat.card Fq : ℝ) / ((k : ℝ) + 1)
  have ha_pos : 0 < a := div_pos (mul_pos hδ (log_natCard_pos Fq)) (by positivity)
  refine ⟨(a ^ k)⁻¹, inv_pos.mpr (pow_pos ha_pos k), fun R hR ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (Polynomial.polyNorm R : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hR.ne_zero)
  have hstep1 : a * (R.natDegree : ℝ) ≤ Real.exp (a * (R.natDegree : ℝ)) := by
    linarith [Real.add_one_le_exp (a * (R.natDegree : ℝ))]
  have hstep2 : a ^ k * (R.natDegree : ℝ) ^ k ≤ (Polynomial.polyNorm R : ℝ) ^ δ := by
    calc a ^ k * (R.natDegree : ℝ) ^ k
      _ = (a * (R.natDegree : ℝ)) ^ k := (mul_pow _ _ k).symm
      _ ≤ (Real.exp (a * (R.natDegree : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hstep1 k
      _ = Real.exp ((k : ℝ) * (a * (R.natDegree : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (((k : ℝ) + 1) * (a * (R.natDegree : ℝ))) :=
          Real.exp_le_exp.mpr (by nlinarith [show 0 ≤ a * (R.natDegree : ℝ) by positivity])
      _ = Real.exp (Real.log (Polynomial.polyNorm R : ℝ) * δ) := by
          congr 1; rw [hR.polyNorm, Nat.cast_pow, Real.log_pow]
          have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
          dsimp only [a]; field_simp [hkne]
      _ = (Polynomial.polyNorm R : ℝ) ^ δ := (Real.rpow_def_of_pos hN_pos δ).symm
  calc (R.natDegree : ℝ) ^ k
    _ = (a ^ k)⁻¹ * (a ^ k * (R.natDegree : ℝ) ^ k) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero k ha_pos.ne')]
    _ ≤ (a ^ k)⁻¹ * (Polynomial.polyNorm R : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)

/-- **Off-diagonal arithmetic error bound**: for any finite field `Fq` with `3 ≤ Nat.card Fq` and
any `0 < ε`, there exists `C > 0` such that
`(2 ^ polyOmega R * |R| ^ (1 / 2) * deg(R)) / φ*(R) ≤ C * |R| ^ (ε - 1 / 2)`
for all monic `R : Fq[X]`. -/
theorem exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le
    {Fq : Type*} [Field Fq] [Finite Fq] (hq : 3 ≤ Nat.card Fq) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Fq[X], R.Monic →
      ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) /
          (polyPrimitiveTotient R : ℝ) ≤
        C * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_two_pow_polyOmega_le_rpow (Fq := Fq) (half_pos hε)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_pow_natDegree_le_rpow (Fq := Fq) 3 (half_pos hε)
  set q := Nat.card Fq
  let B₀ : ℝ := (2 : ℝ) ^ q * (q : ℝ) * (q : ℝ) ^ q
  let C : ℝ := max (B₀ + 1) (4 * Real.exp 14 * C₁ * C₂)
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C, hC_pos, fun R hR ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (Polynomial.polyNorm R : ℝ) := by
    exact_mod_cast Polynomial.one_le_polyNorm hR.ne_zero
  have hN_pos : (0 : ℝ) < (Polynomial.polyNorm R : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hφs_pos_nat : 0 < polyPrimitiveTotient R := polyPrimitiveTotient_pos hR (Or.inl (by omega))
  have hφs_pos : (0 : ℝ) < (polyPrimitiveTotient R : ℝ) := Nat.cast_pos.mpr hφs_pos_nat
  have hmain : (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
      ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ)) ≤
      C * (Polynomial.polyNorm R : ℝ) ^ ε := by
    by_cases hdq : R.natDegree ≤ q
    · have hωq : (2 : ℝ) ^ polyOmega R ≤ (2 : ℝ) ^ q :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ((polyOmega_le_natDegree R).trans hdq)
      have hd_le : (R.natDegree : ℝ) ≤ (q : ℝ) := by exact_mod_cast hdq
      have hNq : (Polynomial.polyNorm R : ℝ) ≤ (q : ℝ) ^ q := by
        rw [hR.polyNorm, Nat.cast_pow]
        exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hdq
      have hdiv_le : (Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ) ≤ (q : ℝ) ^ q :=
        (div_le_self hN_pos.le (by exact_mod_cast hφs_pos_nat)).trans hNq
      have hlhs_B₀ : (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
          ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ)) ≤ B₀ :=
        mul_le_mul (mul_le_mul hωq hd_le (Nat.cast_nonneg _) (by positivity))
          hdiv_le (by positivity) (by positivity)
      have hB₀_C : B₀ ≤ C := (by linarith : B₀ ≤ B₀ + 1).trans (le_max_left _ _)
      calc (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
            ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ))
        _ ≤ C * 1 := by linarith
        _ ≤ C * (Polynomial.polyNorm R : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.one_le_rpow hN1 hε.le) hC_pos.le
    · push Not at hdq
      set L := logBaseQ Fq (logBaseQ Fq (Polynomial.polyNorm R : ℝ))
      have hL_pos : 0 < L := zero_lt_one.trans (one_lt_logBaseQ_logBaseQ_polyNorm hR hdq)
      have hb1 := polyNorm_div_log_log_le_polyTotient hR hdq
      have hb2 := polyTotient_div_log_log_le_polyPrimitiveTotient hq hR hdq
      have hcomb : Real.exp (-14) * ((Polynomial.polyNorm R : ℝ) / L ^ 2) ≤
          (polyPrimitiveTotient R : ℝ) := by
        have hexp14 : Real.exp (-14) * ((Polynomial.polyNorm R : ℝ) / L ^ 2) =
            Real.exp (-10) * ((Real.exp (-4) * ((Polynomial.polyNorm R : ℝ) / L)) / L) := by
          rw [show (-14 : ℝ) = -10 + -4 by norm_num, Real.exp_add]; ring
        rw [hexp14]
        exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb1 hL_pos.le)
          (Real.exp_pos _).le).trans hb2
      have hratio : (Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ) ≤
          Real.exp 14 * L ^ 2 := by
        rw [div_le_iff₀ hφs_pos]
        have hmul := mul_le_mul_of_nonneg_left hcomb
          (mul_nonneg (Real.exp_pos 14).le (sq_nonneg L))
        have hlhs_eq :
            (Real.exp 14 * L ^ 2) * (Real.exp (-14) * ((Polynomial.polyNorm R : ℝ) / L ^ 2)) =
              (Polynomial.polyNorm R : ℝ) := by
          have hexp_cancel : Real.exp 14 * Real.exp (-14) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          have hL2_ne : L ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
          calc (Real.exp 14 * L ^ 2) * (Real.exp (-14) * ((Polynomial.polyNorm R : ℝ) / L ^ 2))
            _ = (Real.exp 14 * Real.exp (-14)) * (L ^ 2 * ((Polynomial.polyNorm R : ℝ) / L ^ 2)) :=
                by ring
            _ = (Polynomial.polyNorm R : ℝ) := by
                rw [hexp_cancel, mul_div_cancel₀ _ hL2_ne, one_mul]
        linarith
      have hL_le_2d : L ≤ 2 * (R.natDegree : ℝ) := by
        have hd_pos : (0 : ℝ) < (R.natDegree : ℝ) := by exact_mod_cast (by omega : 0 < R.natDegree)
        have hlog_d : Real.log (R.natDegree : ℝ) ≤ (R.natDegree : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos hd_pos]
        have hlog_q : (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
          have hle := Real.log_le_log two_pos
            (show (2 : ℝ) ≤ (q : ℝ) by exact_mod_cast (by omega : 2 ≤ q))
          linarith [Real.log_two_gt_d9]
        have hL_eq : L = Real.log (R.natDegree : ℝ) / Real.log (q : ℝ) := by
          dsimp only [L]; rw [logBaseQ_polyNorm_of_monic hR, logBaseQ_def]
        rw [hL_eq]
        calc Real.log (R.natDegree : ℝ) / Real.log (q : ℝ)
          _ ≤ Real.log (R.natDegree : ℝ) / (1 / 2 : ℝ) := div_le_div_of_nonneg_left
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R.natDegree)))
              (by norm_num) hlog_q
          _ = 2 * Real.log (R.natDegree : ℝ) := by ring
          _ ≤ 2 * (R.natDegree : ℝ) := by linarith
      have hratio_d : (Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ) ≤
          4 * Real.exp 14 * (R.natDegree : ℝ) ^ 2 := by
        refine hratio.trans ?_
        calc Real.exp 14 * L ^ 2
          _ ≤ Real.exp 14 * (2 * (R.natDegree : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le_2d 2)
                (Real.exp_pos 14).le
          _ = 4 * Real.exp 14 * (R.natDegree : ℝ) ^ 2 := by ring
      have hrpow_mul :
          (Polynomial.polyNorm R : ℝ) ^ (ε / 2) * (Polynomial.polyNorm R : ℝ) ^ (ε / 2) =
            (Polynomial.polyNorm R : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos, add_halves]
      calc (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
            ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ))
        _ ≤ (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
              (4 * Real.exp 14 * (R.natDegree : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hratio_d (by positivity)
        _ = 4 * Real.exp 14 * ((2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) ^ 3) := by ring
        _ ≤ 4 * Real.exp 14 *
              ((C₁ * (Polynomial.polyNorm R : ℝ) ^ (ε / 2)) *
                (C₂ * (Polynomial.polyNorm R : ℝ) ^ (ε / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hC₁ R hR) (hC₂ R hR) (by positivity) (by positivity)) (by positivity)
        _ = (4 * Real.exp 14 * C₁ * C₂) * (Polynomial.polyNorm R : ℝ) ^ ε := by
            rw [← hrpow_mul]; ring
        _ ≤ C * (Polynomial.polyNorm R : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le ε)
  have hscale := mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg hN_pos.le (-(1 : ℝ) / 2))
  have hlhs_eq :
      (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
          ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) =
        ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) /
          (polyPrimitiveTotient R : ℝ) := by
    have hsqrt_eq :
        (Polynomial.polyNorm R : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) =
          (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (Polynomial.polyNorm R : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)
        _ = (Polynomial.polyNorm R : ℝ) ^ (1 : ℝ) *
              (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_one]
        _ = (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_pos]; norm_num
    calc (2 : ℝ) ^ polyOmega R * (R.natDegree : ℝ) *
          ((Polynomial.polyNorm R : ℝ) / (polyPrimitiveTotient R : ℝ)) *
          (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)
      _ = ((2 : ℝ) ^ polyOmega R *
            ((Polynomial.polyNorm R : ℝ) * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2)) *
            (R.natDegree : ℝ)) / (polyPrimitiveTotient R : ℝ) := by ring
      _ = ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) *
            (R.natDegree : ℝ)) / (polyPrimitiveTotient R : ℝ) := by rw [hsqrt_eq]
  have hrhs_eq :
      C * (Polynomial.polyNorm R : ℝ) ^ ε * (Polynomial.polyNorm R : ℝ) ^ (-(1 : ℝ) / 2) =
        C * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) := by
    rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
  rwa [hlhs_eq, hrhs_eq] at hscale

/-- Specialization of `exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le` under
`Odd (Nat.card Fq)`. -/
theorem exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le_of_odd
    {Fq : Type*} [Field Fq] [Finite Fq] (hodd : Odd (Nat.card Fq)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Fq[X], R.Monic →
      ((2 : ℝ) ^ polyOmega R * (Polynomial.polyNorm R : ℝ) ^ ((1 : ℝ) / 2) * (R.natDegree : ℝ)) /
          (polyPrimitiveTotient R : ℝ) ≤
        C * (Polynomial.polyNorm R : ℝ) ^ (ε - (1 : ℝ) / 2) :=
  exists_two_pow_polyOmega_mul_sqrt_mul_deg_div_primitiveTotient_le
    (three_le_natCard_of_odd hodd) hε

end ArithmeticBound

end Papers.arxiv_2306_08493
