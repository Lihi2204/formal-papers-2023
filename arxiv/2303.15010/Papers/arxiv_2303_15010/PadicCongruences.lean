module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Carofiglio, Luigi De Filpo,
   Alessandro Gambini, "$p$-adic valuation of harmonic sums and their connections with
   Wolstenholme primes", arXiv:2303.15010, https://arxiv.org/abs/2303.15010, DOI:
   https://doi.org/10.1007/s13226-023-00387-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Supercongruence.PadicCongruence
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import PaperLib.NumberTheory.Padics.KubotaLeopoldt

/-!
# Rational $p$-adic Big-$O$ Congruences, Clausen–von Staudt, and Kummer's Congruence

Foundational rational $p$-adic congruence and Bernoulli-number infrastructure for
Leonardo Carofiglio, Luigi De Filpo, and Alessandro Gambini,
*$p$-adic valuation of harmonic sums and their connections with Wolstenholme primes*
(`arXiv:2303.15010v1`, `main.tex`):

1. **Rational $p$-adic Big-$O$ relation (`Papers.«arxiv-2303.15010».PadicBigO`)**:
   models $q = O(p^k)$ on $\mathbb{Q}$ via `q = 0 ∨ k ≤ padicValRat p q` so that $0 = O(p^k)$
   holds for every $k \in \mathbb{Z}$ despite Mathlib's totalization `padicValRat p 0 = 0`,
   with complete monotonicity, additive/ring/power-scaling, ultrametric valuation-transport, and
   `Rat.QModEq` bridge lemmas.
2. **Elementary $p$-adic fraction congruences**:
   denominator perturbation modulo $p$, characterization of nonzero rationals with valuation
   $k < 1$ modulo $O(p)$ (pairing `padicValRat p q = k` with `q ≠ 0` to guard Mathlib's
   `padicValRat p 0 = 0`), modular inverse replacement modulo $p^{k+1}$, and prime-power division
   of integer congruences.
3. **Bernoulli generating function, Clausen–von Staudt, and Kummer's congruence**:
   the exponential generating function of `bernoulli`, a counterexample documenting the printed
   $1 - e^t$ denominator sign discrepancy in Definition 2.2, the Clausen–von Staudt theorem and
   its $p$-adic valuation corollaries (carrying `hn : n ≠ 0` on the $\nu_p(B_{2n}) = -1$
   characterization in accordance with $\mathbb{N} = \mathbb{Z}_{\ge 1}$), Kummer's congruence
   modulo $p$ for $B_a / a$, and the specialized congruence between $-B_{p^m(p-1)-2} / 2$ and
   $-B_{p-3} / 3$.

## Main declarations

* `Papers.«arxiv-2303.15010».PadicBigO`,
  `Papers.«arxiv-2303.15010».padicBigO_def`,
  `Papers.«arxiv-2303.15010».padicBigO_iff`,
  `Papers.«arxiv-2303.15010».padicBigO_zero`,
  `Papers.«arxiv-2303.15010».PadicBigO.of_le_padicValRat`,
  `Papers.«arxiv-2303.15010».PadicBigO.le_padicValRat`,
  `Papers.«arxiv-2303.15010».padicBigO_neg`,
  `Papers.«arxiv-2303.15010».PadicBigO.neg`,
  `Papers.«arxiv-2303.15010».PadicBigO.mono`,
  `Papers.«arxiv-2303.15010».PadicBigO.add`,
  `Papers.«arxiv-2303.15010».PadicBigO.sub`,
  `Papers.«arxiv-2303.15010».PadicBigO.sum`,
  `Papers.«arxiv-2303.15010».PadicBigO.sum_sub`,
  `Papers.«arxiv-2303.15010».PadicBigO.symm_sub`,
  `Papers.«arxiv-2303.15010».PadicBigO.trans_sub`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_of_nonneg`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_left_of_nonneg`,
  `Papers.«arxiv-2303.15010».padicBigO_zero_intCast`,
  `Papers.«arxiv-2303.15010».padicBigO_zero_natCast`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_intCast`,
  `Papers.«arxiv-2303.15010».PadicBigO.intCast_mul`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_natCast`,
  `Papers.«arxiv-2303.15010».PadicBigO.natCast_mul`,
  `Papers.«arxiv-2303.15010».PadicBigO.div_prime_pow`,
  `Papers.«arxiv-2303.15010».PadicBigO.div_prime_zpow`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_prime_pow`,
  `Papers.«arxiv-2303.15010».PadicBigO.mul_prime_zpow`,
  `Papers.«arxiv-2303.15010».PadicBigO.padicValRat_eq_of_lt`,
  `Papers.«arxiv-2303.15010».padicBigO_natCast_iff_qModEq`
* `Papers.«arxiv-2303.15010».padicBigO_div_sub_div_add_mul_prime`,
  `Papers.«arxiv-2303.15010».padicValRat_eq_iff_exists_zpow_mul_div_padicBigO`,
  `Papers.«arxiv-2303.15010».padicBigO_div_prime_pow_mul_sub_mul_inv`,
  `Papers.«arxiv-2303.15010».padicBigO_intCast_div_prime_pow`,
  `Papers.«arxiv-2303.15010».padicBigO_intCast_div_prime_zpow`
* `Papers.«arxiv-2303.15010».bernoulli_generating_function`,
  `Papers.«arxiv-2303.15010».negatedBernoulli_clausen_vonStaudt_counterexample`
* `Papers.«arxiv-2303.15010».clausen_vonStaudt`,
  `Papers.«arxiv-2303.15010».neg_one_le_padicValRat_bernoulli_two_mul`,
  `Papers.«arxiv-2303.15010».padicValRat_bernoulli_two_mul_eq_neg_one_iff`,
  `Papers.«arxiv-2303.15010».zero_le_padicValRat_bernoulli_of_not_dvd`,
  `Papers.«arxiv-2303.15010».bernoulli_even_ne_zero`
* `Papers.«arxiv-2303.15010».kummer_congruence_bernoulli_div`,
  `Papers.«arxiv-2303.15010».padicBigO_neg_bernoulli_totient_sub_two_div_two`

## Source correspondence

* `main.tex`, Section 2, Definition 2.2 (lines 185–190):
  `Papers.«arxiv-2303.15010».bernoulli_generating_function`,
  `Papers.«arxiv-2303.15010».negatedBernoulli_clausen_vonStaudt_counterexample`.
* `main.tex`, Section 3, Big-$O$ notation (lines 243–246):
  `Papers.«arxiv-2303.15010».PadicBigO`,
  `Papers.«arxiv-2303.15010».PadicBigO.padicValRat_eq_of_lt`,
  `Papers.«arxiv-2303.15010».padicBigO_natCast_iff_qModEq`.
* `main.tex`, Section 3, Proposition 3.1
  (`\label{equiv_p-adica}`, lines 248–261):
  `Papers.«arxiv-2303.15010».padicBigO_div_sub_div_add_mul_prime`.
* `main.tex`, Section 3, Proposition 3.2
  (`\label{equiv_congr-val}`, lines 263–285):
  `Papers.«arxiv-2303.15010».padicValRat_eq_iff_exists_zpow_mul_div_padicBigO`.
* `main.tex`, Section 3, Lemma 3.7 (lines 360–373):
  `Papers.«arxiv-2303.15010».padicBigO_div_prime_pow_mul_sub_mul_inv`.
* `main.tex`, Section 3, Lemma 3.8 (lines 375–386):
  `Papers.«arxiv-2303.15010».padicBigO_intCast_div_prime_pow`,
  `Papers.«arxiv-2303.15010».padicBigO_intCast_div_prime_zpow`.
* `main.tex`, Section 3, Theorem 3.9 (lines 389–395) and
  Corollary 3.10 (`\label{CorCVS}`, lines 398–404):
  `Papers.«arxiv-2303.15010».clausen_vonStaudt`,
  `Papers.«arxiv-2303.15010».neg_one_le_padicValRat_bernoulli_two_mul`,
  `Papers.«arxiv-2303.15010».padicValRat_bernoulli_two_mul_eq_neg_one_iff`,
  `Papers.«arxiv-2303.15010».zero_le_padicValRat_bernoulli_of_not_dvd`,
  `Papers.«arxiv-2303.15010».bernoulli_even_ne_zero`.
* `main.tex`, Section 4, Theorem 4.1
  (`\label{KummersConguence}`, lines 578–586) and lines 607–613, 640–646:
  `Papers.«arxiv-2303.15010».kummer_congruence_bernoulli_div`,
  `Papers.«arxiv-2303.15010».padicBigO_neg_bernoulli_totient_sub_two_div_two`.
-/

public section

namespace Papers.arxiv_2303_15010

/-! ### Rational $p$-adic Big-$O$ Relation -/

/-- A rational number $q \in \mathbb{Q}$ satisfies $q = O(p^k)$ (`PadicBigO p k q`) if
$q = 0$ or $k \le \nu_p(q)$. Explicitly allowing $q = 0$ ensures $0 = O(p^k)$ for all
$k \in \mathbb{Z}$ despite Mathlib's totalization `padicValRat p 0 = 0`. -/
def PadicBigO (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

/-- Definitional unfolding of `PadicBigO`. -/
theorem padicBigO_def (p : ℕ) (k : ℤ) (q : ℚ) :
    PadicBigO p k q = (q = 0 ∨ k ≤ padicValRat p q) := by
  rfl

/-- Characterization of `PadicBigO` in terms of `padicValRat`. -/
@[grind =]
theorem padicBigO_iff {p : ℕ} {k : ℤ} {q : ℚ} :
    PadicBigO p k q ↔ q = 0 ∨ k ≤ padicValRat p q := by
  exact Iff.rfl

/-- Zero satisfies $0 = O(p^k)$ for every $p \in \mathbb{N}$ and $k \in \mathbb{Z}$. -/
@[simp]
theorem padicBigO_zero (p : ℕ) (k : ℤ) : PadicBigO p k 0 := by
  exact Or.inl rfl

/-- Any valuation lower bound $k \le \nu_p(q)$ implies `PadicBigO p k q`. -/
theorem PadicBigO.of_le_padicValRat {p : ℕ} {k : ℤ} {q : ℚ} (h : k ≤ padicValRat p q) :
    PadicBigO p k q := by
  exact Or.inr h

/-- For a nonzero rational $q \ne 0$, `PadicBigO p k q` yields $k \le \nu_p(q)$. -/
theorem PadicBigO.le_padicValRat {p : ℕ} {k : ℤ} {q : ℚ} (h : PadicBigO p k q) (hq : q ≠ 0) :
    k ≤ padicValRat p q := by
  exact h.resolve_left hq

/-- Negation preserves `PadicBigO`. -/
theorem PadicBigO.neg {p : ℕ} {k : ℤ} {q : ℚ} (h : PadicBigO p k q) : PadicBigO p k (-q) := by
  rcases h with rfl | hle
  · simp
  · exact Or.inr (by simpa only [padicValRat.neg] using hle)

/-- `PadicBigO` is invariant under negation. -/
@[simp]
theorem padicBigO_neg (p : ℕ) (k : ℤ) (q : ℚ) :
    PadicBigO p k (-q) ↔ PadicBigO p k q := by
  exact ⟨fun h ↦ by simpa only [neg_neg] using h.neg, PadicBigO.neg⟩

/-- Monotonicity of `PadicBigO` in the exponent: if $k_1 \le k_2$ and $q = O(p^{k_2})$, then
$q = O(p^{k_1})$. -/
theorem PadicBigO.mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (hk : k₁ ≤ k₂) (h : PadicBigO p k₂ q) :
    PadicBigO p k₁ q := by
  exact h.imp id (le_trans hk)

/-- Ultrametric closure of `PadicBigO` under addition for a prime $p$. -/
theorem PadicBigO.add {p : ℕ} {k : ℤ} {q r : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (hr : PadicBigO p k r) :
    PadicBigO p k (q + r) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa only [zero_add] using hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simpa only [add_zero] using hq
  rcases eq_or_ne (q + r) 0 with hqr0 | hqr0
  · rw [hqr0]
    exact padicBigO_zero p k
  · refine Or.inr (le_trans ?_ (padicValRat.min_le_padicValRat_add hqr0))
    exact le_min (hq.le_padicValRat hq0) (hr.le_padicValRat hr0)

/-- Ultrametric closure of `PadicBigO` under subtraction for a prime $p$. -/
theorem PadicBigO.sub {p : ℕ} {k : ℤ} {q r : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (hr : PadicBigO p k r) :
    PadicBigO p k (q - r) := by
  rw [sub_eq_add_neg]
  exact hq.add hp hr.neg

/-- Finite sums preserve `PadicBigO` for a prime $p$. -/
theorem PadicBigO.sum {ι : Type*} {p : ℕ} {k : ℤ} (hp : p.Prime) (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, PadicBigO p k (f i)) :
    PadicBigO p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Termwise `PadicBigO` congruences lift to differences of finite sums for a prime $p$. -/
theorem PadicBigO.sum_sub {ι : Type*} {p : ℕ} {k : ℤ} (hp : p.Prime) (s : Finset ι)
    {f g : ι → ℚ} (h : ∀ i ∈ s, PadicBigO p k (f i - g i)) :
    PadicBigO p k ((∑ i ∈ s, f i) - ∑ i ∈ s, g i) := by
  rw [← Finset.sum_sub_distrib]
  exact PadicBigO.sum hp s h

/-- Symmetry of `PadicBigO` on differences: if $x - y = O(p^k)$, then $y - x = O(p^k)$. -/
theorem PadicBigO.symm_sub {p : ℕ} {k : ℤ} {x y : ℚ} (h : PadicBigO p k (x - y)) :
    PadicBigO p k (y - x) := by
  simpa only [neg_sub] using h.neg

/-- Transitivity of `PadicBigO` on differences for a prime $p$: if $x - y = O(p^k)$ and
$y - z = O(p^k)$, then $x - z = O(p^k)$. -/
theorem PadicBigO.trans_sub {p : ℕ} {k : ℤ} {x y z : ℚ} (hp : p.Prime)
    (hxy : PadicBigO p k (x - y)) (hyz : PadicBigO p k (y - z)) :
    PadicBigO p k (x - z) := by
  rw [show x - z = (x - y) + (y - z) by ring]
  exact hxy.add hp hyz

/-- Multiplicative law for `PadicBigO` at a prime $p$: if $q = O(p^{k_1})$ and
$r = O(p^{k_2})$, then $q r = O(p^{k_1 + k_2})$. -/
theorem PadicBigO.mul {p : ℕ} {k₁ k₂ : ℤ} {q r : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k₁ q) (hr : PadicBigO p k₂ r) :
    PadicBigO p (k₁ + k₂) (q * r) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  refine Or.inr ?_
  rw [padicValRat.mul hq0 hr0]
  exact add_le_add (hq.le_padicValRat hq0) (hr.le_padicValRat hr0)

/-- Right multiplication by a $p$-adically integral rational ($r = O(p^0)$) preserves
`PadicBigO p k`. -/
theorem PadicBigO.mul_of_nonneg {p : ℕ} {k : ℤ} {q r : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (hr : PadicBigO p 0 r) :
    PadicBigO p k (q * r) := by
  simpa only [add_zero] using hq.mul hp hr

/-- Left multiplication by a $p$-adically integral rational ($r = O(p^0)$) preserves
`PadicBigO p k`. -/
theorem PadicBigO.mul_left_of_nonneg {p : ℕ} {k : ℤ} {q r : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (hr : PadicBigO p 0 r) :
    PadicBigO p k (r * q) := by
  simpa only [zero_add] using hr.mul hp hq

/-- Every integer cast is $O(p^0)$ in $\mathbb{Q}$. -/
theorem padicBigO_zero_intCast (p : ℕ) (z : ℤ) : PadicBigO p 0 (z : ℚ) := by
  exact Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)

/-- Every natural-number cast is $O(p^0)$ in $\mathbb{Q}$. -/
theorem padicBigO_zero_natCast (p n : ℕ) : PadicBigO p 0 (n : ℚ) := by
  exact Or.inr (zero_le_padicValRat_of_nat n)

/-- Multiplying `PadicBigO p k q` on the right by an integer cast preserves `PadicBigO p k`. -/
theorem PadicBigO.mul_intCast {p : ℕ} {k : ℤ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (z : ℤ) :
    PadicBigO p k (q * (z : ℚ)) :=
  hq.mul_of_nonneg hp (padicBigO_zero_intCast p z)

/-- Multiplying `PadicBigO p k q` on the left by an integer cast preserves `PadicBigO p k`. -/
theorem PadicBigO.intCast_mul {p : ℕ} {k : ℤ} {q : ℚ} (hp : p.Prime)
    (z : ℤ) (hq : PadicBigO p k q) :
    PadicBigO p k ((z : ℚ) * q) :=
  hq.mul_left_of_nonneg hp (padicBigO_zero_intCast p z)

/-- Multiplying `PadicBigO p k q` on the right by a natural-number cast preserves
`PadicBigO p k`. -/
theorem PadicBigO.mul_natCast {p : ℕ} {k : ℤ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) (n : ℕ) :
    PadicBigO p k (q * (n : ℚ)) :=
  hq.mul_of_nonneg hp (padicBigO_zero_natCast p n)

/-- Multiplying `PadicBigO p k q` on the left by a natural-number cast preserves
`PadicBigO p k`. -/
theorem PadicBigO.natCast_mul {p : ℕ} {k : ℤ} {q : ℚ} (hp : p.Prime)
    (n : ℕ) (hq : PadicBigO p k q) :
    PadicBigO p k ((n : ℚ) * q) :=
  hq.mul_left_of_nonneg hp (padicBigO_zero_natCast p n)

/-- Dividing $q = O(p^{k + m})$ by $p^m$ ($m \in \mathbb{Z}$) yields $q / p^m = O(p^k)$. -/
theorem PadicBigO.div_prime_zpow {p : ℕ} {k m : ℤ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p (k + m) q) :
    PadicBigO p k (q / (p : ℚ) ^ m) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have hp0 : (p : ℚ) ^ m ≠ 0 := zpow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
    refine Or.inr ?_
    rw [padicValRat.div hq0 hp0, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]
    have hle := hq.le_padicValRat hq0
    omega

/-- Dividing $q = O(p^{k + m})$ by $p^m$ ($m \in \mathbb{N}$) yields $q / p^m = O(p^k)$. -/
theorem PadicBigO.div_prime_pow {p : ℕ} {k : ℤ} {m : ℕ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p (k + (m : ℤ)) q) :
    PadicBigO p k (q / (p : ℚ) ^ m) := by
  simpa only [zpow_natCast] using hq.div_prime_zpow hp

/-- Multiplying $q = O(p^k)$ by $p^m$ ($m \in \mathbb{Z}$) yields $p^m q = O(p^{k + m})$. -/
theorem PadicBigO.mul_prime_zpow {p : ℕ} {k m : ℤ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) :
    PadicBigO p (k + m) ((p : ℚ) ^ m * q) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  · have hp0 : (p : ℚ) ^ m ≠ 0 := zpow_ne_zero m (Nat.cast_ne_zero.mpr hp.ne_zero)
    refine Or.inr ?_
    rw [padicValRat.mul hp0 hq0, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]
    have hle := hq.le_padicValRat hq0
    omega

/-- Multiplying $q = O(p^k)$ by $p^m$ ($m \in \mathbb{N}$) yields $p^m q = O(p^{k + m})$. -/
theorem PadicBigO.mul_prime_pow {p : ℕ} {k : ℤ} {m : ℕ} {q : ℚ} (hp : p.Prime)
    (hq : PadicBigO p k q) :
    PadicBigO p (k + (m : ℤ)) ((p : ℚ) ^ m * q) := by
  simpa only [zpow_natCast] using hq.mul_prime_zpow hp (m := (m : ℤ))

/-- Ultrametric valuation transport across `PadicBigO`: if $x - y = O(p^k)$ for a prime $p$,
$y \ne 0$, and $\nu_p(y) < k$, then $x \ne 0$ and $\nu_p(x) = \nu_p(y)$. -/
theorem PadicBigO.padicValRat_eq_of_lt {p : ℕ} {k : ℤ} {x y : ℚ} (hp : p.Prime)
    (h : PadicBigO p k (x - y)) (hy : y ≠ 0) (hvy : padicValRat p y < k) :
    x ≠ 0 ∧ padicValRat p x = padicValRat p y := by
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne (x - y) 0 with hxy0 | hxy0
  · have hxy : x = y := sub_eq_zero.mp hxy0
    exact ⟨hxy ▸ hy, congrArg (padicValRat p) hxy⟩
  · have hle : k ≤ padicValRat p (x - y) := h.le_padicValRat hxy0
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [zero_sub, padicValRat.neg] at hle
      omega
    have hsum : y + (x - y) = x := add_sub_cancel y x
    have hv : padicValRat p (y + (x - y)) = padicValRat p y :=
      padicValRat.add_eq_of_lt (hsum.symm ▸ hx0) hy hxy0 (lt_of_lt_of_le hvy hle)
    exact ⟨hx0, hsum ▸ hv⟩

/-- For any prime $p$ and exponent $m \ge 1$, `PadicBigO p (m : ℤ) (x - y)` coincides with
modular congruence `Rat.QModEq (p ^ m) x y`. -/
theorem padicBigO_natCast_iff_qModEq {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {x y : ℚ} :
    PadicBigO p (m : ℤ) (x - y) ↔ Rat.QModEq (p ^ m) x y := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Rat.qModEq_prime_pow_iff_padicValRat hm, padicBigO_iff, sub_eq_zero]

/-! ### Elementary $p$-adic Fraction Congruences -/

private lemma int_ne_zero_and_padicValRat_eq_zero_of_isCoprime {p : ℕ} (hp : p.Prime) {b : ℤ}
    (hb : IsCoprime b (p : ℤ)) : b ≠ 0 ∧ padicValRat p (b : ℚ) = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd : ¬ (p : ℤ) ∣ b := hpZ.coprime_iff_not_dvd.mp hb.symm
  have hb0 : b ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero (p : ℤ))
  refine ⟨hb0, ?_⟩
  rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hndvd, Nat.cast_zero]

private lemma padicBigO_zero_div_of_isCoprime {p : ℕ} (hp : p.Prime) (a : ℤ) {b : ℤ}
    (hb : IsCoprime b (p : ℤ)) : PadicBigO p 0 ((a : ℚ) / (b : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb0, hvb⟩ := int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp hb
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · refine Or.inr ?_
    rw [padicValRat.div (Int.cast_ne_zero.mpr ha0) (Int.cast_ne_zero.mpr hb0), hvb, sub_zero,
      padicValRat.of_int]
    exact Int.natCast_nonneg _

/-- Perturbing an integer denominator $b$ coprime to a prime $p$ by any multiple $h p$ changes
$a / b$ by $O(p)$: $\frac{a}{b} - \frac{a}{b + h p} = O(p)$. -/
theorem padicBigO_div_sub_div_add_mul_prime {p : ℕ} (hp : p.Prime) (a b h : ℤ)
    (hb : IsCoprime b (p : ℤ)) :
    PadicBigO p 1 ((a : ℚ) / b - (a : ℚ) / (b + h * p)) := by
  have hbp : IsCoprime (b + h * (p : ℤ)) (p : ℤ) := by
    simpa only [add_comm b (h * (p : ℤ)), mul_comm h (p : ℤ)] using hb.add_mul_right_left h
  have hb0 : (b : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp hb).1
  have hbp0 : ((b : ℚ) + (h : ℚ) * (p : ℚ)) ≠ 0 := by
    have hbpZ : b + h * (p : ℤ) ≠ 0 :=
      (int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp hbp).1
    exact_mod_cast hbpZ
  have hEq : (a : ℚ) / b - (a : ℚ) / (b + h * p) =
      (p : ℚ) ^ (1 : ℕ) * (((a * h : ℤ) : ℚ) / ((b * (b + h * (p : ℤ)) : ℤ) : ℚ)) := by
    have hden0 : (((b * (b + h * (p : ℤ)) : ℤ) : ℚ)) ≠ 0 := by
      push_cast
      exact mul_ne_zero hb0 hbp0
    push_cast
    field_simp [hb0, hbp0]
    ring
  rw [hEq]
  have hInt : PadicBigO p 0 (((a * h : ℤ) : ℚ) / ((b * (b + h * (p : ℤ)) : ℤ) : ℚ)) :=
    padicBigO_zero_div_of_isCoprime hp (a * h) (hb.mul_left hbp)
  simpa using hInt.mul_prime_pow hp (m := 1)

/-- For a prime $p$, a rational $q \in \mathbb{Q}$, and an integer $k < 1$, one has $q \ne 0$ and
$\nu_p(q) = k$ if and only if there exist integers $a, b$ with $b \ne 0$ and
$\gcd(a, p) = \gcd(b, p) = 1$ such that $q - p^k \frac{a}{b} = O(p)$. -/
theorem padicValRat_eq_iff_exists_zpow_mul_div_padicBigO {p : ℕ} (hp : p.Prime)
    {q : ℚ} {k : ℤ} (hk : k < 1) :
    (q ≠ 0 ∧ padicValRat p q = k) ↔
      ∃ a b : ℤ, b ≠ 0 ∧ IsCoprime a (p : ℤ) ∧ IsCoprime b (p : ℤ) ∧
        PadicBigO p 1 (q - (p : ℚ) ^ k * ((a : ℚ) / b)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℚ) ^ k ≠ 0 := zpow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine ⟨fun ⟨hq0, hvq⟩ ↦ ?_, fun ⟨a, b, hb0, haC, hbC, hO⟩ ↦ ?_⟩
  · set r : ℚ := q / (p : ℚ) ^ k
    have hr0 : r ≠ 0 := div_ne_zero hq0 hp0
    have hvr : padicValRat p r = 0 := by
      rw [padicValRat.div hq0 hp0, hvq, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one,
        sub_self]
    obtain ⟨hNumNdvd, hDenNdvd⟩ := (padicValRat.eq_zero_iff hr0).mp hvr
    have haC : IsCoprime r.num (p : ℤ) := by
      refine (hpZ.coprime_iff_not_dvd.mpr fun hdvd ↦ hNumNdvd ?_).symm
      exact Int.ofNat_dvd_left.mp hdvd
    have hbC : IsCoprime (r.den : ℤ) (p : ℤ) := by
      refine (hpZ.coprime_iff_not_dvd.mpr fun hdvd ↦ hDenNdvd ?_).symm
      exact Int.ofNat_dvd.mp hdvd
    refine ⟨r.num, r.den, Int.natCast_ne_zero.mpr r.den_ne_zero, haC, hbC, ?_⟩
    have hEq : q - (p : ℚ) ^ k * ((r.num : ℚ) / ((r.den : ℤ) : ℚ)) = 0 := by
      rw [Int.cast_natCast, Rat.num_div_den r]
      dsimp only [r]
      rw [mul_div_cancel₀ _ hp0, sub_self]
    rw [hEq]
    exact padicBigO_zero p 1
  · obtain ⟨ha0, hva⟩ := int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp haC
    obtain ⟨_, hvb⟩ := int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp hbC
    set y : ℚ := (p : ℚ) ^ k * ((a : ℚ) / b)
    have hab0 : (a : ℚ) / (b : ℚ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr ha0) (Int.cast_ne_zero.mpr hb0)
    have hy0 : y ≠ 0 := mul_ne_zero hp0 hab0
    have hvy : padicValRat p y = k := by
      dsimp only [y]
      rw [padicValRat.mul hp0 hab0, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one,
        padicValRat.div (Int.cast_ne_zero.mpr ha0) (Int.cast_ne_zero.mpr hb0), hva, hvb,
        sub_self, add_zero]
    obtain ⟨hq0, hvEq⟩ := hO.padicValRat_eq_of_lt hp hy0 (hvy ▸ hk)
    exact ⟨hq0, hvEq.trans hvy⟩

/-- Replacing division by $b$ (with $\gcd(b, p) = 1$) inside $\frac{a}{p^k b}$ by multiplication
with an inverse $b_{\mathrm{inv}}$ modulo $p^{k+1}$ introduces an $O(p)$ error:
$\frac{a}{p^k b} - \frac{a b_{\mathrm{inv}}}{p^k} = O(p)$. -/
theorem padicBigO_div_prime_pow_mul_sub_mul_inv {p : ℕ} (hp : p.Prime) (a b bInv : ℤ) (k : ℕ)
    (hb : IsCoprime b (p : ℤ)) (hInv : b * bInv ≡ 1 [ZMOD (p : ℤ) ^ (k + 1)]) :
    PadicBigO p 1 ((a : ℚ) / ((p : ℚ) ^ k * b) - (a * bInv : ℚ) / (p : ℚ) ^ k) := by
  obtain ⟨t, ht⟩ : (p : ℤ) ^ (k + 1) ∣ 1 - b * bInv :=
    Int.modEq_iff_dvd.mp hInv
  have hb0 : (b : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (int_ne_zero_and_padicValRat_eq_zero_of_isCoprime hp hb).1
  have hpk0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hEq : (a : ℚ) / ((p : ℚ) ^ k * b) - (a * bInv : ℚ) / (p : ℚ) ^ k =
      (p : ℚ) ^ (1 : ℕ) * (((a * t : ℤ) : ℚ) / (b : ℚ)) := by
    have htQ : (1 : ℚ) - (b : ℚ) * (bInv : ℚ) = (p : ℚ) ^ k * (p : ℚ) * (t : ℚ) := by
      have hCast := congrArg (Int.cast : ℤ → ℚ) ht
      simpa [pow_succ] using hCast
    push_cast
    field_simp [hb0, hpk0]
    linear_combination (a : ℚ) * htQ
  rw [hEq]
  simpa using (padicBigO_zero_div_of_isCoprime hp (a * t) hb).mul_prime_pow hp (m := 1)

/-- Dividing an integer congruence $a - b = O(p^{k + 1})$ ($k \in \mathbb{Z}$) by $p^k$ yields
$\frac{a}{p^k} - \frac{b}{p^k} = O(p)$. -/
theorem padicBigO_intCast_div_prime_zpow {p : ℕ} (hp : p.Prime) {a b k : ℤ}
    (h : PadicBigO p (k + 1) ((a : ℚ) - b)) :
    PadicBigO p 1 ((a : ℚ) / (p : ℚ) ^ k - (b : ℚ) / (p : ℚ) ^ k) := by
  rw [← sub_div]
  rw [add_comm] at h
  exact h.div_prime_zpow hp

/-- Dividing an integer congruence $a - b = O(p^{k + 1})$ ($k \in \mathbb{N}$) by $p^k$ yields
$\frac{a}{p^k} - \frac{b}{p^k} = O(p)$. -/
theorem padicBigO_intCast_div_prime_pow {p : ℕ} (hp : p.Prime) {a b : ℤ} {k : ℕ}
    (h : PadicBigO p ((k : ℤ) + 1) ((a : ℚ) - b)) :
    PadicBigO p 1 ((a : ℚ) / (p : ℚ) ^ k - (b : ℚ) / (p : ℚ) ^ k) := by
  simpa only [zpow_natCast] using padicBigO_intCast_div_prime_zpow hp h

/-! ### Bernoulli Generating Function and Sign-Discrepancy Counterexample -/

/-- Exponential generating function identity for the standard Bernoulli numbers `bernoulli`:
$\left(\sum_{k=0}^\infty \frac{B_k}{k!} X^k\right) (e^X - 1) = X$ in
$\mathbb{Q}\llbracket X \rrbracket$. -/
theorem bernoulli_generating_function :
    (PowerSeries.mk fun k ↦ bernoulli k / (k.factorial : ℚ)) * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X := by
  simpa [bernoulliPowerSeries] using bernoulliPowerSeries_mul_exp_sub_one ℚ

/-- Any rational sequence `bSeq` defined by the negated exponential generating function
$\left(\sum_{k=0}^\infty \frac{b_k}{k!} X^k\right) (1 - e^X) = X$ satisfies $b_2 = -1/6$, so its
Clausen–von Staudt sum at $2n = 2$ equals $-1/6 + 1/2 + 1/3 = 2/3 \notin \mathbb{Z}$. -/
theorem negatedBernoulli_clausen_vonStaudt_counterexample {bSeq : ℕ → ℚ}
    (hb : (PowerSeries.mk fun k ↦ bSeq k / (k.factorial : ℚ)) * (1 - PowerSeries.exp ℚ) =
      PowerSeries.X) :
    bSeq 2 = -1 / 6 ∧
      bSeq 2 + (∑ p ∈ Finset.range 4 with p.Prime ∧ (p - 1) ∣ 2, (1 : ℚ) / p) ∉
        Set.range Int.cast := by
  have hexp_ne : PowerSeries.exp ℚ - 1 ≠ 0 := by
    intro h0
    have hc1 := congrArg (PowerSeries.coeff 1) h0
    simp at hc1
  have hNegEq : -(PowerSeries.mk fun k ↦ bSeq k / (k.factorial : ℚ)) =
      PowerSeries.mk fun k ↦ bernoulli k / (k.factorial : ℚ) := by
    apply mul_right_cancel₀ hexp_ne
    rw [bernoulli_generating_function,
      show -(PowerSeries.mk fun k ↦ bSeq k / (k.factorial : ℚ)) * (PowerSeries.exp ℚ - 1) =
        (PowerSeries.mk fun k ↦ bSeq k / (k.factorial : ℚ)) * (1 - PowerSeries.exp ℚ) by ring,
      hb]
  have hb2 : bSeq 2 = -1 / 6 := by
    have hc2 := congrArg (PowerSeries.coeff 2) hNegEq
    simp only [map_neg, PowerSeries.coeff_mk, bernoulli_two] at hc2
    norm_num [Nat.factorial] at hc2
    linarith
  refine ⟨hb2, ?_⟩
  have hFilt : ({p ∈ Finset.range 4 | p.Prime ∧ (p - 1) ∣ 2} : Finset ℕ) = {2, 3} := by
    decide
  rw [hb2, hFilt, Finset.sum_pair (by decide)]
  rintro ⟨z, hz⟩
  have hz3 : (3 : ℤ) * z = 2 := by
    have hQ : (3 : ℚ) * (z : ℚ) = 2 := by
      push_cast at hz ⊢
      linarith
    exact_mod_cast hQ
  omega

/-! ### Clausen–von Staudt Theorem and $p$-adic Valuation of Bernoulli Numbers -/

/-- **Clausen–von Staudt theorem**: for every $n \in \mathbb{N}$,
$B_{2n} + \sum_{p\text{ prime},\, (p - 1) \mid 2n} \frac{1}{p} \in \mathbb{Z}$. -/
theorem clausen_vonStaudt (n : ℕ) :
    bernoulli (2 * n) +
      (∑ p ∈ Finset.range (2 * n + 2) with p.Prime ∧ (p - 1) ∣ 2 * n, (1 : ℚ) / p) ∈
        Set.range Int.cast :=
  Bernoulli.vonStaudt_clausen n

/-- Every even-indexed Bernoulli number $B_k$ is nonzero. -/
theorem bernoulli_even_ne_zero {k : ℕ} (hk : Even k) : bernoulli k ≠ 0 := by
  obtain ⟨n, rfl⟩ := hk
  rw [← two_mul]
  exact Bernoulli.bernoulli_two_mul_ne_zero n

/-- If $k$ is even and $(p - 1) \nmid k$ for a prime $p$, then $\nu_p(B_k) \ge 0$. -/
theorem zero_le_padicValRat_bernoulli_of_not_dvd {p k : ℕ} (hp : p.Prime)
    (hk_even : Even k) (hndvd : ¬ (p - 1) ∣ k) :
    (0 : ℤ) ≤ padicValRat p (bernoulli k) := by
  obtain ⟨n, rfl⟩ := hk_even
  rw [← two_mul] at hndvd ⊢
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact (hndvd (dvd_zero (p - 1))).elim
    · exact hpos
  have hnd_den : ¬ p ∣ (bernoulli (2 * n)).den :=
    mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hn).mp hndvd
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd hnd_den, Nat.cast_zero, sub_zero]
  exact Int.natCast_nonneg _

/-- For every prime $p$ and every $n \in \mathbb{N}$, $\nu_p(B_{2n}) \ge -1$. -/
theorem neg_one_le_padicValRat_bernoulli_two_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (-1 : ℤ) ≤ padicValRat p (bernoulli (2 * n)) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_cases hdvd : (p - 1) ∣ 2 * n
    · rw [Bernoulli.padicValRat_bernoulli hn hdvd]
    · have h0 := zero_le_padicValRat_bernoulli_of_not_dvd hp ⟨n, by ring⟩ hdvd
      omega

/-- For every prime $p$ and nonzero $n \in \mathbb{N}$, $\nu_p(B_{2n}) = -1$ if and only if
$(p - 1) \mid 2n$. -/
theorem padicValRat_bernoulli_two_mul_eq_neg_one_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    padicValRat p (bernoulli (2 * n)) = -1 ↔ (p - 1) ∣ 2 * n := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hv ↦ ?_, Bernoulli.padicValRat_bernoulli (Nat.pos_of_ne_zero hn)⟩
  by_contra hndvd
  have h0 := zero_le_padicValRat_bernoulli_of_not_dvd hp ⟨n, by ring⟩ hndvd
  omega

/-! ### Kummer's Congruence for $B_a / a$ Modulo $p$ -/

private lemma padicBigO_of_padic_norm_le {p n : ℕ} [Fact p.Prime] {q : ℚ}
    (h : ‖(q : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    PadicBigO p (n : ℤ) q := by
  have hp : p.Prime := Fact.out
  rcases eq_or_ne q 0 with rfl | hq
  · exact padicBigO_zero p n
  · refine Or.inr ?_
    rw [Padic.eq_padicNorm, padicNorm.eq_zpow_of_ne_zero hq] at h
    push_cast at h
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hz := (zpow_le_zpow_iff_right₀ hp1).mp h
    omega

private lemma add_three_le_prime_pow_succ {p : ℕ} (hp5 : 5 ≤ p) (d : ℕ) :
    d + 3 ≤ p ^ (d + 1) := by
  induction d with
  | zero =>
    rw [zero_add, zero_add, pow_one]
    omega
  | succ d ih =>
    rw [pow_succ']
    calc d + 1 + 3
        ≤ 5 * (d + 3) := by omega
      _ ≤ p * p ^ (d + 1) := Nat.mul_le_mul hp5 ih

private lemma padicBigO_prime_pow_mul_bernoulli_div {p k : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hk_even : Even k) (hnk : ¬ (p - 1) ∣ k) :
    PadicBigO p 1 ((p : ℚ) ^ (k - 1) * bernoulli k / (k : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := fun h0 ↦ hnk (h0 ▸ dvd_zero (p - 1))
  have hk2 : 2 ≤ k := by
    obtain ⟨n, rfl⟩ := hk_even
    omega
  have hp_pow_ne : (p : ℚ) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hB_ne : bernoulli k ≠ 0 := bernoulli_even_ne_zero hk_even
  have hkQ_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  refine Or.inr ?_
  rw [padicValRat.div (mul_ne_zero hp_pow_ne hB_ne) hkQ_ne,
    padicValRat.mul hp_pow_ne hB_ne, padicValRat.pow, padicValRat.self hp.one_lt, mul_one,
    padicValRat.of_nat]
  have hB0 : (0 : ℤ) ≤ padicValRat p (bernoulli k) :=
    zero_le_padicValRat_bernoulli_of_not_dvd hp hk_even hnk
  have hm_le : multiplicity p k + 2 ≤ k := by
    rcases hmult : multiplicity p k with _ | d
    · omega
    · have hdvd : p ^ (d + 1) ∣ k := hmult ▸ pow_multiplicity_dvd p k
      have hpow_le : p ^ (d + 1) ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdvd
      exact le_trans (add_three_le_prime_pow_succ hp5 d) hpow_le
  omega

/-- **Kummer's congruence**: if $p$ is prime and $a, b \in \mathbb{N}$ are even indices not
divisible by $p - 1$ satisfying $a \equiv b \pmod{p - 1}$, then
$\frac{B_a}{a} - \frac{B_b}{b} = O(p)$. -/
theorem kummer_congruence_bernoulli_div {p a b : ℕ} (hp : p.Prime)
    (ha : Even a) (hb : Even b) (hna : ¬ (p - 1) ∣ a) (hnb : ¬ (p - 1) ∣ b)
    (hab : a ≡ b [MOD (p - 1)]) :
    PadicBigO p 1 (bernoulli a / (a : ℚ) - bernoulli b / (b : ℚ)) := by
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra! hlt
    interval_cases p
    · exact hna (one_dvd a)
    · obtain ⟨k, rfl⟩ := ha
      exact hna ⟨k, by ring⟩
    · exact absurd hp (by decide)
  have : Fact p.Prime := ⟨hp⟩
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ hna (h0 ▸ dvd_zero (p - 1))
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hnb (h0 ▸ dvd_zero (p - 1))
  have htot : (p ^ 1).totient = p - 1 := by rw [pow_one, Nat.totient_prime hp]
  have hmod1 : a ≡ b [MOD (p ^ 1).totient] := htot.symm ▸ hab
  have hNorm :=
    (AbstractMeasure.norm_one_sub_p_pow_mul_bernoulli_div_sub_le (p := p)
      le_rfl ha1 hb1 hna hmod1).2.2
  set qKum : ℚ :=
    (1 - (p : ℚ) ^ (a - 1)) * bernoulli a / (a : ℚ) -
      (1 - (p : ℚ) ^ (b - 1)) * bernoulli b / (b : ℚ)
  have hOKum : PadicBigO p 1 qKum := by
    refine padicBigO_of_padic_norm_le (p := p) (n := 1) ?_
    simpa [qKum] using hNorm
  have hOa : PadicBigO p 1 ((p : ℚ) ^ (a - 1) * bernoulli a / (a : ℚ)) :=
    padicBigO_prime_pow_mul_bernoulli_div hp hp5 ha hna
  have hOb : PadicBigO p 1 ((p : ℚ) ^ (b - 1) * bernoulli b / (b : ℚ)) :=
    padicBigO_prime_pow_mul_bernoulli_div hp hp5 hb hnb
  have hSplit : bernoulli a / (a : ℚ) - bernoulli b / (b : ℚ) =
      qKum + (p : ℚ) ^ (a - 1) * bernoulli a / (a : ℚ) -
        (p : ℚ) ^ (b - 1) * bernoulli b / (b : ℚ) := by
    dsimp only [qKum]
    ring
  rw [hSplit]
  exact (hOKum.add hp hOa).sub hp hOb

/-- For every prime $p \ge 5$ and integer $m \ge 2$, Kummer's congruence and denominator reduction
modulo $p$ yield $-\frac{B_{p^m(p-1)-2}}{2} - \left(-\frac{B_{p-3}}{3}\right) = O(p)$. -/
theorem padicBigO_neg_bernoulli_totient_sub_two_div_two {p m : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hm : 2 ≤ m) :
    PadicBigO p 1
      (-(bernoulli (p ^ m * (p - 1) - 2) / 2) - (-(bernoulli (p - 3) / 3))) := by
  set A : ℕ := p ^ m * (p - 1) - 2
  set B : ℕ := p - 3
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp1_even : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k, by omega⟩
  have hB_even : Even B := by
    obtain ⟨k, hk⟩ := hp_odd
    exact ⟨k - 1, by dsimp only [B]; omega⟩
  have hpm_pos : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
  have hprod_ge : 4 ≤ p ^ m * (p - 1) := by
    calc 4 = 1 * 4 := by norm_num
      _ ≤ p ^ m * (p - 1) := Nat.mul_le_mul hpm_pos (by omega)
  have hA_even : Even A := by
    obtain ⟨k, hk⟩ := hp1_even
    refine ⟨p ^ m * k - 1, ?_⟩
    have hmul : p ^ m * (p - 1) = 2 * (p ^ m * k) := by rw [hk]; ring
    dsimp only [A]
    omega
  have hndvdA : ¬ (p - 1) ∣ A := by
    intro hdvd
    have hdvd_tot : (p - 1) ∣ p ^ m * (p - 1) := dvd_mul_left (p - 1) (p ^ m)
    have hdvd2 : (p - 1) ∣ 2 := by
      have hsub := Nat.dvd_sub hdvd_tot hdvd
      rwa [show p ^ m * (p - 1) - A = 2 by dsimp only [A]; omega] at hsub
    have hle2 : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hndvdB : ¬ (p - 1) ∣ B :=
    Nat.not_dvd_of_pos_of_lt (by dsimp only [B]; omega) (by dsimp only [B]; omega)
  have hmod : A ≡ B [MOD (p - 1)] := by
    apply Nat.ModEq.add_right_cancel' 2
    have hA2 : A + 2 = p ^ m * (p - 1) := by dsimp only [A]; omega
    have hB2 : B + 2 = 1 * (p - 1) := by dsimp only [B]; omega
    rw [hA2, hB2, Nat.ModEq, Nat.mul_mod_left, Nat.mul_mod_left]
  have hKum : PadicBigO p 1 (bernoulli A / (A : ℚ) - bernoulli B / (B : ℚ)) :=
    kummer_congruence_bernoulli_div hp hA_even hB_even hndvdA hndvdB hmod
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop2 : IsCoprime (-2 : ℤ) (p : ℤ) := by
    refine (hpZ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hdvdN : p ∣ 2 := Int.ofNat_dvd.mp (dvd_neg.mpr hdvd)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvdN
    omega
  have hcop3 : IsCoprime (-3 : ℤ) (p : ℤ) := by
    refine (hpZ.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hdvdN : p ∣ 3 := Int.ofNat_dvd.mp (dvd_neg.mpr hdvd)
    have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvdN
    omega
  have hAQ : (A : ℚ) = ((-2 : ℤ) : ℚ) + (((p ^ (m - 2) * p * (p - 1) : ℕ) : ℤ) : ℚ) * (p : ℚ) := by
    have hpow : p ^ m = p ^ (m - 2) * p * p := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add, sq, ← mul_assoc]
    have hZ : (A : ℤ) = -2 + ((p ^ (m - 2) * p * (p - 1) : ℕ) : ℤ) * (p : ℤ) := by
      dsimp only [A]
      rw [Int.ofNat_sub (by omega : 2 ≤ p ^ m * (p - 1)), hpow]
      push_cast
      ring
    exact_mod_cast hZ
  have hStepA : PadicBigO p 1 (-(bernoulli A / 2) - bernoulli A / (A : ℚ)) := by
    have hDiv := padicBigO_div_sub_div_add_mul_prime hp 1 (-2)
      ((p ^ (m - 2) * p * (p - 1) : ℕ) : ℤ) hcop2
    rw [← hAQ] at hDiv
    have hBA : PadicBigO p 0 (bernoulli A) :=
      Or.inr (zero_le_padicValRat_bernoulli_of_not_dvd hp hA_even hndvdA)
    have hMul := hDiv.mul_left_of_nonneg hp hBA
    have hEq : bernoulli A * (((1 : ℤ) : ℚ) / ((-2 : ℤ) : ℚ) - ((1 : ℤ) : ℚ) / (A : ℚ)) =
        -(bernoulli A / 2) - bernoulli A / (A : ℚ) := by
      push_cast
      ring
    rwa [hEq] at hMul
  have hBQ : (B : ℚ) = ((-3 : ℤ) : ℚ) + (1 : ℤ) * (p : ℚ) := by
    have hZ : (B : ℤ) = -3 + 1 * (p : ℤ) := by
      dsimp only [B]
      omega
    exact_mod_cast hZ
  have hStepB : PadicBigO p 1 (bernoulli B / (B : ℚ) - (-(bernoulli B / 3))) := by
    have hDiv := (padicBigO_div_sub_div_add_mul_prime hp 1 (-3) 1 hcop3).symm_sub
    rw [← hBQ] at hDiv
    have hBB : PadicBigO p 0 (bernoulli B) :=
      Or.inr (zero_le_padicValRat_bernoulli_of_not_dvd hp hB_even hndvdB)
    have hMul := hDiv.mul_left_of_nonneg hp hBB
    have hEq : bernoulli B * (((1 : ℤ) : ℚ) / (B : ℚ) - ((1 : ℤ) : ℚ) / ((-3 : ℤ) : ℚ)) =
        bernoulli B / (B : ℚ) - (-(bernoulli B / 3)) := by
      push_cast
      ring
    rwa [hEq] at hMul
  exact (hStepA.trans_sub hp hKum).trans_sub hp hStepB

end Papers.arxiv_2303_15010
