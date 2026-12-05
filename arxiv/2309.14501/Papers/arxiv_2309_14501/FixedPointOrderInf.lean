module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly FitzGibbons, Steven J. Miller, Amanda
   Verga, "Dynamics of the Fibonacci Order of Appearance Map", arXiv:2309.14501,
   https://arxiv.org/abs/2309.14501. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14501.Auxiliary
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Set.Finite.Basic

/-!
# Infinite Families with Prescribed Fixed Point Order

This module formalizes Section 3 and Theorem 1.3 of `arXiv:2309.14501` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): invariance of the $5$-free part under iterating the
Fibonacci order of appearance `fibOrder` ($z$) on $5^a n$, the explicit iteration formula for
$z^k(10^m)$, and the existence of infinitely many positive integers with any prescribed fixed point
order $k \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2309_14501.fiveFreePart_lcm_five_pow`: invariance of `fiveFreePart` under
  taking the least common multiple with $5^t$.
* `Papers.arxiv_2309_14501.fiveFreePart_fibOrder_iterate_five_pow_mul`: invariance of
  `fiveFreePart (z^[i] (5 ^ a * n))` across all $a \in \mathbb{N}$.
* `Papers.arxiv_2309_14501.fibOrder_iterate_five_pow_mul_decomp`,
  `Papers.arxiv_2309_14501.fibOrder_iterate_five_pow_mul_pos_exp`: $5$-free decomposition
  of $z^i(5^a n)$ with $a$-independent coprime factor $c$, uniqueness of the $5$-free factor, and
  positivity of the exponent $a_i$ when $a \ge 1$.
* `Papers.arxiv_2309_14501.fibOrder_iterate_ten_pow`: explicit evaluation
  $z^k(10^m) = 3 \cdot 5^m \cdot 2^{m - 2k}$ for $k \ge 1$, $m \ge 4$, and $2k + 2 \le m$.
* `Papers.arxiv_2309_14501.fixedPointOrder_ten_pow`: exact fixed point order $k$ for
  $10^{2k+2}$ ($k \ge 1$).
* `Papers.arxiv_2309_14501.fixedPointOrder_five_pow_mul_eq`: preservation of fixed point order
  when multiplying $n \ge 1$ by $5^r$.
* `Papers.arxiv_2309_14501.infinite_fixedPointOrder_eq`: infinitude of
  `{n : ℕ | 1 ≤ n ∧ HasFiniteFixedPointOrder n ∧ fixedPointOrder n = k}` for every
  $k \in \mathbb{N}$.

## Source correspondence

* `main.tex` (`arXiv:2309.14501`):
  * Lemma 3.1: `fiveFreePart_fibOrder_iterate_five_pow_mul`,
    `fibOrder_iterate_five_pow_mul_decomp`, `fibOrder_iterate_five_pow_mul_pos_exp`.
  * Lemma 3.2: `fibOrder_iterate_ten_pow`.
  * Theorem 1.3: `fixedPointOrder_ten_pow`,
    `fixedPointOrder_five_pow_mul_eq`, `infinite_fixedPointOrder_eq`.

## Formalization Notes

* **Lemma 3.1**: The source statement declares $a_i \in \mathbb{Z}^+$ and
  $n \in \mathbb{Z}_{\ge 0}$, whereas at $a = 0$ (when $5 \nmid z^i(n)$) one obtains $a_i = 0$
  (for example, $n = 2$, $i = 1$, $a = 0$ gives $z^1(5^0 \cdot 2) = 3 = 3 \cdot 5^0$; the source
  proof itself writes $a_i \in \mathbb{Z}_{\ge 0}$ internally, and $n = 0$ lies outside the
  positive-integer domain). Here `fibOrder_iterate_five_pow_mul_decomp` quantifies over
  `1 ≤ n` and `a_i : ℕ`, while `fibOrder_iterate_five_pow_mul_pos_exp` shows `1 ≤ a_i` holds
  whenever `1 ≤ a` (`fibOrder_iterate_one_five_pow_zero_mul_two` records the $a = 0$ boundary).
* **Lemma 3.2**: The source statement allows $k \ge 0$, which fails at
  $k = 0$: for $m \ge 4$ we have $z^0(10^m) = 10^m \ne 3 \cdot 5^m \cdot 2^m = 3 \cdot 10^m$
  (witnessed at $k = 0$, $m = 4$ by `fibOrder_iterate_ten_pow_zero_ne`). Here
  `fibOrder_iterate_ten_pow` repairs the hypothesis to `1 ≤ k`, matching the source proof's base
  case $k = 1$.
* **Theorem 1.3**: The source proof applies Lemma 3.2 to evaluate
  $z^{k-1}(10^{2k+2}) = 12 \cdot 5^{2k+2} \cdot 2^2$, which is invalid when $k = 1$ since
  $z^0(10^4) = 10^4 = 10000 \ne 30000 = 12 \cdot 5^4 \cdot 2^2$. The claim itself remains valid
  at $k = 1$ because $10^4$ is not a fixed point ($z(10^4) = 7500 \ne 10000$), so
  `fixedPointOrder_ten_pow` splits $k = 1$ (direct evaluation of $z^0(10^4) = 10^4$) from
  $2 \le k$ (Lemma 3.2 applied at both $k$ and $k - 1$). Note also that the introduction states
  Theorem 1.3 for positive integers $k$ while Section 3 restates it for $k \in \mathbb{Z}_{\ge 0}$;
  `infinite_fixedPointOrder_eq` proves all $k \in \mathbb{N}$ (handling $k = 0$ via $5^r$).
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Invariance of the 5-free part under iterations on $5^a n$ -/

/-- Taking the least common multiple of a positive integer $m$ with $5^t$ preserves its
$5$-free part. -/
theorem fiveFreePart_lcm_five_pow {m t : ℕ} (hm : 1 ≤ m) :
    fiveFreePart (Nat.lcm m (5 ^ t)) = fiveFreePart m := by
  set L := Nat.lcm m (5 ^ t)
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by positivity))
  have hm_eq := fiveFreePart_mul_five_pow_eq hm
  have hcop : Nat.Coprime (fiveFreePart m) (5 ^ max (padicValNat 5 m) t) :=
    (coprime_fiveFreePart_five hm).pow_right _
  have h_c_dvd : fiveFreePart m ∣ L :=
    dvd_trans ⟨5 ^ padicValNat 5 m, hm_eq.symm⟩ (Nat.dvd_lcm_left _ _)
  have h_5_dvd : 5 ^ padicValNat 5 m ∣ L :=
    dvd_trans ⟨fiveFreePart m, by rw [mul_comm, hm_eq]⟩ (Nat.dvd_lcm_left _ _)
  have hL_eq : L = fiveFreePart m * 5 ^ max (padicValNat 5 m) t := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.lcm_dvd ?_ (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 (le_max_right _ _)) _)
      conv_lhs => rw [← hm_eq]
      exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 5 (le_max_left _ _))
    · refine hcop.mul_dvd_of_dvd_of_dvd h_c_dvd ?_
      rcases le_total (padicValNat 5 m) t with h | h
      · rw [max_eq_right h]
        exact Nat.dvd_lcm_right _ _
      · rw [max_eq_left h]
        exact h_5_dvd
  exact (eq_of_coprime_five_mul_five_pow_eq (coprime_fiveFreePart_five hL)
    (coprime_fiveFreePart_five hm) ((fiveFreePart_mul_five_pow_eq hL).trans hL_eq)).1

/-- The $5$-free part of $z(m)$ depends only on the $5$-free part of $m$ for $m \ge 1$. -/
theorem fiveFreePart_fibOrder {m : ℕ} (hm : 1 ≤ m) :
    fiveFreePart (fibOrder m) = fiveFreePart (fibOrder (fiveFreePart m)) := by
  have hc_pos : 1 ≤ fiveFreePart m := fiveFreePart_pos hm
  have h5_pos : 1 ≤ 5 ^ padicValNat 5 m := Nat.one_le_pow _ _ (by decide)
  have hcop : Nat.Coprime (fiveFreePart m) (5 ^ padicValNat 5 m) :=
    (coprime_fiveFreePart_five hm).pow_right _
  have hz_eq : fibOrder m = Nat.lcm (fibOrder (fiveFreePart m)) (5 ^ padicValNat 5 m) := by
    conv_lhs => rw [← fiveFreePart_mul_five_pow_eq hm]
    rw [fibOrder_mul_of_coprime hc_pos h5_pos hcop, fibOrder_five_pow]
  rw [hz_eq]
  exact fiveFreePart_lcm_five_pow (fibOrder_pos hc_pos)

/-- For every $n \ge 1$ and $i, a \in \mathbb{N}$, the $5$-free part of $z^i(5^a n)$ equals that
of $z^i(n)$. -/
theorem fiveFreePart_fibOrder_iterate_five_pow_mul {n : ℕ} (hn : 1 ≤ n) (i a : ℕ) :
    fiveFreePart (fibOrder^[i] (5 ^ a * n)) = fiveFreePart (fibOrder^[i] n) := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact fiveFreePart_five_pow_mul hn a
  | succ i ih =>
    have h5an : 1 ≤ 5 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    have hx : 1 ≤ fibOrder^[i] (5 ^ a * n) := one_le_fibOrder_iterate h5an i
    have hy : 1 ≤ fibOrder^[i] n := one_le_fibOrder_iterate hn i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      fiveFreePart_fibOrder hx, ih, ← fiveFreePart_fibOrder hy]

/-- For fixed $n \ge 1$ and $i \ge 0$, every $z^i(5^a n)$ factors as $c \cdot 5^{a_i}$ with a
positive coprime-to-$5$ constant $c$ independent of $a$, and any coprime-to-$5$ decompositions
agree on their $5$-free constants. -/
theorem fibOrder_iterate_five_pow_mul_decomp {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ Nat.Coprime c 5 ∧
      (∀ a : ℕ, ∃ a_i : ℕ, fibOrder^[i] (5 ^ a * n) = c * 5 ^ a_i) ∧
      (∀ a₁ a₂ c₁ c₂ k₁ k₂ : ℕ, Nat.Coprime c₁ 5 → Nat.Coprime c₂ 5 →
        fibOrder^[i] (5 ^ a₁ * n) = c₁ * 5 ^ k₁ →
        fibOrder^[i] (5 ^ a₂ * n) = c₂ * 5 ^ k₂ → c₁ = c₂) := by
  have hy : 1 ≤ fibOrder^[i] n := one_le_fibOrder_iterate hn i
  refine ⟨fiveFreePart (fibOrder^[i] n), fiveFreePart_pos hy, coprime_fiveFreePart_five hy,
    ?_, ?_⟩
  · intro a
    have h5an : 1 ≤ 5 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    have hx : 1 ≤ fibOrder^[i] (5 ^ a * n) := one_le_fibOrder_iterate h5an i
    refine ⟨padicValNat 5 (fibOrder^[i] (5 ^ a * n)), ?_⟩
    rw [← fiveFreePart_fibOrder_iterate_five_pow_mul hn i a]
    exact (fiveFreePart_mul_five_pow_eq hx).symm
  · intro a₁ a₂ c₁ c₂ k₁ k₂ hc₁ hc₂ h1 h2
    have h1' : fibOrder^[i] (5 ^ a₁ * n) =
        fiveFreePart (fibOrder^[i] n) * 5 ^ padicValNat 5 (fibOrder^[i] (5 ^ a₁ * n)) := by
      have hx : 1 ≤ fibOrder^[i] (5 ^ a₁ * n) :=
        one_le_fibOrder_iterate (Nat.mul_pos (Nat.pow_pos (by decide)) hn) i
      rw [← fiveFreePart_fibOrder_iterate_five_pow_mul hn i a₁]
      exact (fiveFreePart_mul_five_pow_eq hx).symm
    have h2' : fibOrder^[i] (5 ^ a₂ * n) =
        fiveFreePart (fibOrder^[i] n) * 5 ^ padicValNat 5 (fibOrder^[i] (5 ^ a₂ * n)) := by
      have hx : 1 ≤ fibOrder^[i] (5 ^ a₂ * n) :=
        one_le_fibOrder_iterate (Nat.mul_pos (Nat.pow_pos (by decide)) hn) i
      rw [← fiveFreePart_fibOrder_iterate_five_pow_mul hn i a₂]
      exact (fiveFreePart_mul_five_pow_eq hx).symm
    have heq₁ := (eq_of_coprime_five_mul_five_pow_eq hc₁ (coprime_fiveFreePart_five hy)
      (h1.symm.trans h1')).1
    have heq₂ := (eq_of_coprime_five_mul_five_pow_eq hc₂ (coprime_fiveFreePart_five hy)
      (h2.symm.trans h2')).1
    exact heq₁.trans heq₂.symm

/-- For every $n \ge 1$ and $i, a \in \mathbb{N}$, $5^a$ divides $z^i(5^a n)$. -/
theorem five_pow_dvd_fibOrder_iterate_five_pow_mul {n : ℕ} (hn : 1 ≤ n) (i a : ℕ) :
    5 ^ a ∣ fibOrder^[i] (5 ^ a * n) := by
  induction i with
  | zero => exact dvd_mul_right (5 ^ a) n
  | succ i ih =>
    have h5an : 1 ≤ 5 ^ a * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
    have hm : 1 ≤ fibOrder^[i] (5 ^ a * n) := one_le_fibOrder_iterate h5an i
    have hdvd_fib : 5 ^ a ∣ Nat.fib (fibOrder (fibOrder^[i] (5 ^ a * n))) :=
      dvd_trans ih (dvd_fib_fibOrder hm)
    have h5a_pos : 1 ≤ 5 ^ a := Nat.one_le_pow a 5 (by decide)
    have hord := fibOrder_dvd_of_dvd_fib h5a_pos hdvd_fib
    rw [fibOrder_five_pow] at hord
    rwa [Function.iterate_succ_apply']

/-- Whenever $a \ge 1$ and $z^i(5^a n) = c \cdot 5^{a_i}$ with $\gcd(c, 5) = 1$, the exponent
$a_i$ is positive ($1 \le a_i$). -/
theorem fibOrder_iterate_five_pow_mul_pos_exp {n i a c a_i : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a)
    (hc : Nat.Coprime c 5) (h : fibOrder^[i] (5 ^ a * n) = c * 5 ^ a_i) : 1 ≤ a_i := by
  have hdvd : 5 ^ a ∣ c * 5 ^ a_i := h ▸ five_pow_dvd_fibOrder_iterate_five_pow_mul hn i a
  have h5_dvd : 5 ∣ c * 5 ^ a_i := dvd_trans (dvd_pow_self 5 (by omega)) hdvd
  rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_dvd with h5c | h5pow
  · exfalso
    exact (by decide : Nat.Prime 5).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h5c dvd_rfl)
  · by_contra! ha0
    have h0 : a_i = 0 := by omega
    subst h0
    rw [pow_zero] at h5pow
    omega

/-- Concrete $a = 0$ boundary instance: $z^1(5^0 \cdot 2) = 3 \cdot 5^0$, with exponent $0$. -/
theorem fibOrder_iterate_one_five_pow_zero_mul_two :
    fibOrder^[1] (5 ^ 0 * 2) = 3 * 5 ^ 0 := by
  simp [fibOrder_two]

/-! ### Iterations on powers of $10$ -/

/-- Counterexample at $k = 0$: $z^0(10^4) = 10^4 \ne 3 \cdot 5^4 \cdot 2^4$. -/
theorem fibOrder_iterate_ten_pow_zero_ne :
    fibOrder^[0] (10 ^ 4) ≠ 3 * 5 ^ 4 * 2 ^ (4 - 2 * 0) := by
  decide

/-- Explicit formula for iterated orders of appearance on powers of $10$: for $k \ge 1$, $m \ge 4$,
and $2k + 2 \le m$, $z^k(10^m) = 3 \cdot 5^m \cdot 2^{m - 2k}$. -/
theorem fibOrder_iterate_ten_pow {k m : ℕ} (hk : 1 ≤ k) (hm : 4 ≤ m) (hkm : 2 * k + 2 ≤ m) :
    fibOrder^[k] (10 ^ m) = 3 * 5 ^ m * 2 ^ (m - 2 * k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_one, show (10 : ℕ) = 2 * 5 by decide, mul_pow]
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h5m_pos : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
    have hcop25 : Nat.Coprime (2 ^ m) (5 ^ m) := (by decide : Nat.Coprime 2 5).pow m m
    rw [fibOrder_mul_of_coprime h2m_pos h5m_pos hcop25, fibOrder_two_pow (by omega),
      fibOrder_five_pow]
    have hcop_left : Nat.Coprime (2 ^ (m - 2) * 3) (5 ^ m) :=
      (((by decide : Nat.Coprime 2 5).pow_left (m - 2)).mul_left (by decide)).pow_right m
    rw [hcop_left.lcm_eq_mul, show m - 2 * 1 = m - 2 by omega]
    ring
  | succ k hk ih =>
    have ihk : fibOrder^[k] (10 ^ m) = 3 * 5 ^ m * 2 ^ (m - 2 * k) := ih (by omega)
    rw [Function.iterate_succ_apply', ihk,
      show 3 * 5 ^ m * 2 ^ (m - 2 * k) = (3 * 2 ^ (m - 2 * k)) * 5 ^ m by ring]
    have h3_pos : 1 ≤ 3 := by decide
    have h2_pos : 1 ≤ 2 ^ (m - 2 * k) := Nat.one_le_pow _ 2 (by decide)
    have h5m_pos : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by decide)
    have h32_pos : 1 ≤ 3 * 2 ^ (m - 2 * k) := Nat.mul_pos h3_pos h2_pos
    have hcop32 : Nat.Coprime 3 (2 ^ (m - 2 * k)) := (by decide : Nat.Coprime 3 2).pow_right _
    have hcop32_5 : Nat.Coprime (3 * 2 ^ (m - 2 * k)) (5 ^ m) :=
      ((by decide : Nat.Coprime 3 5).mul_left
        ((by decide : Nat.Coprime 2 5).pow_left _)).pow_right m
    rw [fibOrder_mul_of_coprime h32_pos h5m_pos hcop32_5,
      fibOrder_mul_of_coprime h3_pos h2_pos hcop32, fibOrder_three, fibOrder_five_pow,
      fibOrder_two_pow (by omega)]
    have h4_dvd : 4 ∣ 2 ^ (m - 2 * k - 2) * 3 := by
      have h2le : 2 ≤ m - 2 * k - 2 := by omega
      exact dvd_mul_of_dvd_left (show (2 : ℕ) ^ 2 ∣ 2 ^ (m - 2 * k - 2) from
        Nat.pow_dvd_pow 2 h2le) 3
    rw [Nat.lcm_eq_right h4_dvd]
    have hcop_res : Nat.Coprime (2 ^ (m - 2 * k - 2) * 3) (5 ^ m) :=
      (((by decide : Nat.Coprime 2 5).pow_left _).mul_left (by decide)).pow_right m
    rw [hcop_res.lcm_eq_mul, show m - 2 * (k + 1) = m - 2 * k - 2 by omega]
    ring

/-! ### Fixed point order of $10^{2k+2}$ and infinite families -/

/-- For every $k \ge 1$, $10^{2k+2}$ has finite fixed point order equal to $k$. -/
theorem fixedPointOrder_ten_pow {k : ℕ} (hk : 1 ≤ k) :
    HasFiniteFixedPointOrder (10 ^ (2 * k + 2)) ∧ fixedPointOrder (10 ^ (2 * k + 2)) = k := by
  have hn : 1 ≤ 10 ^ (2 * k + 2) := Nat.one_le_pow _ _ (by decide)
  have hzk : fibOrder^[k] (10 ^ (2 * k + 2)) = 12 * 5 ^ (2 * k + 2) := by
    rw [fibOrder_iterate_ten_pow hk (by omega) le_rfl, show 2 * k + 2 - 2 * k = 2 by omega]
    ring
  have hfp : IsFibFixedPoint (fibOrder^[k] (10 ^ (2 * k + 2))) := by
    rw [hzk]
    exact isFibFixedPoint_twelve_mul_five_pow (2 * k + 2)
  refine ⟨hasFiniteFixedPointOrder_iff.mpr ⟨hn, k, hfp⟩, ?_⟩
  refine fixedPointOrder_eq_of_pos hn hk hfp ?_
  by_cases hk1 : k = 1
  · subst hk1
    intro h0
    have hfz : fibOrder (fibOrder^[0] (10 ^ (2 * 1 + 2))) = fibOrder^[0] (10 ^ (2 * 1 + 2)) :=
      (isFibFixedPoint_iff.mp h0).2
    rw [Function.iterate_zero_apply, ← Function.iterate_one fibOrder, hzk] at hfz
    revert hfz
    decide
  · have hk2 : 2 ≤ k := by omega
    have hzm1 : fibOrder^[k - 1] (10 ^ (2 * k + 2)) = 48 * 5 ^ (2 * k + 2) := by
      rw [fibOrder_iterate_ten_pow (by omega) (by omega) (by omega),
        show 2 * k + 2 - 2 * (k - 1) = 4 by omega]
      ring
    intro hm1
    have hfz : fibOrder (fibOrder^[k - 1] (10 ^ (2 * k + 2))) =
        fibOrder^[k - 1] (10 ^ (2 * k + 2)) := (isFibFixedPoint_iff.mp hm1).2
    have hsucc : fibOrder (fibOrder^[k - 1] (10 ^ (2 * k + 2))) =
        fibOrder^[k] (10 ^ (2 * k + 2)) := by
      rw [← Function.iterate_succ_apply' fibOrder (k - 1), show (k - 1).succ = k by omega]
    rw [hsucc, hzk, hzm1] at hfz
    have h5pos : 0 < 5 ^ (2 * k + 2) := Nat.pow_pos (by decide)
    nlinarith

/-- Multiplying a positive integer $n$ of finite fixed point order $k$ by $5^r$ preserves finite
fixed point order and leaves the fixed point order equal to $k$. -/
theorem fixedPointOrder_five_pow_mul_eq {n k : ℕ} (hn : 1 ≤ n) (hfin : HasFiniteFixedPointOrder n)
    (hk : fixedPointOrder n = k) (r : ℕ) :
    HasFiniteFixedPointOrder (5 ^ r * n) ∧ fixedPointOrder (5 ^ r * n) = k := by
  have h5rn : 1 ≤ 5 ^ r * n := Nat.mul_pos (Nat.pow_pos (by decide)) hn
  have hfp_iff (i : ℕ) :
      IsFibFixedPoint (fibOrder^[i] (5 ^ r * n)) ↔ IsFibFixedPoint (fibOrder^[i] n) := by
    rw [isFibFixedPoint_iff_fiveFreePart (one_le_fibOrder_iterate h5rn i),
      isFibFixedPoint_iff_fiveFreePart (one_le_fibOrder_iterate hn i),
      fiveFreePart_fibOrder_iterate_five_pow_mul hn i r]
  obtain ⟨j, hj⟩ := (hasFiniteFixedPointOrder_iff.mp hfin).2
  have hfin_r : HasFiniteFixedPointOrder (5 ^ r * n) :=
    hasFiniteFixedPointOrder_iff.mpr ⟨h5rn, j, (hfp_iff j).mpr hj⟩
  refine ⟨hfin_r, ?_⟩
  obtain ⟨hfk, hmin⟩ := (fixedPointOrder_eq_iff hfin).mp hk
  refine (fixedPointOrder_eq_iff hfin_r).mpr ⟨(hfp_iff k).mpr hfk, fun t ht hft ↦ ?_⟩
  exact hmin t ht ((hfp_iff t).mp hft)

/-- For every $k \in \mathbb{N}$, there exist infinitely many positive integers with fixed point
order equal to $k$. -/
theorem infinite_fixedPointOrder_eq (k : ℕ) :
    {n : ℕ | 1 ≤ n ∧ HasFiniteFixedPointOrder n ∧ fixedPointOrder n = k}.Infinite := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ ↦ 5 ^ r) ?_ fun r ↦ ?_
    · intro r₁ r₂ heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact absurd heq (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt))
      · rfl
      · exact absurd heq.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hgt))
    · have h1 : 1 ≤ 5 ^ r := Nat.one_le_pow r 5 (by decide)
      have hfp : IsFibFixedPoint (5 ^ r) := isFibFixedPoint_five_pow r
      exact ⟨h1, hasFiniteFixedPointOrder_iff.mpr ⟨h1, 0, hfp⟩,
        fixedPointOrder_eq_zero_of_isFibFixedPoint hfp⟩
  · set m := 10 ^ (2 * k + 2)
    have hm : 1 ≤ m := Nat.one_le_pow _ _ (by decide)
    obtain ⟨hfin_m, hk_m⟩ := fixedPointOrder_ten_pow hk
    refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ ↦ 5 ^ r * m) ?_ fun r ↦ ?_
    · intro r₁ r₂ heq
      have hpow : 5 ^ r₁ = 5 ^ r₂ := Nat.eq_of_mul_eq_mul_right (by omega) heq
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
      · exact absurd hpow (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hlt))
      · rfl
      · exact absurd hpow.symm (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) hgt))
    · obtain ⟨hfin_r, hk_r⟩ := fixedPointOrder_five_pow_mul_eq hm hfin_m hk_m r
      exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) hm, hfin_r, hk_r⟩

end Papers.arxiv_2309_14501
