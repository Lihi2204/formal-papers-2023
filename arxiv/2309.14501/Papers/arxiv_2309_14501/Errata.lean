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

public import Papers.arxiv_2309_14501.FixedPointOrderInf
public import Papers.arxiv_2309_14501.FixedPointFibers

/-!
# Source Discrepancies: Counterexamples and Repaired Statements

This module records compiling Lean 4 counterexamples (on the canonical integer Fibonacci order of
appearance `fibOrder`, satisfying every standing and local assumption of `arXiv:2309.14501`) and
corresponding repaired statements for the four verified discrepancies in
`main.tex` (`arXiv:2309.14501`):

1. **Lemma 3.1 (`\label{coefconst}`, lines 291–295)**: requires $a_i \in \mathbb{Z}^+$, which fails
   at $a = 0$ when $5 \nmid z^i(n)$ (e.g., $n = 2, i = 1, a = 0$ gives $z^1(2) = 3$). Allowing
   $a_i \in \mathbb{N}$ (as used in lines 320 and 336 of the paper's proof) restores validity; when
   $a \ge 1$, $a_i \ge 1$ holds.
2. **Lemma 3.2 (`\label{10mgoestoink}`, line 349) and Theorem 1.3 proof (line 390)**: allows
   $k \ge 0$, which fails at $k = 0$ (e.g., $m = 4$: $z^0(10^4) = 10000 \ne 30000$), and the proof
   of Theorem 1.3 applies this formula at $k - 1 = 0$ when $k = 1$. Restricting Lemma 3.2 to
   $k \ge 1$ and handling $k = 1$ separately preserves Theorem 1.3.
3. **Lemma 4.1 (`\label{z^i(2^a)equals}`, lines 416 and 447)**: asserts
   $z^k(2^a) = \mathrm{lcm}(2^{a - 2k} \cdot 3, 4)$ for all $k \ge 2$ and $a \ge 4$ without
   requiring $2k \le a$ (and line 447 invokes this expression when $a \le 2k + 2$). For $a = 4$ and
   $k = 3$ (or $k = 2$ in line 447), $2^{a - 2k} \cdot 3 = 3/4 \notin \mathbb{Z}$. Adding the guard
   $2k \le a$ alongside the saturation identity $z^k(2^a) = 12$ for $a < 2k$ repairs the statement.
4. **Appendix, item 2 (line 718)**: writes $z^4(2 \cdot 5^b) = z^2(4 \cdot 5^b) = 12$, omitting
   the factor $5^b$ (which fails for every $b \ge 1$, e.g., $z^4(10) = 60 \ne 12$). The repaired
   value is $12 \cdot 5^b$.

## Main declarations

* `Papers.arxiv_2309_14501.erratum_lemma3_1_counterexample`,
  `Papers.arxiv_2309_14501.erratum_lemma3_1_repaired`
* `Papers.arxiv_2309_14501.erratum_lemma3_2_counterexample`,
  `Papers.arxiv_2309_14501.erratum_thm1_3_proof_k_one_counterexample`,
  `Papers.arxiv_2309_14501.erratum_lemma3_2_repaired`
* `Papers.arxiv_2309_14501.erratum_lemma4_1_counterexample`,
  `Papers.arxiv_2309_14501.erratum_lemma4_1_proof_branch_counterexample`,
  `Papers.arxiv_2309_14501.erratum_lemma4_1_repaired`
* `Papers.arxiv_2309_14501.erratum_appendix_item2_counterexample`,
  `Papers.arxiv_2309_14501.erratum_appendix_item2_repaired`

## Source correspondence

* `main.tex` (`arXiv:2309.14501`): lines 291–295, 348–350, 390,
  415–417, 447, and 718.

## Formalization Notes

All four items documented above are compiled-source statement/proof discrepancies with compiling
counterexamples and repaired theorems proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Non-positive exponent at $a = 0$ in the $5$-free decomposition -/

/-- Counterexample for $a = 0$ with $n = 2 \ge 1$: at $i = 1$ we have $z^1(5^0 \cdot 2) = 3$, and
at $i = 0$ we have $z^0(5^0 \cdot 2) = 2$, so no factorization $c \cdot 5^{a_i}$ with $a_i \ge 1$
exists in either case. -/
theorem erratum_lemma3_1_counterexample :
    1 ≤ (2 : ℕ) ∧
      (¬ ∃ c a_1 : ℕ, 1 ≤ a_1 ∧ fibOrder^[1] (5 ^ 0 * 2) = c * 5 ^ a_1) ∧
      (¬ ∃ c a_0 : ℕ, 1 ≤ a_0 ∧ fibOrder^[0] (5 ^ 0 * 2) = c * 5 ^ a_0) := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨c, a_1, ha1, heq⟩
    simp only [Function.iterate_one, pow_zero, one_mul, fibOrder_two] at heq
    have hdvd5 : 5 ∣ 3 := by
      have hpow : 5 ∣ 5 ^ a_1 := dvd_pow_self 5 (by omega)
      exact heq ▸ dvd_mul_of_dvd_right hpow c
    omega
  · rintro ⟨c, a_0, ha0, heq⟩
    simp only [Function.iterate_zero_apply, pow_zero, one_mul] at heq
    have hdvd5 : 5 ∣ 2 := by
      have hpow : 5 ∣ 5 ^ a_0 := dvd_pow_self 5 (by omega)
      exact heq ▸ dvd_mul_of_dvd_right hpow c
    omega

/-- Repaired statement: allowing $a_i \in \mathbb{N}$ ($a_i \ge 0$) makes the $a$-independent
coprime-to-$5$ factorization hold for all $n \ge 1$ and $i, a \in \mathbb{N}$, while $1 \le a_i$
holds whenever $1 \le a$. -/
theorem erratum_lemma3_1_repaired {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ Nat.Coprime c 5 ∧
      (∀ a : ℕ, ∃ a_i : ℕ, fibOrder^[i] (5 ^ a * n) = c * 5 ^ a_i) ∧
      (∀ a : ℕ, 1 ≤ a → ∃ a_i : ℕ, 1 ≤ a_i ∧ fibOrder^[i] (5 ^ a * n) = c * 5 ^ a_i) := by
  obtain ⟨c, hc_pos, hc_cop, hex, -⟩ := fibOrder_iterate_five_pow_mul_decomp hn i
  refine ⟨c, hc_pos, hc_cop, hex, fun a ha ↦ ?_⟩
  obtain ⟨a_i, ha_eq⟩ := hex a
  exact ⟨a_i, fibOrder_iterate_five_pow_mul_pos_exp hn ha hc_cop ha_eq, ha_eq⟩

/-! ### Failure at $k = 0$ for the power-of-$10$ iteration formula -/

/-- Counterexample at $k = 0$, $m = 4$: the bounds $k \ge 0$, $m \ge 4$, and $2k + 2 \le m$ hold,
yet $z^0(10^4) = 10000 \ne 30000 = 3 \cdot 5^4 \cdot 2^{4 - 2 \cdot 0}$. -/
theorem erratum_lemma3_2_counterexample :
    (0 ≤ (0 : ℕ) ∧ 4 ≤ 4 ∧ 2 * 0 + 2 ≤ 4) ∧
      fibOrder^[0] (10 ^ 4) ≠ 3 * 5 ^ 4 * 2 ^ (4 - 2 * 0) :=
  ⟨by decide, fibOrder_iterate_ten_pow_zero_ne⟩

/-- Counterexample in the $k = 1$ step of the proof for fixed point order $k$: the intermediate
equality $z^{k-1}(10^{2k+2}) = 12 \cdot 5^{2k+2} \cdot 2^2$ fails at $k = 1$, where
$z^0(10^4) = 10000 \ne 30000$. -/
theorem erratum_thm1_3_proof_k_one_counterexample :
    1 ≤ (1 : ℕ) ∧ fibOrder^[1 - 1] (10 ^ (2 * 1 + 2)) ≠ 12 * 5 ^ (2 * 1 + 2) * 2 ^ 2 := by
  decide

/-- Repaired power-of-$10$ formula requiring $k \ge 1$, together with the repaired fixed-point-order
evaluation of $10^{2k+2}$ for all $k \ge 1$. -/
theorem erratum_lemma3_2_repaired {k m : ℕ} (hk : 1 ≤ k) (hm : 4 ≤ m) (hkm : 2 * k + 2 ≤ m) :
    fibOrder^[k] (10 ^ m) = 3 * 5 ^ m * 2 ^ (m - 2 * k) ∧
      HasFiniteFixedPointOrder (10 ^ (2 * k + 2)) ∧
      fixedPointOrder (10 ^ (2 * k + 2)) = k :=
  ⟨fibOrder_iterate_ten_pow hk hm hkm, fixedPointOrder_ten_pow hk⟩

/-! ### Negative exponents in the $2^a$ iteration formula -/

/-- Counterexample at $k = 3$, $a = 4$: the conditions $k \ge 2$ and $a \ge 4$ hold, yet
$2^{4 - 2 \cdot 3} \cdot 3 = 3/4 \notin \mathbb{Z}$, while $z^3(2^4) = 12$. -/
theorem erratum_lemma4_1_counterexample :
    ((2 : ℤ) ≤ 3 ∧ (4 : ℤ) ≤ 4) ∧
      (2 : ℚ) ^ ((4 : ℤ) - 2 * (3 : ℤ)) * 3 = 3 / 4 ∧
      (¬ ∃ m : ℤ, (m : ℚ) = (2 : ℚ) ^ ((4 : ℤ) - 2 * (3 : ℤ)) * 3) ∧
      fibOrder^[3] (2 ^ 4) = 12 := by
  refine ⟨by decide, by norm_num, ?_, ?_⟩
  · rintro ⟨m, hm⟩
    have hm4 : (m : ℚ) * 4 = 3 := by
      have hval : (2 : ℚ) ^ ((4 : ℤ) - 2 * (3 : ℤ)) * 3 = 3 / 4 := by norm_num
      rw [hm, hval]
      norm_num
    have hint : m * 4 = 3 := by exact_mod_cast hm4
    omega
  · exact fibOrder_iterate_two_pow_eq_twelve (by decide) (by decide) (by decide)

/-- Counterexample in the $a \le 2k + 2$ inductive branch at $k = 2$, $a = 4$: the expression
$2^{a - 2(k + 1)} \cdot 3$ evaluates to $3/4 \notin \mathbb{Z}$. -/
theorem erratum_lemma4_1_proof_branch_counterexample :
    ((2 : ℤ) ≤ 2 ∧ (4 : ℤ) ≤ 4 ∧ (4 : ℤ) ≤ 2 * 2 + 2) ∧
      (2 : ℚ) ^ ((4 : ℤ) - 2 * ((2 : ℤ) + 1)) * 3 = 3 / 4 ∧
      ¬ ∃ m : ℤ, (m : ℚ) = (2 : ℚ) ^ ((4 : ℤ) - 2 * ((2 : ℤ) + 1)) * 3 := by
  refine ⟨by decide, by norm_num, ?_⟩
  rintro ⟨m, hm⟩
  have hm4 : (m : ℚ) * 4 = 3 := by
    have hval : (2 : ℚ) ^ ((4 : ℤ) - 2 * ((2 : ℤ) + 1)) * 3 = 3 / 4 := by norm_num
    rw [hm, hval]
    norm_num
  have hint : m * 4 = 3 := by exact_mod_cast hm4
  omega

/-- Repaired dyadic iteration law: for $k \ge 2$ and $2k \le a$,
$z^k(2^a) = \mathrm{lcm}(2^{a - 2k} \cdot 3, 4)$, while for $4 \le a < 2k$, $z^k(2^a) = 12$. -/
theorem erratum_lemma4_1_repaired {k a : ℕ} (hk : 2 ≤ k) (ha : 4 ≤ a) :
    (2 * k ≤ a → fibOrder^[k] (2 ^ a) = Nat.lcm (2 ^ (a - 2 * k) * 3) 4) ∧
      (a < 2 * k → fibOrder^[k] (2 ^ a) = 12) :=
  ⟨fun hka ↦ fibOrder_iterate_two_pow hk hka,
    fun hlt ↦ fibOrder_iterate_two_pow_eq_twelve hk ha hlt⟩

/-! ### Omitted factor $5^b$ in the $z^4(2 \cdot 5^b)$ trajectory -/

/-- Counterexample at $b = 1$: $z^4(2 \cdot 5^1) = 60 \ne 12$. -/
theorem erratum_appendix_item2_counterexample :
    fibOrder^[4] (2 * 5 ^ 1) ≠ 12 ∧ fibOrder^[4] (2 * 5 ^ 1) = 60 := by
  have h := fibOrder_iterate_two_mul_five_pow 1
  rw [h]
  decide

/-- Repaired four-step trajectory: $z^4(2 \cdot 5^b) = 12 \cdot 5^b$ for every $b \ge 0$. -/
theorem erratum_appendix_item2_repaired (b : ℕ) :
    fibOrder^[4] (2 * 5 ^ b) = 12 * 5 ^ b :=
  fibOrder_iterate_two_mul_five_pow b

end Papers.arxiv_2309_14501
