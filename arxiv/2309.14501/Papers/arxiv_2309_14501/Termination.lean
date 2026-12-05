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

/-!
# Finite Fixed Point Order for All Positive Integers

This module proves that every positive integer iterates under the Fibonacci order of appearance
map `fibOrder` ($z$) to a Fibonacci fixed point (`5^r` or `12 * 5^r`) in finitely many steps,
under standard Lean axioms.

It first establishes the iterated coprime LCM homomorphism
$z^k(a b) = \mathrm{lcm}(z^k(a), z^k(b))$ and closure of `HasFiniteFixedPointOrder` under coprime
multiplication, and then proves universal termination by strong induction on $n \ge 1$ across
coprime-factor, prime, and prime-power cases.

## Main declarations

* `Papers.arxiv_2309_14501.fibOrder_iterate_mul_of_coprime`: iterated coprime product law
  $z^k(a b) = \mathrm{lcm}(z^k(a), z^k(b))$.
* `Papers.arxiv_2309_14501.hasFiniteFixedPointOrder_mul_of_coprime`: closure of finite fixed
  point order under coprime multiplication.
* `Papers.arxiv_2309_14501.hasFiniteFixedPointOrder_of_pos`: every integer $n \ge 1$ has finite
  fixed point order.
* `Papers.arxiv_2309_14501.exists_isFibFixedPoint_iterate`: every integer $n \ge 1$ reaches a
  Fibonacci fixed point after finitely many iterations.
* `Papers.arxiv_2309_14501.isFibFixedPoint_iterate_fixedPointOrder_of_pos`: for every
  $n \ge 1$, the iterate at `fixedPointOrder n` is a Fibonacci fixed point.
* `Papers.arxiv_2309_14501.exists_eq_five_pow_or_twelve_mul_iterate`: every integer $n \ge 1$
  iterates to $5^r$ or $12 \cdot 5^r$ for some $r \ge 0$.

## Source correspondence

* `main.tex` (`arXiv:2309.14501`, Section 5):
  * Lemma 5.1:
    `fibOrder_iterate_mul_of_coprime`, `hasFiniteFixedPointOrder_mul_of_coprime`.
  * Theorem 1.5:
    `hasFiniteFixedPointOrder_of_pos`, `exists_isFibFixedPoint_iterate`,
    `isFibFixedPoint_iterate_fixedPointOrder_of_pos`, `exists_eq_five_pow_or_twelve_mul_iterate`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Iterated coprime LCM law and closure -/

/-- Iterated coprime product law: for positive coprime integers $a, b \ge 1$ and every iteration
count $k \ge 0$, $z^k(a b) = \mathrm{lcm}(z^k(a), z^k(b))$. -/
theorem fibOrder_iterate_mul_of_coprime {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcop : Nat.Coprime a b) (k : ℕ) :
    fibOrder^[k] (a * b) = Nat.lcm (fibOrder^[k] a) (fibOrder^[k] b) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    exact hcop.lcm_eq_mul.symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    exact fibOrder_lcm (one_le_fibOrder_iterate ha k) (one_le_fibOrder_iterate hb k)

/-- Coprime closure of finite fixed point order: if $a$ and $b$ are coprime integers with finite
fixed point order, then $a b$ has finite fixed point order. -/
theorem hasFiniteFixedPointOrder_mul_of_coprime {a b : ℕ} (hfa : HasFiniteFixedPointOrder a)
    (hfb : HasFiniteFixedPointOrder b) (hcop : Nat.Coprime a b) :
    HasFiniteFixedPointOrder (a * b) := by
  have ha : 1 ≤ a := (hasFiniteFixedPointOrder_iff.mp hfa).1
  have hb : 1 ≤ b := (hasFiniteFixedPointOrder_iff.mp hfb).1
  let k : ℕ := max (fixedPointOrder a) (fixedPointOrder b)
  have hfp_a : IsFibFixedPoint (fibOrder^[k] a) :=
    isFibFixedPoint_iterate_of_le (le_max_left _ _) (isFibFixedPoint_iterate_fixedPointOrder hfa)
  have hfp_b : IsFibFixedPoint (fibOrder^[k] b) :=
    isFibFixedPoint_iterate_of_le (le_max_right _ _) (isFibFixedPoint_iterate_fixedPointOrder hfb)
  have hfp_ab : IsFibFixedPoint (fibOrder^[k] (a * b)) := by
    rw [fibOrder_iterate_mul_of_coprime ha hb hcop k]
    exact IsFibFixedPoint.lcm hfp_a hfp_b
  exact hasFiniteFixedPointOrder_iff.mpr ⟨Nat.mul_pos ha hb, k, hfp_ab⟩

/-! ### Helper lemmas for termination -/

private lemma hasFiniteFixedPointOrder_of_isFibFixedPoint {n : ℕ} (hfp : IsFibFixedPoint n) :
    HasFiniteFixedPointOrder n :=
  hasFiniteFixedPointOrder_iff.mpr ⟨(isFibFixedPoint_iff.mp hfp).1, 0, hfp⟩

private lemma hasFiniteFixedPointOrder_of_fibOrder {n : ℕ} (hn : 1 ≤ n)
    (hz : HasFiniteFixedPointOrder (fibOrder n)) : HasFiniteFixedPointOrder n := by
  obtain ⟨_, k, hk⟩ := hasFiniteFixedPointOrder_iff.mp hz
  refine hasFiniteFixedPointOrder_iff.mpr ⟨hn, k + 1, ?_⟩
  rwa [Function.iterate_succ_apply]

private lemma hasFiniteFixedPointOrder_two_pow (a : ℕ) : HasFiniteFixedPointOrder (2 ^ a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    obtain ⟨-, -, -, h2, -, h3, -, h4, -, -, -, -, -, -, -, h8, -⟩ :=
      fibOrder_table_one_to_twelve
    rcases le_or_gt a 3 with ha3 | ha4
    · interval_cases a
      · simpa using hasFiniteFixedPointOrder_of_isFibFixedPoint isFibFixedPoint_one
      · exact hasFiniteFixedPointOrder_iff.mpr ⟨by decide, 4, h2 ▸ isFibFixedPoint_twelve⟩
      · exact hasFiniteFixedPointOrder_iff.mpr ⟨by decide, 2, h4 ▸ isFibFixedPoint_twelve⟩
      · exact hasFiniteFixedPointOrder_iff.mpr ⟨by decide, 2, h8 ▸ isFibFixedPoint_twelve⟩
    · have hza : fibOrder (2 ^ a) = 2 ^ (a - 2) * 3 := fibOrder_two_pow (by omega)
      have h2a2 : HasFiniteFixedPointOrder (2 ^ (a - 2)) := ih (a - 2) (by omega)
      have h3_fin : HasFiniteFixedPointOrder 3 :=
        hasFiniteFixedPointOrder_iff.mpr ⟨by decide, 3, h3 ▸ isFibFixedPoint_twelve⟩
      have hcop : Nat.Coprime (2 ^ (a - 2)) 3 := (by decide : Nat.Coprime 2 3).pow_left (a - 2)
      have hfz : HasFiniteFixedPointOrder (fibOrder (2 ^ a)) :=
        hza ▸ hasFiniteFixedPointOrder_mul_of_coprime h2a2 h3_fin hcop
      exact hasFiniteFixedPointOrder_of_fibOrder (Nat.one_le_pow a 2 (by decide)) hfz

/-! ### Universal finite fixed point order -/

/-- Universal termination: every positive integer $n \ge 1$ has finite fixed point order. -/
theorem hasFiniteFixedPointOrder_of_pos {n : ℕ} (hn : 1 ≤ n) : HasFiniteFixedPointOrder n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn_gt
    · exact hasFiniteFixedPointOrder_of_isFibFixedPoint isFibFixedPoint_one
    · let p : ℕ := n.minFac
      let e : ℕ := n.factorization p
      let b : ℕ := n / p ^ e
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hdvd : p ∣ n := Nat.minFac_dvd n
      have he : 1 ≤ e := (hp.dvd_iff_one_le_factorization (by omega)).mp hdvd
      have hab : p ^ e * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hpe_gt : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
      have hb_pos : 1 ≤ b := Nat.ordCompl_pos p (by omega)
      have hcop : Nat.Coprime (p ^ e) b := (Nat.coprime_ordCompl hp (by omega)).pow_left e
      by_cases hb1 : 1 < b
      · have hpe_lt : p ^ e < n := by
          calc
            p ^ e = p ^ e * 1 := (mul_one (p ^ e)).symm
            _ < p ^ e * b := Nat.mul_lt_mul_of_pos_left hb1 (by positivity)
            _ = n := hab
        have hb_lt : b < n := by
          calc
            b = 1 * b := (one_mul b).symm
            _ < p ^ e * b := Nat.mul_lt_mul_of_pos_right hpe_gt hb_pos
            _ = n := hab
        have hfa := ih (p ^ e) hpe_lt (by omega)
        have hfb := ih b hb_lt hb_pos
        rw [← hab]
        exact hasFiniteFixedPointOrder_mul_of_coprime hfa hfb hcop
      · have hb_eq : b = 1 := by omega
        have hn_eq : n = p ^ e := by rw [← hab, hb_eq, mul_one]
        by_cases he1 : e = 1
        · have hn_p : n = p := by rw [hn_eq, he1, pow_one]
          rw [hn_p]
          by_cases hp2 : p = 2
          · rw [hp2]
            simpa using hasFiniteFixedPointOrder_two_pow 1
          · by_cases hp5 : p = 5
            · rw [hp5]
              exact hasFiniteFixedPointOrder_of_isFibFixedPoint isFibFixedPoint_five
            · have hp3 : 3 ≤ p := by have := hp.two_le; omega
              have hle : fibOrder p ≤ p + 1 := fibOrder_prime_le_succ hp
              have hcop_p : Nat.Coprime p (fibOrder p) := coprime_prime_fibOrder hp hp5
              have hne_p : fibOrder p ≠ p := fun heq ↦
                hp.not_dvd_one (hcop_p.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_of_eq heq.symm))
              rcases lt_or_eq_of_le hle with hlt | heq
              · have hzp_lt : fibOrder p < n := by omega
                have hfz : HasFiniteFixedPointOrder (fibOrder p) :=
                  ih (fibOrder p) hzp_lt (fibOrder_pos hp.one_lt.le)
                exact hasFiniteFixedPointOrder_of_fibOrder hp.one_lt.le hfz
              · have h2dvd : 2 ∣ p + 1 := by
                  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
                  exact ⟨k + 1, by omega⟩
                let r : ℕ := (p + 1).factorization 2
                let t : ℕ := (p + 1) / 2 ^ r
                have hr : 1 ≤ r := (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
                have hrt : 2 ^ r * t = p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
                have ht_pos : 1 ≤ t := Nat.ordCompl_pos 2 (by omega)
                have hcop_rt : Nat.Coprime (2 ^ r) t :=
                  (Nat.coprime_ordCompl Nat.prime_two (by omega)).pow_left r
                have h2r_ge : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
                have ht_lt : t < n := by
                  have h2t : 2 * t ≤ 2 ^ r * t := Nat.mul_le_mul_right t h2r_ge
                  omega
                have hft : HasFiniteFixedPointOrder t := ih t ht_lt ht_pos
                have hfz : HasFiniteFixedPointOrder (fibOrder p) := by
                  rw [heq, ← hrt]
                  exact hasFiniteFixedPointOrder_mul_of_coprime
                    (hasFiniteFixedPointOrder_two_pow r) hft hcop_rt
                exact hasFiniteFixedPointOrder_of_fibOrder hp.one_lt.le hfz
        · rw [hn_eq]
          by_cases hp2 : p = 2
          · rw [hp2]
            exact hasFiniteFixedPointOrder_two_pow e
          · by_cases hp5 : p = 5
            · rw [hp5]
              exact hasFiniteFixedPointOrder_of_isFibFixedPoint (isFibFixedPoint_five_pow e)
            · obtain ⟨r, hr_le, hform⟩ := fibOrder_prime_pow_odd_exists hp hp2 he
              have hr_lt : r < e := by omega
              have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
              have hpr_lt : p ^ r < n := by
                rw [hn_eq]
                exact Nat.pow_lt_pow_right hp.one_lt hr_lt
              have hzp_pos : 1 ≤ fibOrder p := fibOrder_pos hp.one_lt.le
              have hzp_le : fibOrder p ≤ p + 1 := fibOrder_prime_le_succ hp
              have hp3 : 3 ≤ p := by have := hp.two_le; omega
              have hp_sq_le : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
              have hp_succ_lt : p + 1 < p ^ 2 := by
                rw [sq]
                nlinarith
              have hzp_lt : fibOrder p < n := by omega
              have hfpr : HasFiniteFixedPointOrder (p ^ r) := ih (p ^ r) hpr_lt hpr_pos
              have hfzp : HasFiniteFixedPointOrder (fibOrder p) := ih (fibOrder p) hzp_lt hzp_pos
              have hcop_pz : Nat.Coprime (p ^ r) (fibOrder p) :=
                (coprime_prime_fibOrder hp hp5).pow_left r
              have hfz : HasFiniteFixedPointOrder (fibOrder (p ^ e)) :=
                hform ▸ hasFiniteFixedPointOrder_mul_of_coprime hfpr hfzp hcop_pz
              exact hasFiniteFixedPointOrder_of_fibOrder (Nat.one_le_pow e p hp.pos) hfz

/-- Every positive integer $n \ge 1$ reaches a Fibonacci fixed point in finitely many iterations. -/
theorem exists_isFibFixedPoint_iterate {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, IsFibFixedPoint (fibOrder^[k] n) :=
  (hasFiniteFixedPointOrder_iff.mp (hasFiniteFixedPointOrder_of_pos hn)).2

/-- For every positive integer $n \ge 1$, the iterate at `fixedPointOrder n` is a Fibonacci fixed
point. -/
theorem isFibFixedPoint_iterate_fixedPointOrder_of_pos {n : ℕ} (hn : 1 ≤ n) :
    IsFibFixedPoint (fibOrder^[fixedPointOrder n] n) :=
  isFibFixedPoint_iterate_fixedPointOrder (hasFiniteFixedPointOrder_of_pos hn)

/-- Every positive integer $n \ge 1$ iterates in finitely many steps to either $5^r$ or
$12 \cdot 5^r$ for some $r \ge 0$. -/
theorem exists_eq_five_pow_or_twelve_mul_iterate {n : ℕ} (hn : 1 ≤ n) :
    ∃ k r : ℕ, fibOrder^[k] n = 5 ^ r ∨ fibOrder^[k] n = 12 * 5 ^ r := by
  obtain ⟨k, hk⟩ := exists_isFibFixedPoint_iterate hn
  obtain ⟨r, hr⟩ := isFibFixedPoint_iff_eq_five_pow_or_twelve_mul.mp hk
  exact ⟨k, r, hr⟩

end Papers.arxiv_2309_14501
