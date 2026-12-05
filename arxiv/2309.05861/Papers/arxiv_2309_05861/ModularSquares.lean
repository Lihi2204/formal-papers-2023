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

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Count
import TauCeti.Data.ZMod.UnitSquare
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.LegendreSymbol.QuadraticCongruence

/-!
# Modular Square Counting and Congruence Reductions

This module formalizes the modular quadratic congruence counting theory from Eun Hye Lee and
Ramin Takloo-Bighash, *A two variable zeta function associated to the space of binary forms of
degree $d$* (`arXiv:2309.05861v1`), in Lean with standard axioms.

For coprime integers $A, B$ with $A > 0$ and positive integers $m, n$, the coefficient
$C_{A, B}(m, n)$ counts solutions $x \pmod{m A}$ to $B x^2 \equiv -n \pmod{m A}$. Grouping the
lattice-point sum defining $Z_{A, B}(s_1, s_2)$ by $a = m$ and $A a c - B b^2 = n$ expresses the
Dirichlet series in terms of $C_{A, B}(m, n)$. Extracting $\delta = \gcd(B, m)$ reduces to the
coprime case $\gcd(m, B) = 1$, where inverting $B$ modulo $m A$ via an explicit odd representative
`oddModInv` turns $C_{A, B}(m, n)$ into the pure square-root count $C(m A, -f_{m A}(B) n)$.
Chinese Remainder Theorem multiplicativity and prime-power evaluations then yield local formulas
and the global upper bound $C_{A, B}(m, n) \le 4 \cdot 2^{\omega(m A)}$ for odd squarefree $n$.

## Main definitions

* `Papers.arxiv_2309_05861.countQuadCongruence`: the solution count
  $C_{A, B}(m, n) = \#\{x \bmod m |A| \mid B x^2 \equiv -n \bmod m |A|\}$.
* `Papers.arxiv_2309_05861.countSqMod`: the square-root count
  $C(m, n) = \#\{x \bmod m \mid x^2 \equiv n \bmod m\}$.
* `Papers.arxiv_2309_05861.oddModInv`: an explicit odd integer representative $f_k(x)$ of
  $x^{-1} \bmod k$ whenever $k > 0$ and $\gcd(x, k) = 1$.

## Main results

* `Papers.arxiv_2309_05861.countQuadCongruence_eq_card_fiber`,
  `Papers.arxiv_2309_05861.countQuadCongruence_le_mul`: fiber identification and the trivial
  bound $C_{A, B}(m, n) \le m |A|$.
* `Papers.arxiv_2309_05861.countSqMod_one`,
  `Papers.arxiv_2309_05861.countSqMod_mul_of_coprime`,
  `Papers.arxiv_2309_05861.countSqMod_prime_pow_of_not_dvd`,
  `Papers.arxiv_2309_05861.countSqMod_two_pow_of_odd`,
  `Papers.arxiv_2309_05861.countSqMod_prime_pow_factor`: complete evaluation of $C(m, n)$ across
  coprime products, odd prime powers, powers of $2$, and prime-power factors of $n$.
* `Papers.arxiv_2309_05861.oddModInv_odd`,
  `Papers.arxiv_2309_05861.mul_oddModInv_eq_one`: oddness and modular inverse property of
  `oddModInv`.
* `Papers.arxiv_2309_05861.countQuadCongruence_eq_zero_of_not_dvd`,
  `Papers.arxiv_2309_05861.countQuadCongruence_eq_mul_of_dvd`,
  `Papers.arxiv_2309_05861.countQuadCongruence_eq_countSqMod`: gcd-reduction and inversion
  identities for $C_{A, B}(m, n)$.
* `Papers.arxiv_2309_05861.countSqMod_prime_pow_neg_oddModInv_of_not_dvd`,
  `Papers.arxiv_2309_05861.countSqMod_prime_pow_neg_oddModInv_of_exact_dvd`,
  `Papers.arxiv_2309_05861.countSqMod_two_pow_neg_oddModInv`,
  `Papers.arxiv_2309_05861.countQuadCongruence_le`: local prime-power formulas and the
  divisor-type upper bound $C_{A, B}(m, n) \le 4 \cdot 2^{\omega(m |A|)}$ for odd squarefree $n$.

## Source correspondence

* Modular congruence setup and fiber counting: `countQuadCongruence`,
  `countQuadCongruence_eq_card_fiber`, `countQuadCongruence_le_mul`.
* GCD reduction and explicit odd inverse: `countQuadCongruence_eq_zero_of_not_dvd`,
  `countQuadCongruence_eq_mul_of_dvd`, `oddModInv`, `oddModInv_odd`, `mul_oddModInv_eq_one`,
  `countQuadCongruence_eq_countSqMod`, `countSqMod`.
* Multiplicativity and prime-power square-root evaluation: `countSqMod_mul_of_coprime`,
  `countSqMod_one`, `countSqMod_prime_pow_of_not_dvd`, `countSqMod_two_pow_of_odd`,
  `countSqMod_prime_pow_factor`.
* Prime-power product and divisor-type upper bound: `countSqMod_eq_prod_primeFactors`,
  `countQuadCongruence_eq_prod_primeFactors`, `countSqMod_prime_pow_neg_oddModInv_of_not_dvd`,
  `countSqMod_prime_pow_neg_oddModInv_of_exact_dvd`, `countSqMod_two_pow_neg_oddModInv`,
  `countQuadCongruence_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05861

/-! ### Counting solutions to quadratic congruences -/

/-- The number of solutions $x \bmod m |A|$ to the quadratic congruence
$B x^2 \equiv -n \pmod{m |A|}$. -/
@[expose] noncomputable def countQuadCongruence (A B : ℤ) (m n : ℕ) : ℕ :=
  Nat.card { x : ZMod (m * A.natAbs) //
    (B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs)) }

/-- Unfolding lemma for `countQuadCongruence`. -/
theorem countQuadCongruence_def (A B : ℤ) (m n : ℕ) :
    countQuadCongruence A B m n =
      Nat.card { x : ZMod (m * A.natAbs) //
        (B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs)) } := rfl

/-- The number of square roots $x \bmod m$ of an integer $n$. -/
@[expose] noncomputable def countSqMod (m : ℕ) (n : ℤ) : ℕ :=
  Nat.card { x : ZMod m // x ^ 2 = (n : ZMod m) }

/-- Unfolding lemma for `countSqMod`. -/
theorem countSqMod_def (m : ℕ) (n : ℤ) :
    countSqMod m n = Nat.card { x : ZMod m // x ^ 2 = (n : ZMod m) } := rfl

/-- `countSqMod m` depends only on the residue class of `n` modulo `m`. -/
theorem countSqMod_congr_right {m : ℕ} {n₁ n₂ : ℤ} (h : (n₁ : ZMod m) = (n₂ : ZMod m)) :
    countSqMod m n₁ = countSqMod m n₂ := by
  simp only [countSqMod_def, h]

/-- Trivial upper bound: $C_{A, B}(m, n) \le m |A|$ whenever $A > 0$ and $m > 0$. -/
theorem countQuadCongruence_le_mul {A B : ℤ} {m n : ℕ} (hA : 0 < A) (hm : 0 < m) :
    countQuadCongruence A B m n ≤ m * A.natAbs := by
  have hpos : 0 < m * A.natAbs := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  have : NeZero (m * A.natAbs) := ⟨hpos.ne'⟩
  rw [countQuadCongruence_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact (Finset.card_filter_le _ _).trans_eq (by simp [ZMod.card])

/-- Fiber identification relating the lattice sum over $0 \le b < A m$ and
$A m c - B b^2 = n$ to `countQuadCongruence A B m n`. -/
theorem countQuadCongruence_eq_card_fiber {A B : ℤ} {m n : ℕ} (hA : 0 < A) (hm : 0 < m) :
    Nat.card { p : ℤ × ℤ // 0 ≤ p.1 ∧ p.1 < A * m ∧ A * m * p.2 - B * p.1 ^ 2 = n } =
      countQuadCongruence A B m n := by
  have hmA_pos : 0 < m * A.natAbs := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  have : NeZero (m * A.natAbs) := ⟨hmA_pos.ne'⟩
  have hAm_eq : (A * m : ℤ) = ((m * A.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.natAbs_of_nonneg hA.le, mul_comm]
  have hAm_ne : (A * m : ℤ) ≠ 0 := by positivity
  refine Nat.card_congr ⟨fun p ↦ ⟨(p.1.1 : ZMod (m * A.natAbs)), ?_⟩,
    fun x ↦ ⟨((x.1.val : ℤ), ((n : ℤ) + B * (x.1.val : ℤ) ^ 2) / (A * m)), ?_⟩, ?_, ?_⟩
  · rcases p with ⟨⟨b, c⟩, _, _, hbc⟩
    have hcong := congrArg (Int.cast (R := ZMod (m * A.natAbs))) hbc
    have hcast_lhs : ((A * m * c - B * b ^ 2 : ℤ) : ZMod (m * A.natAbs)) =
        ((m * A.natAbs : ℕ) : ZMod (m * A.natAbs)) * (c : ZMod (m * A.natAbs)) -
          (B : ZMod (m * A.natAbs)) * (b : ZMod (m * A.natAbs)) ^ 2 := by
      rw [hAm_eq]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hcast_lhs, ZMod.natCast_self, zero_mul, zero_sub] at hcong
    dsimp only
    rw [← neg_neg ((B : ZMod (m * A.natAbs)) * (b : ZMod (m * A.natAbs)) ^ 2), hcong,
      Int.cast_natCast]
  · refine ⟨Int.natCast_nonneg _, ?_, ?_⟩
    · dsimp only
      rw [hAm_eq]
      exact_mod_cast x.1.val_lt
    · dsimp only
      have hdvd : ((m * A.natAbs : ℕ) : ℤ) ∣ B * (x.1.val : ℤ) ^ 2 + n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, x.2]
        ring
      rw [← hAm_eq, add_comm] at hdvd
      have hmul := Int.mul_ediv_cancel' hdvd
      linarith
  · rintro ⟨⟨b, c⟩, hb0, hbm, hbc⟩
    change b < A * m at hbm
    ext
    · dsimp only
      rw [hAm_eq] at hbm
      lift b to ℕ using hb0
      have hb_lt : b < m * A.natAbs := by exact_mod_cast hbm
      simp [ZMod.val_natCast_of_lt hb_lt]
    · dsimp only
      rw [hAm_eq] at hbm
      lift b to ℕ using hb0
      have hb_lt : b < m * A.natAbs := by exact_mod_cast hbm
      simp only [Int.cast_natCast, ZMod.val_natCast_of_lt hb_lt]
      have hnum : (n : ℤ) + B * (b : ℤ) ^ 2 = A * m * c := by linarith
      rw [hnum, Int.mul_ediv_cancel_left _ hAm_ne]
  · rintro ⟨x, hx⟩
    ext
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### Multiplicativity and local evaluation of `countSqMod` -/

/-- `C(1, n) = 1` for every integer `n`. -/
@[simp]
theorem countSqMod_one (n : ℤ) : countSqMod 1 n = 1 := by
  rw [countSqMod_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
  exact ⟨⟨0, by simp [Subsingleton.elim ((n : ZMod 1)) 0]⟩,
    fun a ↦ Subtype.ext (Subsingleton.elim a.1 0)⟩

/-- Chinese remainder multiplicativity for `countSqMod`: if `m₁` and `m₂` are positive and coprime,
then `countSqMod (m₁ * m₂) n = countSqMod m₁ n * countSqMod m₂ n`. -/
theorem countSqMod_mul_of_coprime {m₁ m₂ : ℕ} {n : ℤ} (hcop : Nat.Coprime m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    countSqMod (m₁ * m₂) n = countSqMod m₁ n * countSqMod m₂ n := by
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have : NeZero m₂ := ⟨hm₂.ne'⟩
  have : NeZero (m₁ * m₂) := ⟨(Nat.mul_pos hm₁ hm₂).ne'⟩
  let e := ZMod.chineseRemainder hcop
  have e_sub : { x : ZMod (m₁ * m₂) // x ^ 2 = (n : ZMod (m₁ * m₂)) } ≃
      { x : ZMod m₁ // x ^ 2 = (n : ZMod m₁) } × { y : ZMod m₂ // y ^ 2 = (n : ZMod m₂) } :=
    { toFun := fun x ↦
        (⟨(e x.1).1, by
          have hx := congrArg (fun z ↦ (e z).1) x.2
          rw [map_pow, map_intCast] at hx
          exact hx⟩,
         ⟨(e x.1).2, by
          have hx := congrArg (fun z ↦ (e z).2) x.2
          rw [map_pow, map_intCast] at hx
          exact hx⟩)
      invFun := fun p ↦ ⟨e.symm (p.1.1, p.2.1), by
        apply e.injective
        ext
        · simp only [map_pow, e.apply_symm_apply, map_intCast]
          exact p.1.2
        · simp only [map_pow, e.apply_symm_apply, map_intCast]
          exact p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun p ↦ Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  rw [countSqMod_def, countSqMod_def, countSqMod_def, Nat.card_congr e_sub, Nat.card_prod]

/-- Prime-power product decomposition of `countSqMod m n` for `0 < m`. -/
theorem countSqMod_eq_prod_primeFactors {m : ℕ} (hm : 0 < m) (n : ℤ) :
    countSqMod m n =
      ∏ p ∈ m.primeFactors, countSqMod (p ^ m.factorization p) n := by
  let P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C n
  have hP (k : ℕ) :
      countSqMod k n = Nat.card { x : ZMod k // Polynomial.aeval x P = 0 } := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp [P, sub_eq_zero]
  rw [hP m, ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors hm.ne' P]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [hP]

/-- Evaluation of `countSqMod (p ^ α) n` for an odd prime `p ∤ n` and `0 < α`. -/
theorem countSqMod_prime_pow_of_not_dvd {p α : ℕ} {n : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : ¬ (p : ℤ) ∣ n) (hα : 0 < α) :
    (countSqMod (p ^ α) n : ℤ) = 1 + @legendreSym p ⟨hp⟩ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : (n : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).not.mpr hpn
  rw [countSqMod_def, TauCeti.ZMod.natCard_sqrts_prime_pow_eq_legendreSym_add_one hp2 hα.ne' hn,
    add_comm]

private theorem countSqMod_two_of_odd {n : ℤ} (hn : Odd n) : countSqMod 2 n = 1 := by
  have hn2 : (n : ZMod 2) = 1 := by
    obtain ⟨k, rfl⟩ := hn
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]
  rw [countSqMod_def, hn2, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private theorem countSqMod_four_of_odd {n : ℤ} (hn : Odd n) :
    countSqMod 4 n = if n % 4 = 1 then 2 else 0 := by
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  rw [countSqMod_def, ← ZMod.intCast_mod n 4, show ((4 : ℕ) : ℤ) = 4 from rfl,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  rcases hmod with h | h
  · have h2 : (Finset.univ.filter (fun x : ZMod 4 ↦ x ^ 2 = ((1 : ℤ) : ZMod 4))).card = 2 := by
      decide
    rw [h, h2]
    simp
  · have h0 : (Finset.univ.filter (fun x : ZMod 4 ↦ x ^ 2 = ((3 : ℤ) : ZMod 4))).card = 0 := by
      decide
    rw [h, h0]
    simp

private theorem countSqMod_two_pow_one {α : ℕ} (hα : 3 ≤ α) :
    countSqMod (2 ^ α) 1 = 4 := by
  have h2pos : 0 < 2 ^ α := pow_pos (by decide) α
  have : NeZero (2 ^ α) := ⟨h2pos.ne'⟩
  have hhalf_ge : 4 ≤ 2 ^ (α - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (α - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_mul : 2 ^ α = 2 * 2 ^ (α - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  let r₁ : ℕ := 1
  let r₂ : ℕ := 2 ^ (α - 1) - 1
  let r₃ : ℕ := 2 ^ (α - 1) + 1
  let r₄ : ℕ := 2 ^ α - 1
  have hr_ord : r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧ r₄ < 2 ^ α := by
    dsimp only [r₁, r₂, r₃, r₄]
    omega
  have hsq_r (x : ZMod (2 ^ α)) :
      x ^ 2 = 1 ↔ x = r₁ ∨ x = r₂ ∨ x = r₃ ∨ x = r₄ := by
    constructor
    · intro hx
      have hdvd_nat : ((2 ^ α : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val, hx, sub_self]
      have hdvd : ((2 ^ α : ℕ) : ℤ) ∣ ((x.val : ℤ) - 1) * ((x.val : ℤ) + 1) := by
        rwa [show ((x.val : ℤ) - 1) * ((x.val : ℤ) + 1) = (x.val : ℤ) ^ 2 - 1 by ring]
      have h2m1_dvd : ((2 ^ (α - 1) : ℕ) : ℤ) ∣ (x.val : ℤ) - 1 ∨
          ((2 ^ (α - 1) : ℕ) : ℤ) ∣ (x.val : ℤ) + 1 := by
        have hodd_x : Odd x.val := by
          have hx2 : (2 : ℤ) ∣ ((x.val : ℤ) ^ 2 - 1) := by
            refine dvd_trans ?_ hdvd_nat
            exact_mod_cast dvd_pow_self 2 (by omega)
          rw [Nat.odd_iff]
          obtain ⟨q, hq⟩ := hx2
          have : ((x.val : ℤ) ^ 2) % 2 = 1 := by omega
          have hmod2 : x.val % 2 = 0 ∨ x.val % 2 = 1 := Nat.mod_two_eq_zero_or_one x.val
          rcases hmod2 with h0 | h1
          · have : (x.val : ℤ) % 2 = 0 := by exact_mod_cast h0
            have hsq0 : ((x.val : ℤ) ^ 2) % 2 = 0 := by
              rw [pow_two, Int.mul_emod, this]; norm_num
            omega
          · exact h1
        have hdiff_not4 : ¬ (4 : ℤ) ∣ (x.val : ℤ) - 1 ∨ ¬ (4 : ℤ) ∣ (x.val : ℤ) + 1 := by
          by_contra hboth
          push Not at hboth
          have h42 : (4 : ℤ) ∣ 2 := by
            have := dvd_sub hboth.2 hboth.1
            simpa only [show (x.val : ℤ) + 1 - ((x.val : ℤ) - 1) = 2 by ring] using this
          omega
        have h2dvd_sub : (2 : ℤ) ∣ (x.val : ℤ) - 1 := by
          obtain ⟨k, hk⟩ := hodd_x
          exact ⟨k, by omega⟩
        have h2dvd_add : (2 : ℤ) ∣ (x.val : ℤ) + 1 := by
          obtain ⟨k, hk⟩ := hodd_x
          exact ⟨k + 1, by omega⟩
        have hpow_int : ((2 ^ α : ℕ) : ℤ) = 2 * ((2 ^ (α - 1) : ℕ) : ℤ) := by
          exact_mod_cast hpow_mul
        have hcop_pow : ∀ (u v : ℤ), (2 : ℤ) ∣ u → ¬ (4 : ℤ) ∣ u →
            ((2 ^ α : ℕ) : ℤ) ∣ u * v → ((2 ^ (α - 1) : ℕ) : ℤ) ∣ v := by
          intro u v hu2 hu4 huv
          obtain ⟨u₀, rfl⟩ := hu2
          have hu₀_odd : IsCoprime u₀ ((2 ^ (α - 1) : ℕ) : ℤ) := by
            have h2u₀ : ¬ (2 : ℤ) ∣ u₀ := fun ⟨t, ht⟩ ↦ hu4 ⟨t, by linarith⟩
            have hp2_int : Prime (2 : ℤ) := Int.prime_iff_natAbs_prime.mpr Nat.prime_two
            exact (hp2_int.coprime_iff_not_dvd.mpr h2u₀).symm.pow_right
          rw [hpow_int, mul_assoc] at huv
          have h2dvd' : ((2 ^ (α - 1) : ℕ) : ℤ) ∣ u₀ * v :=
            Int.dvd_of_mul_dvd_mul_left (by norm_num) huv
          exact hu₀_odd.symm.dvd_of_dvd_mul_left h2dvd'
        rcases hdiff_not4 with hnot4 | hnot4
        · exact Or.inr (hcop_pow ((x.val : ℤ) - 1) ((x.val : ℤ) + 1) h2dvd_sub hnot4 hdvd)
        · rw [mul_comm] at hdvd
          exact Or.inl (hcop_pow ((x.val : ℤ) + 1) ((x.val : ℤ) - 1) h2dvd_add hnot4 hdvd)
      have hx_lt : x.val < 2 ^ α := x.val_lt
      have hhalf_pos : (0 : ℤ) < ((2 ^ (α - 1) : ℕ) : ℤ) := by positivity
      have hhalf_ge_int : (4 : ℤ) ≤ ((2 ^ (α - 1) : ℕ) : ℤ) := by exact_mod_cast hhalf_ge
      have hpow_int : ((2 ^ α : ℕ) : ℤ) = 2 * ((2 ^ (α - 1) : ℕ) : ℤ) := by
        exact_mod_cast hpow_mul
      rcases h2m1_dvd with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hlt : (x.val : ℤ) - 1 < 2 * ((2 ^ (α - 1) : ℕ) : ℤ) := by
          have : (x.val : ℤ) < ((2 ^ α : ℕ) : ℤ) := by exact_mod_cast hx_lt
          linarith
        have hgt : -((2 ^ (α - 1) : ℕ) : ℤ) < (x.val : ℤ) - 1 := by omega
        have hk_lt : k < 2 := by nlinarith
        have hk_gt : -1 < k := by nlinarith
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · left
          have hval : x.val = r₁ := by omega
          rw [← ZMod.natCast_zmod_val x, hval]
        · right; right; left
          have hval : (x.val : ℤ) = (r₃ : ℤ) := by
            dsimp only [r₃]
            rw [Nat.cast_add, Nat.cast_one]
            linarith
          rw [← ZMod.natCast_zmod_val x, (by exact_mod_cast hval : x.val = r₃)]
      · have hle : (x.val : ℤ) + 1 ≤ 2 * ((2 ^ (α - 1) : ℕ) : ℤ) := by
          have : (x.val : ℤ) < ((2 ^ α : ℕ) : ℤ) := by exact_mod_cast hx_lt
          linarith
        have hgt : 0 < (x.val : ℤ) + 1 := by positivity
        have hk_gt : 0 < k := by nlinarith
        have hk_le : k ≤ 2 := by nlinarith
        have hk12 : k = 1 ∨ k = 2 := by omega
        rcases hk12 with rfl | rfl
        · right; left
          have hval : (x.val : ℤ) = (r₂ : ℤ) := by
            dsimp only [r₂]
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          rw [← ZMod.natCast_zmod_val x, (by exact_mod_cast hval : x.val = r₂)]
        · right; right; right
          have hval : (x.val : ℤ) = (r₄ : ℤ) := by
            dsimp only [r₄]
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith
          rw [← ZMod.natCast_zmod_val x, (by exact_mod_cast hval : x.val = r₄)]
    · have h2pow_dvd : 2 ^ α ∣ 2 ^ (2 * (α - 1)) := Nat.pow_dvd_pow 2 (by omega)
      have hzero : ((2 ^ (α - 1) : ℕ) : ZMod (2 ^ α)) ^ 2 = 0 := by
        rw [← Nat.cast_pow, ← pow_mul, ZMod.natCast_eq_zero_iff]
        rwa [mul_comm]
      have htwo_mul : (2 : ZMod (2 ^ α)) * ((2 ^ (α - 1) : ℕ) : ZMod (2 ^ α)) = 0 := by
        rw [show (2 : ZMod (2 ^ α)) = ((2 : ℕ) : ZMod (2 ^ α)) from rfl, ← Nat.cast_mul,
          ← hpow_mul, ZMod.natCast_self]
      rintro (rfl | rfl | rfl | rfl)
      · simp [r₁]
      · dsimp only [r₂]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        linear_combination hzero - htwo_mul
      · dsimp only [r₃]
        rw [Nat.cast_add, Nat.cast_one]
        linear_combination hzero + htwo_mul
      · dsimp only [r₄]
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
        ring
  have hr_lt : ∀ r ∈ ({r₁, r₂, r₃, r₄} : Finset ℕ), r < 2 ^ α := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> omega
  have heq_set : Finset.univ.filter (fun x : ZMod (2 ^ α) ↦ x ^ 2 = 1) =
      ({r₁, r₂, r₃, r₄} : Finset ℕ).image (fun r : ℕ ↦ (r : ZMod (2 ^ α))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [hsq_r x]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨r₁, by simp, rfl⟩
      · exact ⟨r₂, by simp, rfl⟩
      · exact ⟨r₃, by simp, rfl⟩
      · exact ⟨r₄, by simp, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rw [countSqMod_def, Int.cast_one, Nat.card_eq_fintype_card, Fintype.card_subtype, heq_set,
    Finset.card_image_of_injOn (fun a ha b hb hab ↦ by
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (hr_lt a ha), ZMod.val_natCast_of_lt (hr_lt b hb)] at hval)]
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; omega),
    Finset.card_singleton]

private theorem countSqMod_two_pow_of_odd_ge_three {α : ℕ} {n : ℤ} (hn : Odd n) (hα : 3 ≤ α) :
    countSqMod (2 ^ α) n = if n % 8 = 1 then 4 else 0 := by
  have hmod : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    obtain ⟨k, rfl⟩ := hn
    omega
  split_ifs with hn8
  · obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = 1 + 8 * k := ⟨n / 8, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, α = m + 1 := ⟨α - 1, by omega⟩
    obtain ⟨u, hu⟩ := ZMod.exists_unit_sq_eq_one_add_eight_mul (k := m) (k : ZMod (2 ^ (m + 1)))
    have hu_n : (u : ZMod (2 ^ (m + 1))) ^ 2 = ((1 + 8 * k : ℤ) : ZMod (2 ^ (m + 1))) := by
      push_cast
      exact hu
    let e : { x : ZMod (2 ^ (m + 1)) // x ^ 2 = ((1 + 8 * k : ℤ) : ZMod (2 ^ (m + 1))) } ≃
        { y : ZMod (2 ^ (m + 1)) // y ^ 2 = (1 : ZMod (2 ^ (m + 1))) } :=
      { toFun := fun x ↦ ⟨x.1 * (u⁻¹ : (ZMod (2 ^ (m + 1)))ˣ), by
          rw [mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, x.2, ← hu_n,
            ← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]⟩
        invFun := fun y ↦ ⟨y.1 * (u : ZMod (2 ^ (m + 1))), by
          rw [mul_pow, y.2, one_mul, hu_n]⟩
        left_inv := fun x ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun y ↦ Subtype.ext (by simp [mul_assoc]) }
    rw [countSqMod_def, Nat.card_congr e, ← Int.cast_one, ← countSqMod_def]
    exact countSqMod_two_pow_one hα
  · have hdvd8 : (8 : ℕ) ∣ 2 ^ α := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact Nat.pow_dvd_pow 2 hα
    have hno : ∀ y : ZMod 8, y ^ 2 ≠ (n : ZMod 8) := by
      intro y hy
      rw [← ZMod.intCast_mod n 8, show ((8 : ℕ) : ℤ) = 8 from rfl] at hy
      rcases hmod with h1 | h3 | h5 | h7
      · exact hn8 h1
      · rw [h3] at hy; revert y hy; decide
      · rw [h5] at hy; revert y hy; decide
      · rw [h7] at hy; revert y hy; decide
    refine countSqMod_def (2 ^ α) n ▸ Nat.card_eq_zero.mpr (.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have hx8 := congrArg (ZMod.castHom hdvd8 (ZMod 8)) hx
    rw [map_pow, map_intCast] at hx8
    exact hno (ZMod.castHom hdvd8 (ZMod 8) x) hx8

/-- Evaluation of `countSqMod (2 ^ α) n` for odd `n` and `0 < α`. -/
theorem countSqMod_two_pow_of_odd {α : ℕ} {n : ℤ} (hn : Odd n) (hα : 0 < α) :
    countSqMod (2 ^ α) n =
      if α = 1 then 1
      else if α = 2 then (if n % 4 = 1 then 2 else 0)
      else (if n % 8 = 1 then 4 else 0) := by
  rcases Nat.lt_trichotomy α 2 with h1 | h2 | h3
  · have hα1 : α = 1 := by omega
    subst hα1
    simpa using countSqMod_two_of_odd hn
  · subst h2
    simpa using countSqMod_four_of_odd hn
  · have hite : (if α = 1 then 1
        else if α = 2 then (if n % 4 = 1 then 2 else 0)
        else (if n % 8 = 1 then 4 else 0)) =
        if n % 8 = 1 then 4 else 0 := by
      simp [show α ≠ 1 by omega, show α ≠ 2 by omega]
    rw [hite]
    exact countSqMod_two_pow_of_odd_ge_three hn h3

private lemma pow_dvd_of_pow_dvd_sq {p a b : ℕ} (hp : p.Prime) (h : p ^ a ∣ b ^ 2) :
    p ^ ((a + 1) / 2) ∣ b := by
  rcases eq_or_ne b 0 with rfl | hb
  · exact dvd_zero _
  have hle : a ≤ (b ^ 2).factorization p :=
    (hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hb)).mp h
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
  exact (hp.pow_dvd_iff_le_factorization hb).mpr (by omega)

private theorem countSqMod_prime_pow_zero {p α : ℕ} (hp : p.Prime) :
    countSqMod (p ^ α) 0 = p ^ (α / 2) := by
  have hp_pow_pos : 0 < p ^ α := pow_pos hp.pos α
  have : NeZero (p ^ α) := ⟨hp_pow_pos.ne'⟩
  have hdiv_sum : (α + 1) / 2 + α / 2 = α := by omega
  have hpow_split : p ^ α = p ^ ((α + 1) / 2) * p ^ (α / 2) := by
    rw [← pow_add, hdiv_sum]
  have hp_half_pos : 0 < p ^ ((α + 1) / 2) := pow_pos hp.pos _
  have hp_quot_pos : 0 < p ^ (α / 2) := pow_pos hp.pos _
  have : NeZero (p ^ (α / 2)) := ⟨hp_quot_pos.ne'⟩
  let e : ZMod (p ^ (α / 2)) ≃ { x : ZMod (p ^ α) // x ^ 2 = ((0 : ℤ) : ZMod (p ^ α)) } :=
    { toFun := fun y ↦ ⟨((y.val * p ^ ((α + 1) / 2) : ℕ) : ZMod (p ^ α)), by
        rw [Int.cast_zero, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) _⟩
      invFun := fun x ↦ ((x.1.val / p ^ ((α + 1) / 2) : ℕ) : ZMod (p ^ (α / 2)))
      left_inv := fun y ↦ by
        have hy_lt : y.val * p ^ ((α + 1) / 2) < p ^ α := by
          calc y.val * p ^ ((α + 1) / 2)
              < p ^ (α / 2) * p ^ ((α + 1) / 2) := Nat.mul_lt_mul_of_pos_right y.val_lt hp_half_pos
            _ = p ^ α := by rw [mul_comm, ← hpow_split]
        dsimp only
        rw [ZMod.val_natCast_of_lt hy_lt, Nat.mul_div_cancel _ hp_half_pos, ZMod.natCast_zmod_val]
      right_inv := fun x ↦ by
        apply Subtype.ext
        have hx0 : x.1 ^ 2 = 0 := by simpa using x.2
        have hdvd_sq : p ^ α ∣ x.1.val ^ 2 := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_pow, ZMod.natCast_zmod_val, hx0]
        have hdvd : p ^ ((α + 1) / 2) ∣ x.1.val := pow_dvd_of_pow_dvd_sq hp hdvd_sq
        have hq_lt : x.1.val / p ^ ((α + 1) / 2) < p ^ (α / 2) := by
          rw [Nat.div_lt_iff_lt_mul hp_half_pos, mul_comm, ← hpow_split]
          exact x.1.val_lt
        dsimp only
        rw [ZMod.val_natCast_of_lt hq_lt, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val] }
  rw [countSqMod_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- Evaluation of `countSqMod (p ^ α) (p ^ r * n₀)` for a prime `p` with `p ∤ n₀` and `0 < α`. -/
theorem countSqMod_prime_pow_factor {p α r : ℕ} {n₀ : ℤ} (hp : p.Prime) (hn₀ : n₀ ≠ 0)
    (hpn : ¬ (p : ℤ) ∣ n₀) (hα : 0 < α) :
    countSqMod (p ^ α) ((p : ℤ) ^ r * n₀) =
      if α ≤ r then p ^ (α / 2)
      else if Even r then p ^ (r / 2) * countSqMod (p ^ (α - r)) n₀
      else 0 := by
  have hp_pow_pos : 0 < p ^ α := pow_pos hp.pos α
  have : NeZero (p ^ α) := ⟨hp_pow_pos.ne'⟩
  have hα_pos : 0 < α := hα
  split_ifs with hαr heven
  · have hzero : (((p : ℤ) ^ r * n₀ : ℤ) : ZMod (p ^ α)) = ((0 : ℤ) : ZMod (p ^ α)) := by
      rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact dvd_mul_of_dvd_left (by exact_mod_cast Nat.pow_dvd_pow p hαr) n₀
    rw [countSqMod_congr_right hzero, countSqMod_prime_pow_zero hp]
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp heven
    have h2k_lt : 2 * k < α := by omega
    have hα_k_pos : 0 < α - k := by omega
    have hα_2k_pos : 0 < α - 2 * k := by omega
    have hpow_k_pos : 0 < p ^ k := pow_pos hp.pos k
    have hpow_α2k_pos : 0 < p ^ (α - 2 * k) := pow_pos hp.pos (α - 2 * k)
    have : NeZero (p ^ k) := ⟨hpow_k_pos.ne'⟩
    have : NeZero (p ^ (α - 2 * k)) := ⟨hpow_α2k_pos.ne'⟩
    have hpow_split₁ : p ^ α = p ^ k * p ^ (α - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hpow_split₂ : p ^ (α - k) = p ^ k * p ^ (α - 2 * k) := by
      rw [← pow_add, show k + (α - 2 * k) = α - k by omega]
    have hpow_split₃ : p ^ α = p ^ (2 * k) * p ^ (α - 2 * k) := by
      rw [← pow_add, Nat.add_sub_cancel' h2k_lt.le]
    let S_sub := { y : ZMod (p ^ (α - 2 * k)) // y ^ 2 = (n₀ : ZMod (p ^ (α - 2 * k))) }
    let S_full := { x : ZMod (p ^ α) // x ^ 2 = (((p : ℤ) ^ (2 * k) * n₀ : ℤ) : ZMod (p ^ α)) }
    let e : ZMod (p ^ k) × S_sub ≃ S_full :=
      { toFun := fun ⟨q, y⟩ ↦
          ⟨((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ZMod (p ^ α)), by
            have hdvd_y : ((p ^ (α - 2 * k) : ℕ) : ℤ) ∣ (y.1.val : ℤ) ^ 2 - n₀ := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast
              rw [ZMod.natCast_zmod_val, y.2, sub_self]
            have hdvd_full : ((p ^ α : ℕ) : ℤ) ∣
                ((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ℤ) ^ 2 -
                  (p : ℤ) ^ (2 * k) * n₀ := by
              have hsplit_int : ((p ^ α : ℕ) : ℤ) =
                  (p : ℤ) ^ (2 * k) * ((p ^ (α - 2 * k) : ℕ) : ℤ) := by
                exact_mod_cast hpow_split₃
              have hpow_2αk : ((p ^ α : ℕ) : ℤ) ∣ (p : ℤ) ^ (2 * (α - k)) := by
                exact_mod_cast Nat.pow_dvd_pow p (by omega : α ≤ 2 * (α - k))
              have hpow_cross : ((p ^ α : ℕ) : ℤ) ∣ (p : ℤ) ^ k * (p : ℤ) ^ (α - k) := by
                exact_mod_cast (by rw [hpow_split₁] : p ^ α ∣ p ^ k * p ^ (α - k))
              have h1 : ((p ^ α : ℕ) : ℤ) ∣ (p : ℤ) ^ (2 * k) * ((y.1.val : ℤ) ^ 2 - n₀) := by
                rw [hsplit_int]
                exact mul_dvd_mul_left _ hdvd_y
              have h2k_sq : (p : ℤ) ^ (2 * k) = ((p : ℤ) ^ k) ^ 2 := by
                rw [← pow_mul, mul_comm]
              have hident : ((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ℤ) ^ 2 -
                    (p : ℤ) ^ (2 * k) * n₀ =
                  (p : ℤ) ^ (2 * k) * ((y.1.val : ℤ) ^ 2 - n₀) +
                  2 * (y.1.val : ℤ) * (q.val : ℤ) * ((p : ℤ) ^ k * (p : ℤ) ^ (α - k)) +
                  (q.val : ℤ) ^ 2 * (p : ℤ) ^ (2 * (α - k)) := by
                push_cast
                rw [h2k_sq]
                ring
              rw [hident]
              exact dvd_add (dvd_add h1 (dvd_mul_of_dvd_right hpow_cross _))
                (dvd_mul_of_dvd_right hpow_2αk _)
            have hcast_eq : (((((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ℤ) ^ 2 -
                (p : ℤ) ^ (2 * k) * n₀ : ℤ) : ZMod (p ^ α))) = 0 :=
              (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_full
            rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, sub_eq_zero] at hcast_eq
            exact hcast_eq⟩
        invFun := fun x ↦
          let z := x.1.val / p ^ k
          ( ((z / p ^ (α - 2 * k) : ℕ) : ZMod (p ^ k)),
            ⟨(z : ZMod (p ^ (α - 2 * k))), by
              have hx_dvd : ((p ^ α : ℕ) : ℤ) ∣
                  (x.1.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k) * n₀ := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
                  Int.cast_natCast, ZMod.natCast_zmod_val, x.2, sub_self]
              have h2k_dvd_sq : p ^ (2 * k) ∣ x.1.val ^ 2 := by
                have h2k_dvd_α : (p : ℤ) ^ (2 * k) ∣ ((p ^ α : ℕ) : ℤ) := by
                  exact_mod_cast Nat.pow_dvd_pow p h2k_lt.le
                have h2k_dvd_diff := h2k_dvd_α.trans hx_dvd
                have h2k_dvd_x2 : (p : ℤ) ^ (2 * k) ∣ (x.1.val : ℤ) ^ 2 := by
                  have h := dvd_add h2k_dvd_diff (dvd_mul_right ((p : ℤ) ^ (2 * k)) n₀)
                  simpa using h
                exact_mod_cast h2k_dvd_x2
              have hk_dvd : p ^ k ∣ x.1.val := by
                have h := pow_dvd_of_pow_dvd_sq hp h2k_dvd_sq
                simpa only [show (2 * k + 1) / 2 = k by omega] using h
              have hx_eq : x.1.val = p ^ k * z := (Nat.mul_div_cancel' hk_dvd).symm
              have hx_dvd' : (p : ℤ) ^ (2 * k) * ((p ^ (α - 2 * k) : ℕ) : ℤ) ∣
                  (p : ℤ) ^ (2 * k) * ((z : ℤ) ^ 2 - n₀) := by
                rw [show (p : ℤ) ^ (2 * k) * ((p ^ (α - 2 * k) : ℕ) : ℤ) =
                  ((p ^ α : ℕ) : ℤ) by exact_mod_cast hpow_split₃.symm]
                have hsq_eq : (x.1.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k) * n₀ =
                    (p : ℤ) ^ (2 * k) * ((z : ℤ) ^ 2 - n₀) := by
                  rw [hx_eq]
                  push_cast
                  rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring]
                  ring
                rwa [← hsq_eq]
              have hsub_dvd : ((p ^ (α - 2 * k) : ℕ) : ℤ) ∣ (z : ℤ) ^ 2 - n₀ :=
                Int.dvd_of_mul_dvd_mul_left
                  (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hx_dvd'
              rw [← sub_eq_zero]
              simpa only [Int.cast_natCast, Int.cast_sub, Int.cast_pow] using
                (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hsub_dvd⟩ )
        left_inv := fun ⟨q, y⟩ ↦ by
          have hsum_lt : p ^ k * y.1.val + q.val * p ^ (α - k) < p ^ α := by
            have hy_lt : y.1.val < p ^ (α - 2 * k) := y.1.val_lt
            have hq_lt : q.val < p ^ k := q.val_lt
            have hstep1 : p ^ k * y.1.val < p ^ k * p ^ (α - 2 * k) :=
              Nat.mul_lt_mul_of_pos_left hy_lt hpow_k_pos
            have hstep2 : q.val ≤ p ^ k - 1 := Nat.le_pred_of_lt hq_lt
            have h1 : 1 ≤ p ^ k := hpow_k_pos
            have hmul : (p ^ k - 1) * p ^ (α - k) + p ^ (α - k) = p ^ α := by
              rw [show p ^ k - 1 = (p ^ k - 1) from rfl, ← Nat.add_one_mul,
                Nat.sub_add_cancel h1, hpow_split₁]
            calc p ^ k * y.1.val + q.val * p ^ (α - k)
                < p ^ (α - k) + q.val * p ^ (α - k) := by rw [hpow_split₂]; omega
              _ ≤ p ^ (α - k) + (p ^ k - 1) * p ^ (α - k) := by gcongr
              _ = p ^ α := by linarith
          have hz_eq : (p ^ k * y.1.val + q.val * p ^ (α - k)) / p ^ k =
              y.1.val + q.val * p ^ (α - 2 * k) := by
            rw [hpow_split₂, ← mul_assoc, mul_comm (q.val) (p ^ k), mul_assoc,
              ← Nat.mul_add, Nat.mul_div_cancel_left _ hpow_k_pos]
          have hval_sum : ((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ZMod (p ^ α)).val =
              p ^ k * y.1.val + q.val * p ^ (α - k) := ZMod.val_natCast_of_lt hsum_lt
          have hdiv : (y.1.val + q.val * p ^ (α - 2 * k)) / p ^ (α - 2 * k) = q.val := by
            rw [Nat.add_mul_div_right _ _ hpow_α2k_pos, Nat.div_eq_of_lt y.1.val_lt, zero_add]
          apply Prod.ext
          · change (((((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ZMod (p ^ α)).val / p ^ k) /
                p ^ (α - 2 * k) : ℕ) : ZMod (p ^ k)) = q
            rw [hval_sum, hz_eq, hdiv, ZMod.natCast_zmod_val]
          · apply Subtype.ext
            change ((((p ^ k * y.1.val + q.val * p ^ (α - k) : ℕ) : ZMod (p ^ α)).val / p ^ k : ℕ) :
                ZMod (p ^ (α - 2 * k))) = y.1
            rw [hval_sum, hz_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero,
              add_zero, ZMod.natCast_zmod_val]
        right_inv := fun x ↦ by
          apply Subtype.ext
          have hx_dvd : ((p ^ α : ℕ) : ℤ) ∣
              (x.1.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k) * n₀ := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
              Int.cast_natCast, ZMod.natCast_zmod_val, x.2, sub_self]
          have h2k_dvd_sq : p ^ (2 * k) ∣ x.1.val ^ 2 := by
            have h2k_dvd_α : (p : ℤ) ^ (2 * k) ∣ ((p ^ α : ℕ) : ℤ) := by
              exact_mod_cast Nat.pow_dvd_pow p h2k_lt.le
            have h2k_dvd_x2 : (p : ℤ) ^ (2 * k) ∣ (x.1.val : ℤ) ^ 2 := by
              have h := dvd_add (h2k_dvd_α.trans hx_dvd) (dvd_mul_right ((p : ℤ) ^ (2 * k)) n₀)
              simpa using h
            exact_mod_cast h2k_dvd_x2
          have hk_dvd : p ^ k ∣ x.1.val := by
            have h := pow_dvd_of_pow_dvd_sq hp h2k_dvd_sq
            simpa only [show (2 * k + 1) / 2 = k by omega] using h
          set z := x.1.val / p ^ k
          have hz_lt : z < p ^ (α - k) := by
            rw [Nat.div_lt_iff_lt_mul hpow_k_pos]
            calc x.1.val < p ^ α := x.1.val_lt
              _ = p ^ k * p ^ (α - k) := hpow_split₁
              _ = p ^ (α - k) * p ^ k := mul_comm _ _
          have hq_lt : z / p ^ (α - 2 * k) < p ^ k := by
            rw [Nat.div_lt_iff_lt_mul hpow_α2k_pos, ← hpow_split₂]
            exact hz_lt
          have hy_val : (z : ZMod (p ^ (α - 2 * k))).val = z % p ^ (α - 2 * k) :=
            ZMod.val_natCast (p ^ (α - 2 * k)) z
          dsimp only
          rw [hy_val, ZMod.val_natCast_of_lt hq_lt]
          have hsum : p ^ k * (z % p ^ (α - 2 * k)) + (z / p ^ (α - 2 * k)) * p ^ (α - k) =
              x.1.val := by
            rw [hpow_split₂, ← mul_assoc, mul_comm (z / p ^ (α - 2 * k)) (p ^ k), mul_assoc,
              ← Nat.mul_add, Nat.mod_add_div', Nat.mul_div_cancel' hk_dvd]
          rw [hsum, ZMod.natCast_zmod_val] }
    rw [countSqMod_def, ← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card,
      show (2 * k) / 2 = k by omega, countSqMod_def]
  · rw [Nat.not_even_iff_odd] at heven
    obtain ⟨k, rfl⟩ := heven
    have hr1 : 2 * k + 1 + 1 ≤ α := by omega
    refine countSqMod_def (p ^ α) ((p : ℤ) ^ (2 * k + 1) * n₀) ▸
      Nat.card_eq_zero.mpr (.inl ⟨fun ⟨x, hx⟩ ↦ ?_⟩)
    have hmul_ne : (p : ℤ) ^ (2 * k + 1) * n₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hn₀
    have hdvd_diff : ((p ^ α : ℕ) : ℤ) ∣ (x.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k + 1) * n₀ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        ZMod.natCast_zmod_val, hx, sub_self]
    have hdvd_r1 : (p : ℤ) ^ (2 * k + 2) ∣ (x.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k + 1) * n₀ :=
      (by exact_mod_cast Nat.pow_dvd_pow p hr1 : (p : ℤ) ^ (2 * k + 2) ∣ ((p ^ α : ℕ) : ℤ)).trans
        hdvd_diff
    have hdvd_r : (p : ℤ) ^ (2 * k + 1) ∣ (x.val : ℤ) ^ 2 - (p : ℤ) ^ (2 * k + 1) * n₀ :=
      (by exact_mod_cast Nat.pow_dvd_pow p (by omega : 2 * k + 1 ≤ 2 * k + 2) :
        (p : ℤ) ^ (2 * k + 1) ∣ (p : ℤ) ^ (2 * k + 2)).trans hdvd_r1
    have hdvd_x2 : p ^ (2 * k + 1) ∣ x.val ^ 2 := by
      have h : (p : ℤ) ^ (2 * k + 1) ∣ (x.val : ℤ) ^ 2 := by
        simpa using dvd_add hdvd_r (dvd_mul_right ((p : ℤ) ^ (2 * k + 1)) n₀)
      exact_mod_cast h
    have hk1_dvd_x : p ^ (k + 1) ∣ x.val := by
      have h := pow_dvd_of_pow_dvd_sq hp hdvd_x2
      simpa only [show (2 * k + 1 + 1) / 2 = k + 1 by omega] using h
    have hdvd_r1_x2 : (p : ℤ) ^ (2 * k + 2) ∣ (x.val : ℤ) ^ 2 := by
      have h : p ^ (2 * k + 2) ∣ x.val ^ 2 := by
        simpa only [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring] using
          pow_dvd_pow_of_dvd hk1_dvd_x 2
      exact_mod_cast h
    have hdvd_rhs : (p : ℤ) ^ (2 * k + 2) ∣ (p : ℤ) ^ (2 * k + 1) * n₀ := by
      have h := dvd_sub hdvd_r1_x2 hdvd_r1
      simpa using h
    have hp_dvd_n₀ : (p : ℤ) ∣ n₀ := by
      rw [show (p : ℤ) ^ (2 * k + 2) = (p : ℤ) ^ (2 * k + 1) * (p : ℤ) by rw [← pow_succ]]
        at hdvd_rhs
      exact Int.dvd_of_mul_dvd_mul_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero)) hdvd_rhs
    exact hpn hp_dvd_n₀

/-! ### Explicit odd modular inverse -/

/-- An explicit odd integer representative `f_k(x)` of the multiplicative inverse of `x` modulo `k`
when `k > 0` and `IsCoprime x k`. -/
@[expose] def oddModInv (k : ℕ) (x : ℤ) : ℤ :=
  let r : ℤ := (((x : ZMod k)⁻¹).val : ℤ)
  if Even r then r + k else r

/-- Unfolding lemma for `oddModInv`. -/
theorem oddModInv_def (k : ℕ) (x : ℤ) :
    oddModInv k x =
      let r : ℤ := (((x : ZMod k)⁻¹).val : ℤ)
      if Even r then r + k else r := rfl

/-- `(x * oddModInv k x : ZMod k) = 1` whenever `0 < k` and `IsCoprime x k`. -/
theorem mul_oddModInv_eq_one {k : ℕ} {x : ℤ} (hk : 0 < k) (hcop : IsCoprime x k) :
    (x * oddModInv k x : ZMod k) = 1 := by
  have : NeZero k := ⟨hk.ne'⟩
  have hunit : IsUnit (x : ZMod k) := (ZMod.isUnit_intCast_iff_isCoprime x k).mpr hcop.symm
  have hcast : (oddModInv k x : ZMod k) = (x : ZMod k)⁻¹ := by
    rw [oddModInv_def]
    dsimp only
    split_ifs <;> push_cast <;> simp
  rw [hcast, ZMod.mul_inv_of_unit _ hunit]

/-- `(oddModInv k x * x : ZMod k) = 1` whenever `0 < k` and `IsCoprime x k`. -/
theorem oddModInv_mul_eq_one {k : ℕ} {x : ℤ} (hk : 0 < k) (hcop : IsCoprime x k) :
    (oddModInv k x * x : ZMod k) = 1 := by
  rw [mul_comm, mul_oddModInv_eq_one hk hcop]

/-- `oddModInv k x` is always an odd integer when `0 < k` and `IsCoprime x k`. -/
theorem oddModInv_odd {k : ℕ} {x : ℤ} (hk : 0 < k) (hcop : IsCoprime x k) :
    Odd (oddModInv k x) := by
  have hinv := mul_oddModInv_eq_one hk hcop
  rw [oddModInv_def] at hinv ⊢
  dsimp only at hinv ⊢
  split_ifs at hinv ⊢ with heven
  · have hk_odd : Odd (k : ℤ) := by
      by_contra hke
      rw [Int.not_odd_iff_even] at hke
      obtain ⟨k₀, hk₀⟩ := even_iff_exists_two_mul.mp hke
      obtain ⟨r₀, hr₀⟩ := even_iff_exists_two_mul.mp heven
      have hinv0 : ((x * (((x : ZMod k)⁻¹).val : ℤ) - 1 : ℤ) : ZMod k) = 0 := by
        push_cast
        push_cast at hinv
        rw [ZMod.natCast_self, add_zero] at hinv
        rw [hinv, sub_self]
      have hdvd : (k : ℤ) ∣ x * (((x : ZMod k)⁻¹).val : ℤ) - 1 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hinv0
      have h2dvd : (2 : ℤ) ∣ x * (((x : ZMod k)⁻¹).val : ℤ) - 1 :=
        (show (2 : ℤ) ∣ k from ⟨k₀, hk₀⟩).trans hdvd
      rw [hr₀] at h2dvd
      obtain ⟨t, ht⟩ := h2dvd
      have : (2 : ℤ) * (x * r₀ - t) = 1 := by linarith
      omega
    exact heven.add_odd hk_odd
  · exact Int.not_even_iff_odd.mp heven

/-- `oddModInv k x` reduces to `(x : ZMod k)⁻¹` in `ZMod k`. -/
theorem oddModInv_zmod_eq_inv {k : ℕ} {x : ℤ} (hk : 0 < k) (hcop : IsCoprime x k) :
    (oddModInv k x : ZMod k) = (x : ZMod k)⁻¹ := by
  have : NeZero k := ⟨hk.ne'⟩
  have h1 := mul_oddModInv_eq_one hk hcop
  have hunit : IsUnit (x : ZMod k) := (ZMod.isUnit_intCast_iff_isCoprime x k).mpr hcop.symm
  calc (oddModInv k x : ZMod k)
      = ((x : ZMod k)⁻¹ * (x : ZMod k)) * (oddModInv k x : ZMod k) := by
          rw [ZMod.inv_mul_of_unit _ hunit, one_mul]
    _ = (x : ZMod k)⁻¹ * ((x : ZMod k) * (oddModInv k x : ZMod k)) := mul_assoc _ _ _
    _ = (x : ZMod k)⁻¹ := by rw [h1, mul_one]

/-- `oddModInv k x` is coprime to `k`. -/
theorem isCoprime_oddModInv {k : ℕ} {x : ℤ} (hk : 0 < k) (hcop : IsCoprime x k) :
    IsCoprime (oddModInv k x) k := by
  rw [isCoprime_comm, ← ZMod.isUnit_intCast_iff_isCoprime]
  refine IsUnit.of_mul_eq_one (x : ZMod k) ?_
  exact oddModInv_mul_eq_one hk hcop

/-- `(x * oddModInv k x : ZMod d) = 1` for every divisor `d ∣ k`. -/
theorem mul_oddModInv_zmod_of_dvd {d k : ℕ} {x : ℤ} (hk : 0 < k) (hdk : d ∣ k)
    (hcop : IsCoprime x k) : (x * oddModInv k x : ZMod d) = 1 := by
  have h := congrArg (ZMod.castHom hdk (ZMod d)) (mul_oddModInv_eq_one hk hcop)
  simpa only [map_mul, map_intCast, map_one] using h

/-- For a prime `p ∣ k`, the Legendre symbol satisfies `(f_k(x) / p) = (x / p)`. -/
theorem legendreSym_oddModInv {p k : ℕ} {x : ℤ} (hp : p.Prime) (hpk : p ∣ k) (hk : 0 < k)
    (hcop : IsCoprime x k) :
    @legendreSym p ⟨hp⟩ (oddModInv k x) = @legendreSym p ⟨hp⟩ x := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (x : ZMod p) * (oddModInv k x : ZMod p) = 1 := mul_oddModInv_zmod_of_dvd hk hpk hcop
  have hx_ne : (x : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hleg : legendreSym p x * legendreSym p (oddModInv k x) = 1 := by
    rw [← legendreSym.mul, ← legendreSym.at_one p]
    simp only [legendreSym, Int.cast_mul, h1, Int.cast_one]
  have hunit : legendreSym p x = 1 ∨ legendreSym p x = -1 :=
    legendreSym.eq_one_or_neg_one p hx_ne
  rcases hunit with h | h <;> rw [h] at hleg ⊢ <;> linarith

/-- Replacing the modulus `k` inside `oddModInv` by a divisor `d ∣ k` leaves `countSqMod d`
unchanged. -/
theorem countSqMod_neg_oddModInv_congr_of_dvd {d k : ℕ} {B : ℤ} (n : ℤ) (hd : 0 < d) (hk : 0 < k)
    (hdk : d ∣ k) (hBk : IsCoprime B k) :
    countSqMod d (-oddModInv k B * n) = countSqMod d (-oddModInv d B * n) := by
  have hBd : IsCoprime B d := hBk.of_isCoprime_of_dvd_right (by exact_mod_cast hdk)
  have h1 : (B : ZMod d) * (oddModInv k B : ZMod d) = 1 :=
    mul_oddModInv_zmod_of_dvd hk hdk hBk
  have h2 : (B : ZMod d) * (oddModInv d B : ZMod d) = 1 :=
    mul_oddModInv_eq_one hd hBd
  have hunit : IsUnit (B : ZMod d) := IsUnit.of_mul_eq_one (oddModInv d B : ZMod d) h2
  have heq : (oddModInv k B : ZMod d) = (oddModInv d B : ZMod d) :=
    hunit.mul_left_cancel (h1.trans h2.symm)
  refine countSqMod_congr_right ?_
  push_cast
  rw [heq]

/-! ### Reduction identities for `countQuadCongruence` -/

/-- If `δ = gcd(|B|, m)` does not divide `n`, then `C_{A, B}(m, n) = 0`. -/
theorem countQuadCongruence_eq_zero_of_not_dvd {A B : ℤ} {m n : ℕ}
    (hndvd : ¬ Nat.gcd B.natAbs m ∣ n) : countQuadCongruence A B m n = 0 := by
  rw [countQuadCongruence_def, Nat.card_eq_zero]
  left
  set δ := Nat.gcd B.natAbs m
  have hδB : (δ : ℤ) ∣ B := Int.natCast_dvd.mpr (Nat.gcd_dvd_left B.natAbs m)
  have hδm : (δ : ℤ) ∣ ((m * A.natAbs : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_of_dvd_left (Nat.gcd_dvd_right B.natAbs m) A.natAbs
  rcases eq_or_ne (m * A.natAbs) 0 with h0 | hne
  · rw [h0]
    refine ⟨fun ⟨x, hx⟩ ↦ hndvd ?_⟩
    let x' : ℤ := x
    have hx' : B * x' ^ 2 = -(n : ℤ) := hx
    have hn_dvd : (δ : ℤ) ∣ (n : ℤ) := by
      have h : (δ : ℤ) ∣ -(B * x' ^ 2) := dvd_neg.mpr (dvd_mul_of_dvd_left hδB _)
      rwa [show -(B * x' ^ 2) = (n : ℤ) by linarith] at h
    exact_mod_cast hn_dvd
  · have : NeZero (m * A.natAbs) := ⟨hne⟩
    refine ⟨fun ⟨x, hx⟩ ↦ hndvd ?_⟩
    have hdvd_mA : ((m * A.natAbs : ℕ) : ℤ) ∣ B * (x.val : ℤ) ^ 2 + (n : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hx, neg_add_cancel]
    have hδ_sum : (δ : ℤ) ∣ B * (x.val : ℤ) ^ 2 + (n : ℤ) := hδm.trans hdvd_mA
    have hδ_B : (δ : ℤ) ∣ B * (x.val : ℤ) ^ 2 := dvd_mul_of_dvd_left hδB _
    have hδ_n : (δ : ℤ) ∣ (n : ℤ) := by
      have h := dvd_sub hδ_sum hδ_B
      simpa using h
    exact_mod_cast hδ_n

/-- Extraction of `δ = gcd(|B|, m)`: when `A > 0`, `m > 0`, and `δ ∣ n`,
`C_{A, B}(m, n) = δ * C_{A, B / δ}(m / δ, n / δ)`. -/
theorem countQuadCongruence_eq_mul_of_dvd {A B : ℤ} {m n : ℕ} (hA : 0 < A) (hm : 0 < m)
    (hdvd : Nat.gcd B.natAbs m ∣ n) :
    countQuadCongruence A B m n =
      Nat.gcd B.natAbs m *
        countQuadCongruence A (B / (Nat.gcd B.natAbs m : ℤ))
          (m / Nat.gcd B.natAbs m) (n / Nat.gcd B.natAbs m) := by
  set δ := Nat.gcd B.natAbs m
  have hδ_pos : 0 < δ := Nat.gcd_pos_of_pos_right B.natAbs hm
  have hδm : δ ∣ m := Nat.gcd_dvd_right B.natAbs m
  have hδB : (δ : ℤ) ∣ B := Int.natCast_dvd.mpr (Nat.gcd_dvd_left B.natAbs m)
  have hm'_pos : 0 < m / δ := Nat.div_pos (Nat.le_of_dvd hm hδm) hδ_pos
  have hA_pos : 0 < A.natAbs := Int.natAbs_pos.mpr hA.ne'
  set M' := (m / δ) * A.natAbs
  have hM'_pos : 0 < M' := Nat.mul_pos hm'_pos hA_pos
  have hM_eq : m * A.natAbs = δ * M' := by
    dsimp only [M']
    rw [← mul_assoc, Nat.mul_div_cancel' hδm]
  have hM_eq_int : ((m * A.natAbs : ℕ) : ℤ) = (δ : ℤ) * (M' : ℤ) := by exact_mod_cast hM_eq
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have : NeZero (m * A.natAbs) := ⟨(Nat.mul_pos hm hA_pos).ne'⟩
  have hdiv : M' ∣ m * A.natAbs := ⟨δ, by rw [hM_eq, mul_comm]⟩
  let Q : ZMod M' → Prop := fun y ↦
    ((B / (δ : ℤ) : ℤ) : ZMod M') * y ^ 2 = -((n / δ : ℕ) : ZMod M')
  classical
  have hiff (x : ZMod (m * A.natAbs)) :
      ((B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs))) ↔
        Q (x.val : ZMod M') := by
    have hB_eq : B = (δ : ℤ) * (B / (δ : ℤ)) := (Int.mul_ediv_cancel' hδB).symm
    have hn_eq : (n : ℤ) = (δ : ℤ) * ((n / δ : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hLHS : ((B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs))) ↔
        ((m * A.natAbs : ℕ) : ℤ) ∣ B * (x.val : ℤ) ^ 2 + (n : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, eq_neg_iff_add_eq_zero]
    have hRHS : Q (x.val : ZMod M') ↔
        (M' : ℤ) ∣ (B / (δ : ℤ)) * (x.val : ℤ) ^ 2 + ((n / δ : ℕ) : ℤ) := by
      dsimp only [Q]
      have hcast_eq :
          (((B / (δ : ℤ)) * (x.val : ℤ) ^ 2 + ((n / δ : ℕ) : ℤ) : ℤ) : ZMod M') =
          ((B / (δ : ℤ) : ℤ) : ZMod M') * (x.val : ZMod M') ^ 2 + ((n / δ : ℕ) : ZMod M') := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hcast_eq, eq_neg_iff_add_eq_zero]
    rw [hLHS, hRHS, hM_eq_int]
    conv_lhs => rw [hB_eq, hn_eq]
    rw [show (δ : ℤ) * (B / (δ : ℤ)) * (x.val : ℤ) ^ 2 + (δ : ℤ) * ((n / δ : ℕ) : ℤ) =
      (δ : ℤ) * ((B / (δ : ℤ)) * (x.val : ℤ) ^ 2 + ((n / δ : ℕ) : ℤ)) by ring]
    exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hδ_pos.ne')
  have hmul := ZMod.mul_card_filter_natCast_val hdiv Q
  have hlhs : (Finset.univ.filter (fun x : ZMod (m * A.natAbs) ↦
      (B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs)))).card =
      (Finset.univ.filter (fun x : ZMod (m * A.natAbs) ↦ Q (x.val : ZMod M'))).card :=
    congrArg Finset.card (Finset.ext fun x ↦ by simp [hiff x])
  rw [← hlhs] at hmul
  have hmul' : M' * (Finset.univ.filter (fun x : ZMod (m * A.natAbs) ↦
      (B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs)))).card =
      M' * (δ * (Finset.univ.filter (fun y : ZMod M' ↦ Q y)).card) := by
    rw [hmul, hM_eq]
    ring
  have hcard_eq : (Finset.univ.filter (fun x : ZMod (m * A.natAbs) ↦
      (B : ZMod (m * A.natAbs)) * x ^ 2 = -(n : ZMod (m * A.natAbs)))).card =
      δ * (Finset.univ.filter (fun y : ZMod M' ↦ Q y)).card :=
    Nat.mul_left_cancel hM'_pos hmul'
  rw [countQuadCongruence_def, countQuadCongruence_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  exact hcard_eq

/-- Reduction of `C_{A, B}(m, n)` to `C(m |A|, -f_{m |A|}(B) n)` when `gcd(m |A|, |B|) = 1`. -/
theorem countQuadCongruence_eq_countSqMod {A B : ℤ} {m n : ℕ} (hmB : Nat.Coprime m B.natAbs)
    (hAB : Nat.Coprime A.natAbs B.natAbs) (hA : 0 < A) (hm : 0 < m) :
    countQuadCongruence A B m n = countSqMod (m * A.natAbs) (-oddModInv (m * A.natAbs) B * n) := by
  have hk_pos : 0 < m * A.natAbs := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  have hcop : IsCoprime B (m * A.natAbs : ℕ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact (hmB.mul_left hAB).symm
  have hinv : (B : ZMod (m * A.natAbs)) * (oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) =
      1 :=
    mul_oddModInv_eq_one hk_pos hcop
  rw [countQuadCongruence_def, countSqMod_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
  constructor
  · intro hx
    have h1 := congrArg ((oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) * ·) hx
    have hmul : (oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) *
        (B : ZMod (m * A.natAbs)) = 1 := by
      rw [mul_comm (oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs))]
      exact hinv
    calc x ^ 2 = 1 * x ^ 2 := (one_mul _).symm
      _ = ((oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) *
            (B : ZMod (m * A.natAbs))) * x ^ 2 := by rw [hmul]
      _ = (oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) *
            ((B : ZMod (m * A.natAbs)) * x ^ 2) := mul_assoc _ _ _
      _ = (oddModInv (m * A.natAbs) B : ZMod (m * A.natAbs)) *
            (-(n : ZMod (m * A.natAbs))) := h1
      _ = ((-oddModInv (m * A.natAbs) B * (n : ℤ) : ℤ) : ZMod (m * A.natAbs)) := by
            push_cast; ring
  · intro hx
    have h1 := congrArg ((B : ZMod (m * A.natAbs)) * ·) hx
    have hmul : ((B : ZMod (m * A.natAbs)) *
        ((-oddModInv (m * A.natAbs) B * (n : ℤ) : ℤ) : ZMod (m * A.natAbs))) =
        -(n : ZMod (m * A.natAbs)) := by
      push_cast
      linear_combination -(n : ZMod (m * A.natAbs)) * hinv
    exact h1.trans hmul

/-- Prime-factorization product formula for `C_{A, B}(m, n)` when `gcd(m |A|, |B|) = 1`. -/
theorem countQuadCongruence_eq_prod_primeFactors {A B : ℤ} {m n : ℕ}
    (hmB : Nat.Coprime m B.natAbs) (hAB : Nat.Coprime A.natAbs B.natAbs)
    (hA : 0 < A) (hm : 0 < m) :
    countQuadCongruence A B m n =
      ∏ p ∈ (m * A.natAbs).primeFactors,
        countSqMod (p ^ (m * A.natAbs).factorization p)
          (-oddModInv (m * A.natAbs) B * n) := by
  have hk_pos : 0 < m * A.natAbs := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  rw [countQuadCongruence_eq_countSqMod hmB hAB hA hm,
    countSqMod_eq_prod_primeFactors hk_pos]

/-- Local-inverse prime-factorization product formula for `C_{A, B}(m, n)`. -/
theorem countQuadCongruence_eq_prod_primeFactors_local {A B : ℤ} {m n : ℕ}
    (hmB : Nat.Coprime m B.natAbs) (hAB : Nat.Coprime A.natAbs B.natAbs)
    (hA : 0 < A) (hm : 0 < m) :
    countQuadCongruence A B m n =
      ∏ p ∈ (m * A.natAbs).primeFactors,
        countSqMod (p ^ (m * A.natAbs).factorization p)
          (-oddModInv (p ^ (m * A.natAbs).factorization p) B * n) := by
  have hk_pos : 0 < m * A.natAbs := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  have hBk : IsCoprime B (m * A.natAbs : ℕ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact (hmB.mul_left hAB).symm
  rw [countQuadCongruence_eq_prod_primeFactors hmB hAB hA hm]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd_pos : 0 < p ^ (m * A.natAbs).factorization p := pow_pos hpp.pos _
  exact countSqMod_neg_oddModInv_congr_of_dvd n hd_pos hk_pos (Nat.ordProj_dvd _ p) hBk

/-- Local evaluation at an odd prime `p ∣ k` with `p ∤ n`:
`C(p^α, -f_k(B) n) = 1 + (-B n / p)`. -/
theorem countSqMod_prime_pow_neg_oddModInv_of_not_dvd {p α k : ℕ} {B : ℤ} {n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) (hk : 0 < k) (hBk : IsCoprime B k)
    (hpn : ¬ p ∣ n) (hα : 0 < α) :
    (countSqMod (p ^ α) (-oddModInv k B * n) : ℤ) = 1 + @legendreSym p ⟨hp⟩ (-B * n) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (B : ZMod p) * (oddModInv k B : ZMod p) = 1 := mul_oddModInv_zmod_of_dvd hk hpk hBk
  have hinv_ndvd : ¬ (p : ℤ) ∣ oddModInv k B := by
    intro hdvd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, mul_zero] at h1
    exact zero_ne_one h1
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hn_ndvd : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpn
  have hprod_ndvd : ¬ (p : ℤ) ∣ (-oddModInv k B * n) := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with h_inv | h_n
    · exact hinv_ndvd (dvd_neg.mp h_inv)
    · exact hn_ndvd h_n
  rw [countSqMod_prime_pow_of_not_dvd hp hp2 hprod_ndvd hα,
    show (-oddModInv k B * (n : ℤ) : ℤ) = oddModInv k B * (-(n : ℤ)) by ring,
    show -B * (n : ℤ) = B * (-(n : ℤ)) by ring,
    legendreSym.mul, legendreSym.mul, legendreSym_oddModInv hp hpk hk hBk]

/-- Jacobi-symbol variant of `countSqMod_prime_pow_neg_oddModInv_of_not_dvd`. -/
theorem countSqMod_prime_pow_neg_oddModInv_of_not_dvd_eq_jacobiSym {p α k : ℕ} {B : ℤ} {n : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpk : p ∣ k) (hk : 0 < k) (hBk : IsCoprime B k)
    (hpn : ¬ p ∣ n) (hα : 0 < α) :
    (countSqMod (p ^ α) (-oddModInv k B * n) : ℤ) = 1 + jacobiSym (-B * n) p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2 hpk hk hBk hpn hα,
    jacobiSym.legendreSym.to_jacobiSym]

/-- Local evaluation at a prime `p ∣ k` with `p ∥ n`:
`C(p^α, -f_k(B) n) = 1` if `α = 1`, and `0` if `α > 1`. -/
theorem countSqMod_prime_pow_neg_oddModInv_of_exact_dvd {p α k : ℕ} {B : ℤ} {n : ℕ}
    (hp : p.Prime) (hpk : p ∣ k) (hk : 0 < k) (hBk : IsCoprime B k)
    (hpn : p ∣ n) (hp2n : ¬ p ^ 2 ∣ n) (hα : 0 < α) :
    countSqMod (p ^ α) (-oddModInv k B * n) = if α = 1 then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n₀, rfl⟩ := hpn
  have hn₀_ndvd : ¬ p ∣ n₀ := fun h ↦ hp2n (by rw [sq]; exact Nat.mul_dvd_mul_left p h)
  have hn₀_ne : n₀ ≠ 0 := fun h ↦ hn₀_ndvd (h ▸ dvd_zero p)
  have h1 : (B : ZMod p) * (oddModInv k B : ZMod p) = 1 := mul_oddModInv_zmod_of_dvd hk hpk hBk
  have hinv_ndvd : ¬ (p : ℤ) ∣ oddModInv k B := by
    intro hdvd
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd, mul_zero] at h1
    exact zero_ne_one h1
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  let m₀ : ℤ := -oddModInv k B * (n₀ : ℤ)
  have hm₀_ndvd : ¬ (p : ℤ) ∣ m₀ := by
    intro hdvd
    rcases hp_int.dvd_or_dvd hdvd with h_inv | h_n
    · exact hinv_ndvd (dvd_neg.mp h_inv)
    · exact hn₀_ndvd (by exact_mod_cast h_n)
  have hm₀_ne : m₀ ≠ 0 := fun h ↦ hm₀_ndvd (h ▸ dvd_zero _)
  have hfactor : (-oddModInv k B * ((p * n₀ : ℕ) : ℤ)) = (p : ℤ) ^ 1 * m₀ := by
    dsimp only [m₀]
    push_cast
    ring
  rw [hfactor, countSqMod_prime_pow_factor hp hm₀_ne hm₀_ndvd hα]
  rcases eq_or_ne α 1 with rfl | hα1
  · have : NeZero (p ^ (1 - 1)) := by rw [Nat.sub_self, pow_zero]; infer_instance
    split_ifs <;> simp_all
  · have hzero : (if α ≤ 1 then p ^ (α / 2)
        else if Even 1 then p ^ (1 / 2) * countSqMod (p ^ (α - 1)) m₀ else 0) = 0 := by
      split_ifs with hle hev
      · omega
      · exact absurd hev (by decide)
      · rfl
    rw [hzero]
    simp [hα1]

/-- Local evaluation at `p = 2` for `2 ^ α ∣ k` and odd `n`. -/
theorem countSqMod_two_pow_neg_oddModInv {α k : ℕ} {B : ℤ} {n : ℕ}
    (h2k : 2 ^ α ∣ k) (hk : 0 < k) (hBk : IsCoprime B k) (hn : Odd n) (hα : 0 < α) :
    countSqMod (2 ^ α) (-oddModInv k B * n) =
      if α = 1 then 1
      else if α = 2 then (if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0)
      else (if (n : ZMod 8) = -(B : ZMod 8) then 4 else 0) := by
  have hinv_odd : Odd (oddModInv k B) := oddModInv_odd hk hBk
  have hn_int_odd : Odd (n : ℤ) := by
    obtain ⟨t, rfl⟩ := hn
    exact ⟨t, by push_cast; ring⟩
  have hprod_odd : Odd (-oddModInv k B * (n : ℤ)) := (hinv_odd.neg).mul hn_int_odd
  rw [countSqMod_two_pow_of_odd hprod_odd hα]
  rcases Nat.lt_trichotomy α 2 with h1 | h2 | h3
  · have hα1 : α = 1 := by omega
    simp [hα1]
  · subst h2
    have h4k : 4 ∣ k := by simpa using h2k
    have hinv4 : (B : ZMod 4) * (oddModInv k B : ZMod 4) = 1 :=
      mul_oddModInv_zmod_of_dvd hk h4k hBk
    have hiff4 : (-oddModInv k B * (n : ℤ)) % 4 = 1 ↔ (n : ZMod 4) = -(B : ZMod 4) := by
      constructor
      · intro hmod
        have hz4 : ((-oddModInv k B * (n : ℤ) : ℤ) : ZMod 4) = 1 := by
          rw [← ZMod.intCast_mod, show ((4 : ℕ) : ℤ) = 4 from rfl, hmod]; rfl
        push_cast at hz4
        calc (n : ZMod 4) = 1 * (n : ZMod 4) := (one_mul _).symm
          _ = ((B : ZMod 4) * (oddModInv k B : ZMod 4)) * (n : ZMod 4) := by rw [hinv4]
          _ = -(B : ZMod 4) * (-(oddModInv k B : ZMod 4) * (n : ZMod 4)) := by ring
          _ = -(B : ZMod 4) * 1 := by rw [hz4]
          _ = -(B : ZMod 4) := mul_one _
      · intro hnB
        have hz4 : ((-oddModInv k B * (n : ℤ) : ℤ) : ZMod 4) = 1 := by
          push_cast
          rw [hnB]
          linear_combination hinv4
        have hdvd4 : ((4 : ℕ) : ℤ) ∣ (-oddModInv k B * (n : ℤ)) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz4, Int.cast_one, sub_self]
        omega
    have hlhs : (if (2 : ℕ) = 1 then 1
        else if (2 : ℕ) = 2 then (if (-oddModInv k B * (n : ℤ)) % 4 = 1 then 2 else 0)
        else (if (-oddModInv k B * (n : ℤ)) % 8 = 1 then 4 else 0)) =
        if (-oddModInv k B * (n : ℤ)) % 4 = 1 then 2 else 0 := rfl
    have hrhs : (if (2 : ℕ) = 1 then 1
        else if (2 : ℕ) = 2 then (if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0)
        else (if (n : ZMod 8) = -(B : ZMod 8) then 4 else 0)) =
        if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0 := rfl
    rw [hlhs, hrhs]
    simp only [neg_mul] at hiff4 ⊢
    by_cases hcond : (n : ZMod 4) = -(B : ZMod 4)
    · have hcond' : -(oddModInv k B * (n : ℤ)) % 4 = 1 := hiff4.mpr hcond
      simp [hcond, hcond']
    · have hcond' : ¬ -(oddModInv k B * (n : ℤ)) % 4 = 1 := fun h ↦ hcond (hiff4.mp h)
      simp [hcond, hcond']
  · have h8k : 8 ∣ k := (show 8 ∣ 2 ^ α from by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
      exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ α)).trans h2k
    have hinv8 : (B : ZMod 8) * (oddModInv k B : ZMod 8) = 1 :=
      mul_oddModInv_zmod_of_dvd hk h8k hBk
    have hiff8 : (-oddModInv k B * (n : ℤ)) % 8 = 1 ↔ (n : ZMod 8) = -(B : ZMod 8) := by
      constructor
      · intro hmod
        have hz8 : ((-oddModInv k B * (n : ℤ) : ℤ) : ZMod 8) = 1 := by
          rw [← ZMod.intCast_mod, show ((8 : ℕ) : ℤ) = 8 from rfl, hmod]; rfl
        push_cast at hz8
        calc (n : ZMod 8) = 1 * (n : ZMod 8) := (one_mul _).symm
          _ = ((B : ZMod 8) * (oddModInv k B : ZMod 8)) * (n : ZMod 8) := by rw [hinv8]
          _ = -(B : ZMod 8) * (-(oddModInv k B : ZMod 8) * (n : ZMod 8)) := by ring
          _ = -(B : ZMod 8) * 1 := by rw [hz8]
          _ = -(B : ZMod 8) := mul_one _
      · intro hnB
        have hz8 : ((-oddModInv k B * (n : ℤ) : ℤ) : ZMod 8) = 1 := by
          push_cast
          rw [hnB]
          linear_combination hinv8
        have hdvd8 : ((8 : ℕ) : ℤ) ∣ (-oddModInv k B * (n : ℤ)) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hz8, Int.cast_one, sub_self]
        omega
    have hlhs : (if α = 1 then 1
        else if α = 2 then (if (-oddModInv k B * (n : ℤ)) % 4 = 1 then 2 else 0)
        else (if (-oddModInv k B * (n : ℤ)) % 8 = 1 then 4 else 0)) =
        if (-oddModInv k B * (n : ℤ)) % 8 = 1 then 4 else 0 := by
      simp [show α ≠ 1 by omega, show α ≠ 2 by omega]
    have hrhs : (if α = 1 then 1
        else if α = 2 then (if (n : ZMod 4) = -(B : ZMod 4) then 2 else 0)
        else (if (n : ZMod 8) = -(B : ZMod 8) then 4 else 0)) =
        if (n : ZMod 8) = -(B : ZMod 8) then 4 else 0 := by
      simp [show α ≠ 1 by omega, show α ≠ 2 by omega]
    rw [hlhs, hrhs]
    simp only [neg_mul] at hiff8 ⊢
    by_cases hcond : (n : ZMod 8) = -(B : ZMod 8)
    · have hcond' : -(oddModInv k B * (n : ℤ)) % 8 = 1 := hiff8.mpr hcond
      simp [hcond, hcond']
    · have hcond' : ¬ -(oddModInv k B * (n : ℤ)) % 8 = 1 := fun h ↦ hcond (hiff8.mp h)
      simp [hcond, hcond']

/-- Divisor-type upper bound: for odd squarefree `n > 0` and coprime `A, B, m`,
`C_{A, B}(m, n) ≤ 4 * 2 ^ (m * |A|).primeFactors.card`. -/
theorem countQuadCongruence_le {A B : ℤ} {m n : ℕ} (hn_sq : Squarefree n) (hn_odd : Odd n)
    (hn_pos : 0 < n) (hAB : Nat.Coprime A.natAbs B.natAbs) (hmB : Nat.Coprime m B.natAbs)
    (hA : 0 < A) (hm : 0 < m) :
    countQuadCongruence A B m n ≤ 4 * 2 ^ (m * A.natAbs).primeFactors.card := by
  set k := m * A.natAbs
  have hk_pos : 0 < k := Nat.mul_pos hm (Int.natAbs_pos.mpr hA.ne')
  have hBk : IsCoprime B k := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast]
    exact (hmB.mul_left hAB).symm
  rw [countQuadCongruence_eq_prod_primeFactors hmB hAB hA hm]
  have hfactor_le (p : ℕ) (hp_mem : p ∈ k.primeFactors) :
      countSqMod (p ^ k.factorization p) (-oddModInv k B * n) ≤
        2 * (if p = 2 then 2 else 1) := by
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hp⟩
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hp_mem
    have hα : 0 < k.factorization p := hp.factorization_pos_of_dvd hk_pos.ne' hpk
    rcases eq_or_ne p 2 with rfl | hp2
    · rw [countSqMod_two_pow_neg_oddModInv (Nat.ordProj_dvd k 2) hk_pos hBk hn_odd hα]
      split_ifs <;> omega
    · have h2ite : (if p = 2 then 2 else 1) = 1 := by split_ifs <;> omega
      rw [h2ite, mul_one]
      by_cases hpn : p ∣ n
      · have hp2n : ¬ p ^ 2 ∣ n := fun h ↦
          hp.not_dvd_one (Nat.dvd_one.mpr (Nat.isUnit_iff.mp
            (hn_sq p (by simpa only [sq] using h))))
        rw [countSqMod_prime_pow_neg_oddModInv_of_exact_dvd hp hpk hk_pos hBk hpn hp2n hα]
        split_ifs <;> omega
      · have hval := countSqMod_prime_pow_neg_oddModInv_of_not_dvd hp hp2 hpk hk_pos hBk hpn hα
        have hle_leg : @legendreSym p ⟨hp⟩ (-B * n) ≤ 1 := by
          have htri : legendreSym p (-B * n) = 0 ∨ legendreSym p (-B * n) = 1 ∨
              legendreSym p (-B * n) = -1 := by
            by_cases h0 : ((-B * (n : ℤ) : ℤ) : ZMod p) = 0
            · exact Or.inl ((legendreSym.eq_zero_iff p (-B * n)).mpr h0)
            · exact Or.inr (legendreSym.eq_one_or_neg_one p h0)
          rcases htri with h | h | h <;> linarith
        omega
  have hprod_le :
      ∏ p ∈ k.primeFactors, countSqMod (p ^ k.factorization p) (-oddModInv k B * n) ≤
        ∏ p ∈ k.primeFactors, (2 * (if p = 2 then 2 else 1)) :=
    Finset.prod_le_prod hfactor_le
  have hprod_split :
      ∏ p ∈ k.primeFactors, (2 * (if p = 2 then 2 else 1)) =
        (∏ _p ∈ k.primeFactors, 2) * (∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1)) :=
    Finset.prod_mul_distrib
  have hprod2 : ∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1) ≤ 4 := by
    by_cases h2 : 2 ∈ k.primeFactors
    · have hsingle :
          ∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1) = if (2 : ℕ) = 2 then 2 else 1 :=
        Finset.prod_eq_single_of_mem 2 h2 (fun p _ hp2 ↦ by split_ifs <;> omega)
      rw [hsingle]
      decide
    · have hone : ∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1) = 1 :=
        Finset.prod_eq_one (fun p hp ↦ by
          have hne : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
          split_ifs <;> first | exact absurd ‹_› hne | rfl)
      rw [hone]
      decide
  have hn_pos_keep : 0 < n := hn_pos
  calc ∏ p ∈ k.primeFactors, countSqMod (p ^ k.factorization p) (-oddModInv k B * n)
      ≤ ∏ p ∈ k.primeFactors, (2 * (if p = 2 then 2 else 1)) := hprod_le
    _ = 2 ^ k.primeFactors.card * ∏ p ∈ k.primeFactors, (if p = 2 then 2 else 1) := by
          rw [hprod_split, Finset.prod_const]
    _ ≤ 2 ^ k.primeFactors.card * 4 := Nat.mul_le_mul_left _ hprod2
    _ = 4 * 2 ^ k.primeFactors.card := mul_comm _ _

end Papers.arxiv_2309_05861
