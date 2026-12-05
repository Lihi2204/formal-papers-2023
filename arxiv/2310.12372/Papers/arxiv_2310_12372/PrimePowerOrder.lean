module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu, "On
   groups occurring as absolute centers of finite groups", arXiv:2310.12372,
   https://arxiv.org/abs/2310.12372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.AbsoluteCenter
public import Papers.arxiv_2310_12372.ZMGroup

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Prime-Power Multiplicative Orders and Characteristic Subgroup Structure of ZM-Groups

This module formalizes the prime-power realization machinery, characteristic intermediate
subgroups, concrete subgroup-embedding obstruction on $\mathrm{ZM}(3, 4, 2)$, and subgroup
absolute-center divisibility bounds from Section 3 of Georgiana Fasolă and Marius Tărnăuceanu,
*On groups occurring as absolute centers of finite groups* (`arXiv:2310.12372v1`):

1. **Realizing multiplicative orders modulo primes**: using Dirichlet's theorem on primes in the
   arithmetic progression $1 + t N$ and cyclicity of $(\mathbb{Z}/p\mathbb{Z})^\times$, we realize
   any positive multiplicative order $o_p(r) = N$ above any bound, deduce prime-power realization
   $o_p(r) = q^\alpha$, and construct injective families of primes $p_1, \dots, p_k$ disjoint from
   $q_1, \dots, q_k$ with $o_{p_i}(r_i) = q_i^{\alpha_i}$.
2. **ZM-triple properties and pairwise coprimality**: for $o_p(r) = q^\alpha$ with $p, q$ prime and
   $\alpha > 0$, we establish $p \neq q$, $p \ge 3$, oddness of $p$, valid ZM-triple conditions for
   $(p, q^{2\alpha}, r)$ and for $(p, q^{\alpha + \beta}, r^{q^{\alpha - \beta}})$ ($1 \le \beta \le
   \alpha$), prime-divisor divisibility into $o_p(r)$, and pairwise coprimality of the orders
   $|\mathrm{ZM}(p_i, q_i^{2\alpha_i}, r_i)|$.
3. **Characteristic intermediate subgroups and $\mathrm{ZM}(3, 4, 2)$ obstruction**: we define
   $S_\beta = \langle a, b^{q^{\alpha - \beta}} \rangle \le \mathrm{ZM}(p, q^{2\alpha}, r)$, prove
   that $S_\beta$ is normal and characteristic, construct the explicit group isomorphism
   $S_\beta \simeq \mathrm{ZM}(p, q^{\alpha + \beta}, r^{q^{\alpha - \beta}})$, and show that
   $\mathrm{ZM}(3, 4, 2)$ contains no subgroup isomorphic to $\mathrm{ZM}(3, 2, 2)$.
4. **Subgroup absolute-center divisibility bound**: for every subgroup
   $T \le \mathrm{ZM}(p, q^{2\alpha}, r)$, $L(T)$ is cyclic of order dividing $q^\alpha$, hence
   isomorphic to a subgroup of $C_{q^\alpha}$.

## Main declarations

- **Multiplicative orders modulo primes**: `ZMGroup.exists_prime_gt_and_pos_mulOrderMod_eq`,
  `ZMGroup.exists_prime_and_pos_mulOrderMod_eq_prime_pow`,
  `ZMGroup.exists_distinct_primes_and_pos_mulOrderMod_eq_prime_pow`.
- **ZM-triple properties and coprime factor orders**:
  `ZMGroup.coprime_of_mulOrderMod_eq_prime_pow`, `ZMGroup.pos_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.ne_of_mulOrderMod_eq_prime_pow`, `ZMGroup.three_le_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.odd_of_mulOrderMod_eq_prime_pow`, `ZMGroup.coprime_pow_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.coprime_pow_two_mul_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.isCoprime_sub_one_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow`,
  `ZMGroup.dvd_mulOrderMod_of_prime_dvd_pow_two_mul`,
  `ZMGroup.two_dvd_mulOrderMod_of_two_dvd_pow_two_mul`, `ZMGroup.zmTriple_prime_pow_two_mul`,
  `ZMGroup.mulOrderMod_pow_prime_pow_sub`, `ZMGroup.isCoprime_pow_prime_pow_sub_sub_one`,
  `ZMGroup.pow_prime_pow_sub_pow_add_modEq_one`,
  `ZMGroup.dvd_mulOrderMod_pow_prime_pow_sub_of_prime_dvd`,
  `ZMGroup.two_dvd_mulOrderMod_pow_prime_pow_sub`, `ZMGroup.zmTriple_pow_prime_pow_sub`,
  `ZMGroup.natCard_prime_pow_two_mul`, `ZMGroup.finite_prime_pow_two_mul`,
  `ZMGroup.isZGroup_prime_pow_two_mul`, `ZMGroup.natCard_center_prime_pow_two_mul`,
  `ZMGroup.pairwise_coprime_natCard_prime_pow_two_mul`.
- **Characteristic intermediate subgroups and $\mathrm{ZM}(3, 4, 2)$ witness**:
  `ZMGroup.primePowSubgroup`, `ZMGroup.primePowSubgroup_def`,
  `ZMGroup.a_mem_primePowSubgroup`, `ZMGroup.b_pow_mem_primePowSubgroup`,
  `ZMGroup.normal_primePowSubgroup`, `ZMGroup.characteristic_primePowSubgroup`,
  `ZMGroup.primePowSubgroupMulEquiv`, `ZMGroup.coe_primePowSubgroupMulEquiv_symm_a`,
  `ZMGroup.coe_primePowSubgroupMulEquiv_symm_b`, `ZMGroup.primePowSubgroupMulEquiv_a`,
  `ZMGroup.primePowSubgroupMulEquiv_b_pow`, `ZMGroup.natCard_primePowSubgroup`,
  `ZMGroup.mulOrderMod_three_two`, `ZMGroup.eq_b_sq_of_sq_eq_one_three_four_two`,
  `ZMGroup.not_exists_subgroup_three_four_two_mulEquiv_three_two_two`.
- **Subgroup absolute-center bounds**: `ZMGroup.isCyclic_absoluteCenter_subgroup`,
  `ZMGroup.map_center_subgroup_le_center_of_commutator_ne_bot`,
  `ZMGroup.natCard_center_subgroup_dvd_of_commutator_ne_bot`,
  `ZMGroup.natCard_absoluteCenter_subgroup_dvd`,
  `ZMGroup.exists_subgroup_zmod_mulEquiv_absoluteCenter_subgroup`.

## Source correspondence

- `main.tex` (`arXiv:2310.12372v1`, Section 3):
  - Lines 234–240 (Lemma 3.1): `ZMGroup.exists_prime_and_pos_mulOrderMod_eq_prime_pow`.
  - Lines 242–245, 261–269: `ZMGroup.zmTriple_prime_pow_two_mul`,
    `ZMGroup.pairwise_coprime_natCard_prime_pow_two_mul`.
  - Lines 249–255 (Corollary 3.2):
    `ZMGroup.exists_distinct_primes_and_pos_mulOrderMod_eq_prime_pow`.
  - Line 273: `ZMGroup.primePowSubgroup`, `ZMGroup.normal_primePowSubgroup`,
    `ZMGroup.characteristic_primePowSubgroup`, `ZMGroup.primePowSubgroupMulEquiv`,
    `ZMGroup.zmTriple_pow_prime_pow_sub`.
  - Lines 275–278: `ZMGroup.isCyclic_absoluteCenter_subgroup`,
    `ZMGroup.natCard_center_subgroup_dvd_of_commutator_ne_bot`,
    `ZMGroup.natCard_absoluteCenter_subgroup_dvd`,
    `ZMGroup.exists_subgroup_zmod_mulEquiv_absoluteCenter_subgroup`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2310_12372

namespace ZMGroup

/-! ### 1. Realizing Multiplicative Orders Modulo Primes -/

/-- For every positive integer `N` and bound `B`, there exist a prime `p > B` and a positive
integer `r` whose multiplicative order modulo `p` equals `N`. -/
theorem exists_prime_gt_and_pos_mulOrderMod_eq {N : ℕ} (hN : 0 < N) (B : ℕ) :
    ∃ p > B, ∃ r > 0, p.Prime ∧ mulOrderMod p r = N := by
  obtain ⟨p, hpB, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B hN.ne' (Nat.coprime_one_left N)
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hdvd : N ∣ p - 1 := by
    have hmod0 : (p - 1) + 1 ≡ 0 + 1 [MOD N] := by
      rw [Nat.sub_add_cancel hp.one_lt.le, zero_add]; exact hp_mod
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hmod0)
  obtain ⟨t, ht⟩ := hdvd
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ hp1_pos.ne' (by rw [ht, ht0, mul_zero])
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hg_ord : orderOf g = N * t := hg.trans (hcard_units.trans ht)
  let u : (ZMod p)ˣ := g ^ t
  have hu_ord : orderOf u = N := by
    rw [orderOf_pow_of_dvd ht_pos.ne' (by rw [hg_ord]; exact dvd_mul_left t N),
      hg_ord, Nat.mul_div_cancel _ ht_pos]
  let r : ℕ := (u : ZMod p).val
  have hr_cast : (r : ZMod p) = (u : ZMod p) := ZMod.natCast_zmod_val (u : ZMod p)
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hr0 ↦ Units.ne_zero u ?_
    rw [← hr_cast, hr0, Nat.cast_zero]
  have ho : mulOrderMod p r = N := by
    rw [mulOrderMod_def, hr_cast, orderOf_units, hu_ord]
  exact ⟨p, hpB, r, hr_pos, hp, ho⟩

/-- For any prime `q` and positive exponent `α`, there exist a prime `p` and a positive integer `r`
such that `ZMGroup.mulOrderMod p r = q ^ α`. -/
theorem exists_prime_and_pos_mulOrderMod_eq_prime_pow {q α : ℕ} (hq : q.Prime) (hα : 0 < α) :
    ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ mulOrderMod p r = q ^ α := by
  have hqa_pos : 0 < q ^ α := zero_lt_one.trans (one_lt_pow₀ hq.one_lt hα.ne')
  obtain ⟨p, -, r, hr, hp, ho⟩ := exists_prime_gt_and_pos_mulOrderMod_eq hqa_pos 0
  exact ⟨p, r, hp, hr, ho⟩

private lemma exists_strictMono_primes_gt_and_pos_mulOrderMod_eq {k : ℕ} (N : Fin k → ℕ)
    (hN : ∀ i, 0 < N i) (B : ℕ) :
    ∃ p r : Fin k → ℕ,
      StrictMono p ∧
      (∀ i, B < p i) ∧
      (∀ i, (p i).Prime) ∧
      (∀ i, 0 < r i) ∧
      (∀ i, mulOrderMod (p i) (r i) = N i) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨p₀, r₀, hmono₀, hgt₀, hp₀, hr₀, ho₀⟩ :=
      ih (fun i ↦ N i.castSucc) (fun i ↦ hN i.castSucc)
    let B' : ℕ := B + ∑ i : Fin k, p₀ i
    obtain ⟨pL, hpL_gt, rL, hrL, hpL, hoL⟩ :=
      exists_prime_gt_and_pos_mulOrderMod_eq (hN (Fin.last k)) B'
    refine ⟨Fin.snoc p₀ pL, Fin.snoc r₀ rL, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hmono₀ (Fin.castSucc_lt_castSucc_iff.mp hij)
        · rw [Fin.snoc_castSucc, Fin.snoc_last]
          have hi_le : p₀ i' ≤ B' :=
            le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i'))
              (Nat.le_add_left _ B)
          exact lt_of_le_of_lt hi_le hpL_gt
      · exact absurd hij (not_lt_of_ge (Fin.le_last j))
    · refine Fin.lastCases ?_ (fun i ↦ ?_)
      · rw [Fin.snoc_last]
        exact lt_of_le_of_lt (Nat.le_add_right B _) hpL_gt
      · rw [Fin.snoc_castSucc]
        exact hgt₀ i
    · refine Fin.lastCases (by simpa) (fun i ↦ by simpa using hp₀ i)
    · refine Fin.lastCases (by simpa) (fun i ↦ by simpa using hr₀ i)
    · refine Fin.lastCases (by simpa) (fun i ↦ by simpa using ho₀ i)

/-- Given primes `q i` and positive exponents `α i` indexed by `Fin k`, there exist pairwise
distinct primes `p i` disjoint from all `q j` and positive integers `r i` such that
`ZMGroup.mulOrderMod (p i) (r i) = q i ^ α i` for every `i`. -/
theorem exists_distinct_primes_and_pos_mulOrderMod_eq_prime_pow
    {k : ℕ} (q α : Fin k → ℕ) (hq : ∀ i, (q i).Prime) (hα : ∀ i, 0 < α i) :
    ∃ p r : Fin k → ℕ,
      Function.Injective p ∧
      (∀ i, (p i).Prime) ∧
      (∀ i j, p i ≠ q j) ∧
      (∀ i, 0 < r i) ∧
      (∀ i, mulOrderMod (p i) (r i) = q i ^ α i) := by
  let B : ℕ := ∑ j : Fin k, q j
  have hN : ∀ i : Fin k, 0 < q i ^ α i := fun i ↦
    zero_lt_one.trans (one_lt_pow₀ (hq i).one_lt (hα i).ne')
  obtain ⟨p, r, hmono, hgt, hp, hr, ho⟩ :=
    exists_strictMono_primes_gt_and_pos_mulOrderMod_eq (fun i ↦ q i ^ α i) hN B
  refine ⟨p, r, hmono.injective, hp, fun i j ↦ ?_, hr, ho⟩
  have hqj_le : q j ≤ B :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  exact (lt_of_le_of_lt hqj_le (hgt i)).ne'

/-! ### 2. ZM-Triple Arithmetic and Pairwise Coprimality for Prime-Power Realizations -/

/-- If `o_p(r) = q ^ α` for a prime `q`, then `gcd(r, p) = 1`. -/
theorem coprime_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hq : q.Prime)
    (ho : mulOrderMod p r = q ^ α) : r.Coprime p :=
  coprime_of_pow_modEq_one (pow_pos hq.pos α) (mulOrderMod_dvd_iff_modEq_one.mp (ho ▸ dvd_rfl))

/-- If `o_p(r) = q ^ α` for primes `p` and `q`, then `0 < r`. -/
theorem pos_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : mulOrderMod p r = q ^ α) : 0 < r := by
  refine Nat.pos_of_ne_zero fun hr0 ↦ hp.ne_one ?_
  have hcop := coprime_of_mulOrderMod_eq_prime_pow hq ho
  rwa [hr0, Nat.coprime_zero_left] at hcop

private lemma prime_pow_dvd_pred_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (ho : mulOrderMod p r = q ^ α) : q ^ α ∣ p - 1 := by
  have hdvd := mulOrderMod_dvd_totient hp.pos (coprime_of_mulOrderMod_eq_prime_pow hq ho)
  rwa [ho, Nat.totient_prime hp] at hdvd

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `p ≠ q`. -/
theorem ne_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) : p ≠ q := by
  intro hpq
  subst hpq
  have hdvd : p ∣ p - 1 :=
    (dvd_pow_self p hα.ne').trans (prime_pow_dvd_pred_of_mulOrderMod_eq_prime_pow hp hq ho)
  have hp1 := hp.one_lt
  have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hdvd
  omega

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `3 ≤ p`. -/
theorem three_le_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) : 3 ≤ p := by
  have h1 : 1 < q ^ α := one_lt_pow₀ hq.one_lt hα.ne'
  have hdvd := prime_pow_dvd_pred_of_mulOrderMod_eq_prime_pow hp hq ho
  have hle : q ^ α ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
  have hp2 := hp.two_le
  omega

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `p` is odd. -/
theorem odd_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) : Odd p := by
  have h3 := three_le_of_mulOrderMod_eq_prime_pow hp hq hα ho
  exact hp.odd_of_ne_two (by omega)

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `p` is coprime to `q ^ k` for every
`k : ℕ`. -/
theorem coprime_pow_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) (k : ℕ) : p.Coprime (q ^ k) :=
  ((Nat.coprime_primes hp hq).mpr (ne_of_mulOrderMod_eq_prime_pow hp hq hα ho)).pow_right k

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `p` is coprime to `q ^ (2 * α)`. -/
theorem coprime_pow_two_mul_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) : p.Coprime (q ^ (2 * α)) :=
  coprime_pow_of_mulOrderMod_eq_prime_pow hp hq hα ho (2 * α)

/-- If `o_p(r) = q ^ α` with `p, q` prime and `0 < α`, then `p` and `r - 1` are coprime in `ℤ`. -/
theorem isCoprime_sub_one_of_mulOrderMod_eq_prime_pow {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) :
    IsCoprime (p : ℤ) ((r : ℤ) - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  refine (ZMod.isUnit_intCast_iff_isCoprime ((r : ℤ) - 1) p).mp ?_
  rw [isUnit_iff_ne_zero, Int.cast_sub, Int.cast_natCast, Int.cast_one, sub_ne_zero]
  intro hr1
  have ho1 : mulOrderMod p r = 1 := by rw [mulOrderMod_def, hr1, orderOf_one]
  have hgt : 1 < q ^ α := one_lt_pow₀ hq.one_lt hα.ne'
  omega

/-- If `o_p(r) = q ^ α`, then `r ^ (q ^ (2 * α)) ≡ 1 [MOD p]`. -/
theorem pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow {p q α r : ℕ}
    (ho : mulOrderMod p r = q ^ α) : r ^ (q ^ (2 * α)) ≡ 1 [MOD p] := by
  refine mulOrderMod_dvd_iff_modEq_one.mp ?_
  rw [ho, two_mul, pow_add]
  exact dvd_mul_right (q ^ α) (q ^ α)

/-- Every prime divisor `s` of `q ^ (2 * α)` divides `o_p(r)` when `q` is prime, `0 < α`, and
`o_p(r) = q ^ α`. -/
theorem dvd_mulOrderMod_of_prime_dvd_pow_two_mul {p q α r s : ℕ} (hq : q.Prime) (hα : 0 < α)
    (ho : mulOrderMod p r = q ^ α) (hs : s.Prime) (hdvd : s ∣ q ^ (2 * α)) :
    s ∣ mulOrderMod p r := by
  have hsq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hdvd)
  rw [hsq, ho]; exact dvd_pow_self q hα.ne'

/-- Whenever `2 ∣ q ^ (2 * α)`, `2` divides `o_p(r)` when `q` is prime, `0 < α`, and
`o_p(r) = q ^ α`. -/
theorem two_dvd_mulOrderMod_of_two_dvd_pow_two_mul {p q α r : ℕ} (hq : q.Prime) (hα : 0 < α)
    (ho : mulOrderMod p r = q ^ α) (h2 : 2 ∣ q ^ (2 * α)) :
    2 ∣ mulOrderMod p r :=
  dvd_mulOrderMod_of_prime_dvd_pow_two_mul hq hα ho Nat.prime_two h2

/-- Combined ZM-triple properties for `(p, q ^ (2 * α), r)` when `p, q` are prime, `0 < α`,
`0 < r`, and `o_p(r) = q ^ α`. -/
theorem zmTriple_prime_pow_two_mul {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (hr : 0 < r) (ho : mulOrderMod p r = q ^ α) :
    0 < r ∧ p ≠ q ∧ 3 ≤ p ∧ Odd p ∧ p.Coprime (q ^ (2 * α)) ∧
      IsCoprime (p : ℤ) ((r : ℤ) - 1) ∧ r ^ (q ^ (2 * α)) ≡ 1 [MOD p] ∧
      (∀ s : ℕ, s.Prime → s ∣ q ^ (2 * α) → s ∣ mulOrderMod p r) ∧
      (2 ∣ q ^ (2 * α) → 2 ∣ mulOrderMod p r) :=
  ⟨hr, ne_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    three_le_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    odd_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    coprime_pow_two_mul_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho,
    fun _ hs hdvd ↦ dvd_mulOrderMod_of_prime_dvd_pow_two_mul hq hα ho hs hdvd,
    two_dvd_mulOrderMod_of_two_dvd_pow_two_mul hq hα ho⟩

/-- For `β ≤ α` and `o_p(r) = q ^ α` with `q` prime, `r ^ (q ^ (α - β))` has multiplicative order
`q ^ β` modulo `p`. -/
theorem mulOrderMod_pow_prime_pow_sub {p q α β r : ℕ} (hq : q.Prime) (hβα : β ≤ α)
    (ho : mulOrderMod p r = q ^ α) :
    mulOrderMod p (r ^ (q ^ (α - β))) = q ^ β := by
  have hord : orderOf (r : ZMod p) = q ^ (α - β) * q ^ β := by
    rw [← mulOrderMod_def, ho, ← pow_add, Nat.sub_add_cancel hβα]
  have hpos : 0 < q ^ (α - β) := pow_pos hq.pos (α - β)
  rw [mulOrderMod_def, Nat.cast_pow,
    orderOf_pow_of_dvd hpos.ne' (by rw [hord]; exact dvd_mul_right _ _),
    hord, Nat.mul_div_right _ hpos]

/-- For primes `p, q`, `0 < β ≤ α`, and `o_p(r) = q ^ α`, `p` and `r ^ (q ^ (α - β)) - 1` are
coprime in `ℤ`. -/
theorem isCoprime_pow_prime_pow_sub_sub_one {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    IsCoprime (p : ℤ) ((↑(r ^ (q ^ (α - β))) : ℤ) - 1) :=
  isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hβ (mulOrderMod_pow_prime_pow_sub hq hβα ho)

/-- For `β ≤ α` and `o_p(r) = q ^ α`, `(r ^ (q ^ (α - β))) ^ (q ^ (α + β)) ≡ 1 [MOD p]`. -/
theorem pow_prime_pow_sub_pow_add_modEq_one {p q α β r : ℕ} (hβα : β ≤ α)
    (ho : mulOrderMod p r = q ^ α) :
    (r ^ (q ^ (α - β))) ^ (q ^ (α + β)) ≡ 1 [MOD p] := by
  rw [← pow_mul, ← pow_add, show α - β + (α + β) = 2 * α by omega]
  exact pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho

/-- For `q` prime, `0 < β ≤ α`, and `o_p(r) = q ^ α`, every prime divisor of `q ^ (α + β)` divides
`o_p(r ^ (q ^ (α - β)))`. -/
theorem dvd_mulOrderMod_pow_prime_pow_sub_of_prime_dvd {p q α β r s : ℕ} (hq : q.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) (hs : s.Prime)
    (hdvd : s ∣ q ^ (α + β)) :
    s ∣ mulOrderMod p (r ^ (q ^ (α - β))) := by
  have hsq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp (hs.dvd_of_dvd_pow hdvd)
  rw [hsq, mulOrderMod_pow_prime_pow_sub hq hβα ho]; exact dvd_pow_self q hβ.ne'

/-- For `q` prime, `0 < β ≤ α`, and `o_p(r) = q ^ α`, if `2 ∣ q ^ (α + β)`, then `2` divides
`o_p(r ^ (q ^ (α - β)))`. -/
theorem two_dvd_mulOrderMod_pow_prime_pow_sub {p q α β r : ℕ} (hq : q.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) (h2 : 2 ∣ q ^ (α + β)) :
    2 ∣ mulOrderMod p (r ^ (q ^ (α - β))) :=
  dvd_mulOrderMod_pow_prime_pow_sub_of_prime_dvd hq hβ hβα ho Nat.prime_two h2

/-- Combined ZM-triple properties for the intermediate triple
`(p, q ^ (α + β), r ^ (q ^ (α - β)))` when `p, q` are prime, `0 < β ≤ α`, `0 < r`, and
`o_p(r) = q ^ α`. -/
theorem zmTriple_pow_prime_pow_sub {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) (hr : 0 < r) (ho : mulOrderMod p r = q ^ α) :
    0 < r ^ (q ^ (α - β)) ∧
      mulOrderMod p (r ^ (q ^ (α - β))) = q ^ β ∧
      p.Coprime (q ^ (α + β)) ∧
      IsCoprime (p : ℤ) ((↑(r ^ (q ^ (α - β))) : ℤ) - 1) ∧
      (r ^ (q ^ (α - β))) ^ (q ^ (α + β)) ≡ 1 [MOD p] ∧
      (2 ∣ q ^ (α + β) → 2 ∣ mulOrderMod p (r ^ (q ^ (α - β)))) :=
  ⟨pow_pos hr _,
    mulOrderMod_pow_prime_pow_sub hq hβα ho,
    coprime_pow_of_mulOrderMod_eq_prime_pow hp hq (lt_of_lt_of_le hβ hβα) ho (α + β),
    isCoprime_pow_prime_pow_sub_sub_one hp hq hβ hβα ho,
    pow_prime_pow_sub_pow_add_modEq_one hβα ho,
    two_dvd_mulOrderMod_pow_prime_pow_sub hq hβ hβα ho⟩

/-- Order formula `|ZM(p, q ^ (2 * α), r)| = p * q ^ (2 * α)` when `q` is prime and
`o_p(r) = q ^ α`. -/
theorem natCard_prime_pow_two_mul {p q α r : ℕ} (hq : q.Prime) (ho : mulOrderMod p r = q ^ α) :
    Nat.card (ZMGroup p (q ^ (2 * α)) r) = p * q ^ (2 * α) :=
  natCard p (q ^ (2 * α)) r (pow_pos hq.pos _)
    (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho)

/-- Finiteness of `ZMGroup p (q ^ (2 * α)) r` when `p, q` are prime and `o_p(r) = q ^ α`. -/
theorem finite_prime_pow_two_mul {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ho : mulOrderMod p r = q ^ α) : Finite (ZMGroup p (q ^ (2 * α)) r) :=
  finite hp.pos (pow_pos hq.pos _) (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho)

/-- `ZMGroup p (q ^ (2 * α)) r` is a Z-group whenever `p, q` are prime, `0 < α`, and
`o_p(r) = q ^ α`. -/
theorem isZGroup_prime_pow_two_mul {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime) (hα : 0 < α)
    (ho : mulOrderMod p r = q ^ α) : IsZGroup (ZMGroup p (q ^ (2 * α)) r) :=
  isZGroup hp.pos (pow_pos hq.pos _)
    (coprime_pow_two_mul_of_mulOrderMod_eq_prime_pow hp hq hα ho)
    (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho)

/-- Center cardinality `|Z(ZM(p, q ^ (2 * α), r))| = q ^ α` when `p, q` are prime, `0 < α`, and
`o_p(r) = q ^ α`. -/
theorem natCard_center_prime_pow_two_mul {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) :
    Nat.card ↥(Subgroup.center (ZMGroup p (q ^ (2 * α)) r)) = q ^ α := by
  rw [natCard_center hp.pos (pow_pos hq.pos _)
      (isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho)
      (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho),
    ho, two_mul, pow_add, Nat.mul_div_cancel _ (pow_pos hq.pos α)]

/-- Pairwise coprimality of `Nat.card (ZMGroup (p i) (q i ^ (2 * α i)) (r i))` across `Fin k` when
`p` is injective, `q` is pairwise distinct, `p i` and `q i` are primes with `p i ≠ q j`, and
`o_{p i}(r i) = q i ^ α i`. -/
theorem pairwise_coprime_natCard_prime_pow_two_mul
    {k : ℕ} {p q α r : Fin k → ℕ}
    (hp_inj : Function.Injective p) (hq_ne : Pairwise fun i j ↦ q i ≠ q j)
    (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime) (hpq : ∀ i j, p i ≠ q j)
    (ho : ∀ i, mulOrderMod (p i) (r i) = q i ^ α i) :
    Pairwise fun i j ↦
      Nat.Coprime (Nat.card (ZMGroup (p i) (q i ^ (2 * α i)) (r i)))
        (Nat.card (ZMGroup (p j) (q j ^ (2 * α j)) (r j))) := by
  intro i j hij
  rw [natCard_prime_pow_two_mul (hq i) (ho i), natCard_prime_pow_two_mul (hq j) (ho j)]
  have hpp : (p i).Coprime (p j) := (Nat.coprime_primes (hp i) (hp j)).mpr (hp_inj.ne hij)
  have hpqj : (p i).Coprime (q j ^ (2 * α j)) :=
    ((Nat.coprime_primes (hp i) (hq j)).mpr (hpq i j)).pow_right _
  have hqipj : (q i ^ (2 * α i)).Coprime (p j) :=
    ((Nat.coprime_primes (hq i) (hp j)).mpr (hpq j i).symm).pow_left _
  have hqq : (q i ^ (2 * α i)).Coprime (q j ^ (2 * α j)) :=
    (((Nat.coprime_primes (hq i) (hq j)).mpr (hq_ne hij)).pow_left _).pow_right _
  exact (hpp.mul_right hpqj).mul_left (hqipj.mul_right hqq)

/-! ### 3. Characteristic Intermediate Subgroups and the `ZMGroup 3 4 2` Witness -/

/-- The subgroup $\langle a, b^{q^{\alpha - \beta}} \rangle$ of `ZMGroup p (q ^ (2 * α)) r`. -/
@[expose] def primePowSubgroup (p q α β r : ℕ) : Subgroup (ZMGroup p (q ^ (2 * α)) r) :=
  Subgroup.closure {a p (q ^ (2 * α)) r, b p (q ^ (2 * α)) r ^ (q ^ (α - β))}

/-- Definitional equality for `ZMGroup.primePowSubgroup`. -/
theorem primePowSubgroup_def (p q α β r : ℕ) :
    primePowSubgroup p q α β r =
      Subgroup.closure {a p (q ^ (2 * α)) r, b p (q ^ (2 * α)) r ^ (q ^ (α - β))} := rfl

/-- The normal-base generator `a` belongs to `ZMGroup.primePowSubgroup p q α β r`. -/
@[simp]
theorem a_mem_primePowSubgroup (p q α β r : ℕ) :
    a p (q ^ (2 * α)) r ∈ primePowSubgroup p q α β r :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- The power `b ^ (q ^ (α - β))` belongs to `ZMGroup.primePowSubgroup p q α β r`. -/
@[simp]
theorem b_pow_mem_primePowSubgroup (p q α β r : ℕ) :
    b p (q ^ (2 * α)) r ^ (q ^ (α - β)) ∈ primePowSubgroup p q α β r :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Normality of `ZMGroup.primePowSubgroup p q α β r` inside `ZMGroup p (q ^ (2 * α)) r` for any
prime `q`. -/
theorem normal_primePowSubgroup (p : ℕ) {q : ℕ} (hq : q.Prime) (α β r : ℕ) :
    (primePowSubgroup p q α β r).Normal := by
  let n : ℕ := q ^ (2 * α)
  let S : Subgroup (ZMGroup p n r) := primePowSubgroup p q α β r
  have hn : 0 < n := pow_pos hq.pos (2 * α)
  have hnormA : (Subgroup.zpowers (a p n r)).Normal := normal_zpowers_a hn
  have hA_le : Subgroup.zpowers (a p n r) ≤ S :=
    Subgroup.zpowers_le.mpr (a_mem_primePowSubgroup p q α β r)
  let M : Subgroup (ZMGroup p n r) :=
    { carrier := {g | (∀ x ∈ S, g * x * g⁻¹ ∈ S) ∧ (∀ x ∈ S, g⁻¹ * x * g ∈ S)}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun hg₁ hg₂ ↦ ⟨fun x hx ↦ by simpa [mul_assoc] using hg₁.1 _ (hg₂.1 x hx),
        fun x hx ↦ by simpa [mul_assoc] using hg₂.2 _ (hg₁.2 x hx)⟩
      inv_mem' := fun hg ↦ ⟨fun x hx ↦ by rw [inv_inv]; exact hg.2 x hx,
        fun x hx ↦ by rw [inv_inv]; exact hg.1 x hx⟩ }
  have haM : a p n r ∈ M := by
    have haS : a p n r ∈ S := a_mem_primePowSubgroup p q α β r
    exact ⟨fun _ hx ↦ S.mul_mem (S.mul_mem haS hx) (S.inv_mem haS),
      fun _ hx ↦ S.mul_mem (S.mul_mem (S.inv_mem haS) hx) haS⟩
  have hbM : b p n r ∈ M := by
    have hconjB : S ≤ S.comap (MulAut.conj (b p n r)).toMonoidHom := by
      rw [show S = primePowSubgroup p q α β r from rfl, primePowSubgroup_def, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact hA_le (hnormA.conj_mem (a p n r) (Subgroup.mem_zpowers _) (b p n r))
      · change b p n r * b p n r ^ (q ^ (α - β)) * (b p n r)⁻¹ ∈ S
        rw [← pow_succ', pow_succ, mul_inv_cancel_right]
        exact b_pow_mem_primePowSubgroup p q α β r
    have hconjBinv : S ≤ S.comap (MulAut.conj (b p n r)⁻¹).toMonoidHom := by
      rw [show S = primePowSubgroup p q α β r from rfl, primePowSubgroup_def, Subgroup.closure_le]
      rintro x (rfl | rfl)
      · change (b p n r)⁻¹ * a p n r * (b p n r)⁻¹⁻¹ ∈ S
        rw [inv_inv, b_inv_mul_a_mul_b]
        exact S.pow_mem (a_mem_primePowSubgroup p q α β r) r
      · change (b p n r)⁻¹ * b p n r ^ (q ^ (α - β)) * (b p n r)⁻¹⁻¹ ∈ S
        rw [inv_inv, mul_assoc, ← pow_succ, pow_succ', inv_mul_cancel_left]
        exact b_pow_mem_primePowSubgroup p q α β r
    refine ⟨fun _ hx ↦ hconjB hx, fun _ hx ↦ ?_⟩
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
      hconjBinv hx
  have htop : (⊤ : Subgroup (ZMGroup p n r)) ≤ M := by
    rw [← closure_a_b, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact haM
    · exact hbM
  exact ⟨fun x hx g ↦ (htop (Subgroup.mem_top g)).1 x hx⟩

/-- Every `ZMGroup.primePowSubgroup p q α β r` is characteristic in `ZMGroup p (q ^ (2 * α)) r`
when `p, q` are prime, `0 < α`, and `o_p(r) = q ^ α`. -/
theorem characteristic_primePowSubgroup {p q α : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (β : ℕ) {r : ℕ} (ho : mulOrderMod p r = q ^ α) :
    (primePowSubgroup p q α β r).Characteristic := by
  have : Finite (ZMGroup p (q ^ (2 * α)) r) := finite_prime_pow_two_mul hp hq ho
  have : IsZGroup (ZMGroup p (q ^ (2 * α)) r) := isZGroup_prime_pow_two_mul hp hq hα ho
  have : (primePowSubgroup p q α β r).Normal := normal_primePowSubgroup p hq α β r
  exact IsZGroup.characteristic_of_normal (primePowSubgroup p q α β r)

private def primePowSubgroupEmbed {p q α β r : ℕ} (hβα : β ≤ α) :
    ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β))) →* ZMGroup p (q ^ (2 * α)) r :=
  lift p (q ^ (α + β)) (r ^ (q ^ (α - β)))
    (a p (q ^ (2 * α)) r)
    (b p (q ^ (2 * α)) r ^ (q ^ (α - β)))
    (a_pow_m p (q ^ (2 * α)) r)
    (by
      rw [← pow_mul, ← pow_add, show α - β + (α + β) = 2 * α by omega]
      exact b_pow_n p (q ^ (2 * α)) r)
    (b_pow_inv_mul_a_mul_b_pow p (q ^ (2 * α)) r (q ^ (α - β)))

private lemma range_primePowSubgroupEmbed {p q α β r : ℕ} (hβα : β ≤ α) :
    (primePowSubgroupEmbed (p := p) (q := q) (r := r) hβα).range =
      primePowSubgroup p q α β r := by
  let φ := primePowSubgroupEmbed (p := p) (q := q) (r := r) hβα
  have hcomap : (⊤ : Subgroup (ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β))))) ≤
      (primePowSubgroup p q α β r).comap φ := by
    rw [← closure_a_b, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · simp [φ, primePowSubgroupEmbed]
    · simp [φ, primePowSubgroupEmbed]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    exact hcomap (Subgroup.mem_top g)
  · rw [primePowSubgroup_def, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨a p (q ^ (α + β)) (r ^ (q ^ (α - β))), by simp [primePowSubgroupEmbed]⟩
    · exact ⟨b p (q ^ (α + β)) (r ^ (q ^ (α - β))), by simp [primePowSubgroupEmbed]⟩

private lemma injective_primePowSubgroupEmbed {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Function.Injective (primePowSubgroupEmbed (p := p) (q := q) (r := r) hβα) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hn_sub : 0 < q ^ (α + β) := pow_pos hq.pos (α + β)
  have hrn_sub := pow_prime_pow_sub_pow_add_modEq_one hβα ho
  obtain ⟨⟨u, v⟩, ⟨hu, hv, hg_eq⟩, -⟩ := existsUnique_b_pow_mul_a_pow hp.pos hn_sub hrn_sub g
  dsimp only at hu hv hg_eq
  rw [hg_eq] at hg ⊢
  simp only [primePowSubgroupEmbed, map_mul, map_pow, lift_a, lift_b, ← pow_mul] at hg
  have hn_top : 0 < q ^ (2 * α) := pow_pos hq.pos (2 * α)
  have hrn_top := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have hg' : b p (q ^ (2 * α)) r ^ (q ^ (α - β) * u) * a p (q ^ (2 * α)) r ^ v =
      b p (q ^ (2 * α)) r ^ 0 * a p (q ^ (2 * α)) r ^ 0 := by simpa using hg
  obtain ⟨hmu, hmv⟩ := (b_pow_mul_a_pow_eq_iff hn_top hrn_top).mp hg'
  have hv0 : v = 0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hmv) hv
  have hdvd_mul : q ^ (α - β) * q ^ (α + β) ∣ q ^ (α - β) * u := by
    rw [← pow_add, show α - β + (α + β) = 2 * α by omega]
    exact Nat.dvd_of_mod_eq_zero hmu
  have hu_dvd : q ^ (α + β) ∣ u :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos (α - β))).mp hdvd_mul
  have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd hu
  rw [Subgroup.mem_bot, hu0, hv0, pow_zero, pow_zero, mul_one]

/-- Explicit group isomorphism identifying `↥(ZMGroup.primePowSubgroup p q α β r)` with
`ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β)))` when `p, q` are prime, `β ≤ α`, and
`o_p(r) = q ^ α`. -/
noncomputable def primePowSubgroupMulEquiv {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    ↥(primePowSubgroup p q α β r) ≃* ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β))) :=
  ((MulEquiv.ofBijective (primePowSubgroupEmbed (p := p) (q := q) (r := r) hβα).rangeRestrict
      ⟨fun _ _ hxy ↦
        injective_primePowSubgroupEmbed hp hq hβα ho (congrArg Subtype.val hxy),
        (primePowSubgroupEmbed hβα).rangeRestrict_surjective⟩).trans
    (MulEquiv.subgroupCongr (range_primePowSubgroupEmbed hβα))).symm

/-- Evaluation of `(ZMGroup.primePowSubgroupMulEquiv hp hq hβα ho).symm` on `a`. -/
@[simp, grind =]
theorem coe_primePowSubgroupMulEquiv_symm_a {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    ((primePowSubgroupMulEquiv hp hq hβα ho).symm
        (a p (q ^ (α + β)) (r ^ (q ^ (α - β)))) : ZMGroup p (q ^ (2 * α)) r) =
      a p (q ^ (2 * α)) r := by
  change primePowSubgroupEmbed hβα (a p (q ^ (α + β)) (r ^ (q ^ (α - β)))) = a p (q ^ (2 * α)) r
  rw [primePowSubgroupEmbed, lift_a]

/-- Evaluation of `(ZMGroup.primePowSubgroupMulEquiv hp hq hβα ho).symm` on `b`. -/
@[simp, grind =]
theorem coe_primePowSubgroupMulEquiv_symm_b {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    ((primePowSubgroupMulEquiv hp hq hβα ho).symm
        (b p (q ^ (α + β)) (r ^ (q ^ (α - β)))) : ZMGroup p (q ^ (2 * α)) r) =
      b p (q ^ (2 * α)) r ^ (q ^ (α - β)) := by
  change primePowSubgroupEmbed hβα (b p (q ^ (α + β)) (r ^ (q ^ (α - β)))) =
    b p (q ^ (2 * α)) r ^ (q ^ (α - β))
  rw [primePowSubgroupEmbed, lift_b]

/-- Evaluation of `ZMGroup.primePowSubgroupMulEquiv` on the base generator `a`. -/
@[simp, grind =]
theorem primePowSubgroupMulEquiv_a {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    primePowSubgroupMulEquiv hp hq hβα ho
        ⟨a p (q ^ (2 * α)) r, a_mem_primePowSubgroup p q α β r⟩ =
      a p (q ^ (α + β)) (r ^ (q ^ (α - β))) := by
  apply (primePowSubgroupMulEquiv hp hq hβα ho).symm.injective; ext; simp

/-- Evaluation of `ZMGroup.primePowSubgroupMulEquiv` on `b ^ (q ^ (α - β))`. -/
@[simp, grind =]
theorem primePowSubgroupMulEquiv_b_pow {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    primePowSubgroupMulEquiv hp hq hβα ho
        ⟨b p (q ^ (2 * α)) r ^ (q ^ (α - β)), b_pow_mem_primePowSubgroup p q α β r⟩ =
      b p (q ^ (α + β)) (r ^ (q ^ (α - β))) := by
  apply (primePowSubgroupMulEquiv hp hq hβα ho).symm.injective; ext; simp

/-- Cardinality `|S_β| = p * q ^ (α + β)` of `ZMGroup.primePowSubgroup p q α β r` when `p, q` are
prime, `β ≤ α`, and `o_p(r) = q ^ α`. -/
theorem natCard_primePowSubgroup {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Nat.card ↥(primePowSubgroup p q α β r) = p * q ^ (α + β) := by
  rw [Nat.card_congr (primePowSubgroupMulEquiv hp hq hβα ho).toEquiv,
    natCard p (q ^ (α + β)) (r ^ (q ^ (α - β))) (pow_pos hq.pos _)
      (pow_prime_pow_sub_pow_add_modEq_one hβα ho)]

/-- Intended-domain verification on `(p, q, α, r) = (3, 2, 1, 2)`: `o_3(2) = 2 ^ 1`. -/
theorem mulOrderMod_three_two : mulOrderMod 3 2 = 2 ^ 1 := by
  rw [mulOrderMod_def, pow_one]
  refine (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by decide, fun k hk_lt hk_pos ↦ ?_⟩
  interval_cases k
  decide

/-- In `ZMGroup 3 4 2`, `b 3 4 2 ^ 2` is the unique non-identity element `g` satisfying
`g ^ 2 = 1`. -/
theorem eq_b_sq_of_sq_eq_one_three_four_two {g : ZMGroup 3 4 2} (hsq : g ^ 2 = 1) (hg : g ≠ 1) :
    g = b 3 4 2 ^ 2 := by
  have hm : 0 < 3 := by decide
  have hn : 0 < 4 := by decide
  have hrn : 2 ^ 4 ≡ 1 [MOD 3] := by decide
  obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn g
  have hsq' : b 3 4 2 ^ (u + u) * a 3 4 2 ^ (v * 2 ^ u + v) = b 3 4 2 ^ 0 * a 3 4 2 ^ 0 := by
    simpa [sq, b_pow_mul_a_pow_mul] using hsq
  have hmod_sq := (b_pow_mul_a_pow_eq_iff hn hrn).mp hsq'
  have hne1 : ¬ (u ≡ 0 [MOD 4] ∧ v ≡ 0 [MOD 3]) := fun h0 ↦
    hg (by simpa using (b_pow_mul_a_pow_eq_iff hn hrn).mpr h0)
  have huv : u = 2 ∧ v = 0 := by
    interval_cases u <;> interval_cases v <;>
      simp_all [Nat.ModEq]
  rw [huv.1, huv.2, pow_zero, mul_one]

/-- `ZMGroup 3 4 2` contains no subgroup isomorphic to `ZMGroup 3 2 2` (witnessing that at `β = 0`
for `(p, q, α, r) = (3, 2, 1, 2)`, `ZMGroup p (q ^ (2 * α)) r` has no subgroup of type
`ZMGroup p (q ^ (α + 0)) r`). -/
theorem not_exists_subgroup_three_four_two_mulEquiv_three_two_two :
    ¬ ∃ S : Subgroup (ZMGroup 3 4 2), Nonempty (S ≃* ZMGroup 3 2 2) := by
  rintro ⟨S, ⟨e⟩⟩
  let f : ZMGroup 3 2 2 →* ZMGroup 3 4 2 := S.subtype.comp e.symm.toMonoidHom
  have hf_inj : Function.Injective f := S.subtype_injective.comp e.symm.injective
  have hn : 0 < 2 := by decide
  have hrn : 2 ^ 2 ≡ 1 [MOD 3] := by decide
  let x : ZMGroup 3 2 2 := b 3 2 2 ^ 1 * a 3 2 2 ^ 0
  let y : ZMGroup 3 2 2 := b 3 2 2 ^ 1 * a 3 2 2 ^ 1
  have hx_sq : x ^ 2 = 1 := by
    rw [sq, b_pow_mul_a_pow_mul,
      (b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 1 + 1) (v₁ := 0 * 2 ^ 1 + 0) (u₂ := 0) (v₂ := 0)).mpr
        ⟨by decide, by decide⟩,
      pow_zero, pow_zero, mul_one]
  have hy_sq : y ^ 2 = 1 := by
    rw [sq, b_pow_mul_a_pow_mul,
      (b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 1 + 1) (v₁ := 1 * 2 ^ 1 + 1) (u₂ := 0) (v₂ := 0)).mpr
        ⟨by decide, by decide⟩,
      pow_zero, pow_zero, mul_one]
  have hx_ne1 : x ≠ 1 := fun h ↦ by
    have h1 : b 3 2 2 ^ 1 * a 3 2 2 ^ 0 = b 3 2 2 ^ 0 * a 3 2 2 ^ 0 := by simpa [x] using h
    exact absurd ((b_pow_mul_a_pow_eq_iff hn hrn).mp h1).1 (by decide)
  have hy_ne1 : y ≠ 1 := fun h ↦ by
    have h1 : b 3 2 2 ^ 1 * a 3 2 2 ^ 1 = b 3 2 2 ^ 0 * a 3 2 2 ^ 0 := by simpa [y] using h
    exact absurd ((b_pow_mul_a_pow_eq_iff hn hrn).mp h1).1 (by decide)
  have hxy : x ≠ y := fun h ↦ by
    exact absurd ((b_pow_mul_a_pow_eq_iff hn hrn).mp h).2 (by decide)
  have hfx : f x = b 3 4 2 ^ 2 :=
    eq_b_sq_of_sq_eq_one_three_four_two (by rw [← map_pow, hx_sq, map_one])
      (fun h1 ↦ hx_ne1 (hf_inj (h1.trans (map_one f).symm)))
  have hfy : f y = b 3 4 2 ^ 2 :=
    eq_b_sq_of_sq_eq_one_three_four_two (by rw [← map_pow, hy_sq, map_one])
      (fun h1 ↦ hy_ne1 (hf_inj (h1.trans (map_one f).symm)))
  exact hxy (hf_inj (hfx.trans hfy.symm))

/-! ### 4. Subgroup Absolute-Center Cyclicity and Divisibility Bound -/

private lemma commute_a_iff_prime_pow_dvd {p q α r : ℕ} (hq : q.Prime)
    (ho : mulOrderMod p r = q ^ α) (u v : ℕ) :
    let n := q ^ (2 * α)
    (b p n r ^ u * a p n r ^ v) * a p n r = a p n r * (b p n r ^ u * a p n r ^ v) ↔ q ^ α ∣ u := by
  intro n
  have hn : 0 < n := pow_pos hq.pos (2 * α)
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have hlhs : (b p n r ^ u * a p n r ^ v) * a p n r = b p n r ^ u * a p n r ^ (v + 1) := by
    rw [mul_assoc, ← pow_succ]
  have hrhs : a p n r * (b p n r ^ u * a p n r ^ v) = b p n r ^ u * a p n r ^ (r ^ u + v) := by
    simpa using b_pow_mul_a_pow_mul p n r 0 1 u v
  have hcancel : (1 + v ≡ r ^ u + v [MOD p]) ↔ (r ^ u ≡ 1 [MOD p]) :=
    ⟨fun h ↦ (Nat.ModEq.add_right_cancel' v h).symm, fun h ↦ h.symm.add_right v⟩
  rw [hlhs, hrhs, b_pow_mul_a_pow_eq_iff hn hrn, and_iff_right (Nat.ModEq.refl u),
    add_comm v 1, hcancel, ← mulOrderMod_dvd_iff_modEq_one, ho]

private lemma b_pow_mem_center_of_prime_pow_dvd {p q α r u : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) (hu : q ^ α ∣ u) :
    b p (q ^ (2 * α)) r ^ u ∈ Subgroup.center (ZMGroup p (q ^ (2 * α)) r) := by
  obtain ⟨k, rfl⟩ := hu
  rw [center_eq_zpowers_b_pow hp.pos (pow_pos hq.pos (2 * α))
      (isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho)
      (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho),
    ho, pow_mul (b p (q ^ (2 * α)) r) (q ^ α) k]
  exact (Subgroup.zpowers (b p (q ^ (2 * α)) r ^ (q ^ α))).pow_mem (Subgroup.mem_zpowers _) k

private lemma a_mem_subgroup_of_commutator_ne_bot {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    {T : Subgroup (ZMGroup p (q ^ (2 * α)) r)} (hcomm : commutator T ≠ ⊥) :
    a p (q ^ (2 * α)) r ∈ T := by
  let n : ℕ := q ^ (2 * α)
  let H := ZMGroup p n r
  have : Finite H := finite_prime_pow_two_mul hp hq ho
  have hn : 0 < n := pow_pos hq.pos (2 * α)
  have hmr := isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  let K : Subgroup H := (commutator T).map T.subtype
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    apply hcomm
    rw [eq_bot_iff]
    intro x hx
    have hxK : (x : H) ∈ K := ⟨x, hx, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hxK
    exact Subtype.ext hxK
  have hK_le : K ≤ Subgroup.zpowers (a p n r) := by
    dsimp only [K]
    rw [← commutator_eq_zpowers_a hn hmr hrn, Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_mono le_top le_top
  let K' : Subgroup ↥(Subgroup.zpowers (a p n r)) := K.subgroupOf (Subgroup.zpowers (a p n r))
  have hcardA : Nat.card ↥(Subgroup.zpowers (a p n r)) = p := natCard_zpowers_a hp.pos hn hrn
  have hdvd : Nat.card ↥K' ∣ Nat.card ↥(Subgroup.zpowers (a p n r)) :=
    Subgroup.card_subgroup_dvd_card K'
  rw [hcardA] at hdvd
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · have hK_card : Nat.card ↥K = 1 := by
      rwa [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_le).toEquiv]
    exact absurd (Subgroup.card_eq_one.mp hK_card) hK_ne_bot
  · have hK'_top : K' = ⊤ := Subgroup.eq_top_of_card_eq K' (hp_eq.trans hcardA.symm)
    have haK : a p n r ∈ K :=
      (SetLike.ext_iff.mp hK'_top ⟨a p n r, Subgroup.mem_zpowers _⟩).mpr (Subgroup.mem_top _)
    rcases Subgroup.mem_map.mp haK with ⟨x, -, hx⟩
    exact hx ▸ x.2

private lemma exists_not_commute_a_of_commutator_ne_bot {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    {T : Subgroup (ZMGroup p (q ^ (2 * α)) r)} (hcomm : commutator T ≠ ⊥) :
    ∃ t ∈ T, t * a p (q ^ (2 * α)) r ≠ a p (q ^ (2 * α)) r * t := by
  by_contra! hall
  let n : ℕ := q ^ (2 * α)
  have hn : 0 < n := pow_pos hq.pos (2 * α)
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have hmul_comm : ∀ x y : T, x * y = y * x := by
    intro x y
    apply Subtype.ext
    change x.1 * y.1 = y.1 * x.1
    obtain ⟨⟨u₁, v₁⟩, ⟨-, -, hx_eq⟩, -⟩ := existsUnique_b_pow_mul_a_pow hp.pos hn hrn x.1
    obtain ⟨⟨u₂, v₂⟩, ⟨-, -, hy_eq⟩, -⟩ := existsUnique_b_pow_mul_a_pow hp.pos hn hrn y.1
    dsimp only at hx_eq hy_eq
    have hcomm₁ : (b p n r ^ u₁ * a p n r ^ v₁) * a p n r =
        a p n r * (b p n r ^ u₁ * a p n r ^ v₁) := by rw [← hx_eq]; exact hall x.1 x.2
    have hcomm₂ : (b p n r ^ u₂ * a p n r ^ v₂) * a p n r =
        a p n r * (b p n r ^ u₂ * a p n r ^ v₂) := by rw [← hy_eq]; exact hall y.1 y.2
    have hz₁ := b_pow_mem_center_of_prime_pow_dvd hp hq hα ho
      ((commute_a_iff_prime_pow_dvd hq ho u₁ v₁).mp hcomm₁)
    have hz₂ := b_pow_mem_center_of_prime_pow_dvd hp hq hα ho
      ((commute_a_iff_prime_pow_dvd hq ho u₂ v₂).mp hcomm₂)
    have hc₁ : ∀ g, b p n r ^ u₁ * g = g * b p n r ^ u₁ := fun g ↦
      (Subgroup.mem_center_iff.mp hz₁ g).symm
    have hc₂ : ∀ g, b p n r ^ u₂ * g = g * b p n r ^ u₂ := fun g ↦
      (Subgroup.mem_center_iff.mp hz₂ g).symm
    have ha_comm : a p n r ^ v₁ * a p n r ^ v₂ = a p n r ^ v₂ * a p n r ^ v₁ := by
      rw [← pow_add, ← pow_add, add_comm]
    calc x.1 * y.1
        = b p n r ^ u₁ * (a p n r ^ v₁ * (b p n r ^ u₂ * a p n r ^ v₂)) := by
            rw [hx_eq, hy_eq, mul_assoc]
      _ = b p n r ^ u₁ * (b p n r ^ u₂ * (a p n r ^ v₁ * a p n r ^ v₂)) := by
            rw [← mul_assoc (a p n r ^ v₁), ← hc₂ (a p n r ^ v₁), mul_assoc]
      _ = b p n r ^ u₂ * (b p n r ^ u₁ * (a p n r ^ v₂ * a p n r ^ v₁)) := by
            rw [← mul_assoc (b p n r ^ u₁), hc₁ (b p n r ^ u₂), mul_assoc, ha_comm]
      _ = y.1 * x.1 := by
            rw [← mul_assoc (b p n r ^ u₁), hc₁ (a p n r ^ v₂), mul_assoc,
              ← mul_assoc (b p n r ^ u₂), ← hy_eq, ← hx_eq]
  have hbot : commutator T = ⊥ := by
    rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
    rintro x - y -
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hmul_comm x y
  exact hcomm hbot

/-- For every subgroup `T ≤ ZMGroup p (q ^ (2 * α)) r` (`p, q` prime, `0 < α`, `o_p(r) = q ^ α`),
the absolute center `Subgroup.absoluteCenter T` is cyclic. -/
theorem isCyclic_absoluteCenter_subgroup {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    (T : Subgroup (ZMGroup p (q ^ (2 * α)) r)) :
    IsCyclic ↥(Subgroup.absoluteCenter T) := by
  have : Finite (ZMGroup p (q ^ (2 * α)) r) := finite_prime_pow_two_mul hp hq ho
  have : IsZGroup (ZMGroup p (q ^ (2 * α)) r) := isZGroup_prime_pow_two_mul hp hq hα ho
  infer_instance

/-- For any non-abelian subgroup `T ≤ ZMGroup p (q ^ (2 * α)) r` (`commutator T ≠ ⊥`, with `p, q`
prime, `0 < α`, and `o_p(r) = q ^ α`), the center `Z(T)` embeds into
`Z(ZMGroup p (q ^ (2 * α)) r)`. -/
theorem map_center_subgroup_le_center_of_commutator_ne_bot {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    {T : Subgroup (ZMGroup p (q ^ (2 * α)) r)} (hcomm : commutator T ≠ ⊥) :
    (Subgroup.center T).map T.subtype ≤ Subgroup.center (ZMGroup p (q ^ (2 * α)) r) := by
  let n : ℕ := q ^ (2 * α)
  have hn : 0 < n := pow_pos hq.pos (2 * α)
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have haT : a p n r ∈ T := a_mem_subgroup_of_commutator_ne_bot hp hq hα ho hcomm
  obtain ⟨t, htT, ht_ncomm⟩ := exists_not_commute_a_of_commutator_ne_bot hp hq hα ho hcomm
  obtain ⟨⟨w, c⟩, ⟨-, -, ht_eq⟩, -⟩ := existsUnique_b_pow_mul_a_pow hp.pos hn hrn t
  dsimp only at ht_eq
  have hrw_ne1 : ¬ (r ^ w ≡ 1 [MOD p]) := by
    rw [← mulOrderMod_dvd_iff_modEq_one, ho]
    intro hdvd
    exact ht_ncomm (ht_eq ▸ (commute_a_iff_prime_pow_dvd hq ho w c).mpr hdvd)
  rintro z ⟨x, hx, rfl⟩
  have hz_comm : ∀ y ∈ T, y * x.1 = x.1 * y := fun y hy ↦
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨y, hy⟩)
  obtain ⟨⟨u, v⟩, ⟨-, hv, hx_eq⟩, -⟩ := existsUnique_b_pow_mul_a_pow hp.pos hn hrn x.1
  dsimp only at hv hx_eq
  have hu_dvd : q ^ α ∣ u := by
    refine (commute_a_iff_prime_pow_dvd hq ho u v).mp ?_
    rw [← hx_eq]
    exact (hz_comm (a p n r) haT).symm
  have hbu_cent : b p n r ^ u ∈ Subgroup.center (ZMGroup p n r) :=
    b_pow_mem_center_of_prime_pow_dvd hp hq hα ho hu_dvd
  have hbu_inv_cent : (b p n r ^ u)⁻¹ ∈ Subgroup.center (ZMGroup p n r) :=
    (Subgroup.center (ZMGroup p n r)).inv_mem hbu_cent
  have hav_eq : (b p n r ^ u)⁻¹ * x.1 = a p n r ^ v := by rw [hx_eq, inv_mul_cancel_left]
  have ht_av : t * a p n r ^ v = a p n r ^ v * t := by
    rw [← hav_eq, ← mul_assoc, Subgroup.mem_center_iff.mp hbu_inv_cent t,
      mul_assoc, hz_comm t htT, mul_assoc]
  have hlhs : t * a p n r ^ v = b p n r ^ w * a p n r ^ (c + v) := by
    rw [ht_eq, mul_assoc, ← pow_add]
  have hrhs : a p n r ^ v * t = b p n r ^ w * a p n r ^ (v * r ^ w + c) := by
    rw [ht_eq]
    simpa using b_pow_mul_a_pow_mul p n r 0 v w c
  rw [hlhs, hrhs] at ht_av
  have hmod_v : v + c ≡ v * r ^ w + c [MOD p] := by
    rw [add_comm v c]
    exact ((b_pow_mul_a_pow_eq_iff hn hrn).mp ht_av).2
  have hv_mod : v ≡ v * r ^ w [MOD p] := Nat.ModEq.add_right_cancel' c hmod_v
  have : Fact p.Prime := ⟨hp⟩
  have hzmod : (v : ZMod p) * ((r : ZMod p) ^ w - 1) = 0 := by
    have hcast : ((v : ℕ) : ZMod p) = ((v * r ^ w : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff v (v * r ^ w) p).mpr hv_mod
    rw [Nat.cast_mul, Nat.cast_pow] at hcast
    rw [mul_sub, mul_one, ← hcast, sub_self]
  have hrw_zmod_ne : (r : ZMod p) ^ w - 1 ≠ 0 := by
    rw [sub_ne_zero]
    intro h1
    apply hrw_ne1
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    exact h1
  have hv_zmod : (v : ZMod p) = 0 := (mul_eq_zero.mp hzmod).resolve_right hrw_zmod_ne
  have hv0 : v = 0 := by
    rw [← ZMod.val_natCast_of_lt hv, hv_zmod, ZMod.val_zero]
  change x.1 ∈ Subgroup.center (ZMGroup p n r)
  rw [hx_eq, hv0, pow_zero, mul_one]
  exact hbu_cent

/-- For any non-abelian subgroup `T ≤ ZMGroup p (q ^ (2 * α)) r` (`commutator T ≠ ⊥`, with `p, q`
prime, `0 < α`, and `o_p(r) = q ^ α`), `Nat.card ↥(Subgroup.center T)` divides `q ^ α`. -/
theorem natCard_center_subgroup_dvd_of_commutator_ne_bot {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    {T : Subgroup (ZMGroup p (q ^ (2 * α)) r)} (hcomm : commutator T ≠ ⊥) :
    Nat.card ↥(Subgroup.center T) ∣ q ^ α := by
  have hle := map_center_subgroup_le_center_of_commutator_ne_bot hp hq hα ho hcomm
  have hdvd : Nat.card ↥((Subgroup.center T).map T.subtype) ∣
      Nat.card ↥(Subgroup.center (ZMGroup p (q ^ (2 * α)) r)) := Subgroup.card_dvd_of_le hle
  rwa [← Nat.card_congr
      (Subgroup.equivMapOfInjective (Subgroup.center T) T.subtype T.subtype_injective).toEquiv,
    natCard_center_prime_pow_two_mul hp hq hα ho] at hdvd

/-- For every subgroup `T ≤ ZMGroup p (q ^ (2 * α)) r` (`p, q` prime, `0 < α`, `o_p(r) = q ^ α`),
`Nat.card ↥(Subgroup.absoluteCenter T)` divides `q ^ α`. -/
theorem natCard_absoluteCenter_subgroup_dvd {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    (T : Subgroup (ZMGroup p (q ^ (2 * α)) r)) :
    Nat.card ↥(Subgroup.absoluteCenter T) ∣ q ^ α := by
  have : Finite (ZMGroup p (q ^ (2 * α)) r) := finite_prime_pow_two_mul hp hq ho
  have : IsZGroup (ZMGroup p (q ^ (2 * α)) r) := isZGroup_prime_pow_two_mul hp hq hα ho
  by_cases hcomm : commutator T = ⊥
  · have hmul_comm : ∀ x y : T, x * y = y * x := fun x y ↦ by
      have hmem : ⁅x, y⁆ ∈ commutator T :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rwa [hcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
    let _ : CommGroup T := { (inferInstance : Group T) with mul_comm := hmul_comm }
    have : IsCyclic T := IsCyclic.of_exponent_eq_card (IsZGroup.exponent_eq_card T)
    have hdvd_gcd := IsCyclic.natCard_absoluteCenter_dvd_gcd_two (G := T)
    let c : ℕ := Nat.card ↥(Subgroup.absoluteCenter T)
    have hcT : c ∣ Nat.card T := hdvd_gcd.trans (Nat.gcd_dvd_left _ _)
    have hc2 : c ∣ 2 := hdvd_gcd.trans (Nat.gcd_dvd_right _ _)
    have hc_prod : c ∣ p * q ^ (2 * α) := by
      rw [← natCard_prime_pow_two_mul hq ho]; exact hcT.trans (Subgroup.card_subgroup_dvd_card T)
    have hodd : Odd p := odd_of_mulOrderMod_eq_prime_pow hp hq hα ho
    have hcp : c.Coprime p := (Nat.coprime_two_left.mpr hodd).coprime_dvd_left hc2
    have hc_q2 : c ∣ q ^ (2 * α) := hcp.dvd_of_dvd_mul_left hc_prod
    change c ∣ q ^ α
    rcases (Nat.dvd_prime Nat.prime_two).mp hc2 with hc1 | hc2_eq
    · rw [hc1]; exact one_dvd _
    · rw [hc2_eq] at hc_q2 ⊢
      exact (Nat.prime_two.dvd_of_dvd_pow hc_q2).trans (dvd_pow_self q hα.ne')
  · exact (Subgroup.card_dvd_of_le (Subgroup.absoluteCenter_le_center T)).trans
      (natCard_center_subgroup_dvd_of_commutator_ne_bot hp hq hα ho hcomm)

/-- For every subgroup `T ≤ ZMGroup p (q ^ (2 * α)) r` (`p, q` prime, `0 < α`, `o_p(r) = q ^ α`),
`Subgroup.absoluteCenter T` is isomorphic to a subgroup of `Multiplicative (ZMod (q ^ α))`. -/
theorem exists_subgroup_zmod_mulEquiv_absoluteCenter_subgroup {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α)
    (T : Subgroup (ZMGroup p (q ^ (2 * α)) r)) :
    ∃ G₁ : Subgroup (Multiplicative (ZMod (q ^ α))),
      Nonempty (↥(Subgroup.absoluteCenter T) ≃* ↥G₁) := by
  have : Finite (ZMGroup p (q ^ (2 * α)) r) := finite_prime_pow_two_mul hp hq ho
  have : IsCyclic ↥(Subgroup.absoluteCenter T) :=
    isCyclic_absoluteCenter_subgroup hp hq hα ho T
  have hqa_pos : 0 < q ^ α := pow_pos hq.pos α
  have : NeZero (q ^ α) := ⟨hqa_pos.ne'⟩
  let d : ℕ := Nat.card ↥(Subgroup.absoluteCenter T)
  have hd_dvd : d ∣ q ^ α := natCard_absoluteCenter_subgroup_dvd hp hq hα ho T
  let k : ℕ := q ^ α / d
  have hdk : d * k = q ^ α := Nat.mul_div_cancel' hd_dvd
  have hk_pos : 0 < k :=
    Nat.pos_of_ne_zero fun hk0 ↦ hqa_pos.ne' (by rw [← hdk, hk0, mul_zero])
  let g₀ : Multiplicative (ZMod (q ^ α)) := Multiplicative.ofAdd 1
  have hg₀_ord : orderOf g₀ = q ^ α := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  let G₁ : Subgroup (Multiplicative (ZMod (q ^ α))) := Subgroup.zpowers (g₀ ^ k)
  have hcard_G₁ : Nat.card ↥G₁ = d := by
    rw [Nat.card_zpowers,
      orderOf_pow_of_dvd hk_pos.ne' (by rw [hg₀_ord, ← hdk]; exact dvd_mul_left k d),
      hg₀_ord, ← hdk, Nat.mul_div_cancel _ hk_pos]
  exact ⟨G₁, ⟨mulEquivOfCyclicCardEq hcard_G₁.symm⟩⟩

end ZMGroup

end Papers.arxiv_2310_12372

end
