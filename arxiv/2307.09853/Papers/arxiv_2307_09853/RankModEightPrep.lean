module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.MaoThreeTerm
public import Papers.arxiv_2307_09853.ProductIdentities
public import Papers.arxiv_2307_09853.RankModEightSplit

/-!
# Bilateral Mod-16 Families, Shift Laws, and Mod-4 Splitting Helpers

Provides shared infrastructure for Lemma 3.3 (`\eqref{41}`–`\eqref{41010}`) and Theorem 3.1:

* `Xlam` and `qBracket` integer-$q$-power shift laws (`Xlam_neg_one`, `Xlam_self_sq_eq_zero`,
  `Xlam_mul_q_zpow`, `qBracket_mul_zpow`) and $q$-power avoidance helpers (`neg_one_ne_zpow`,
  `zpow_ne_zpow_of_not_dvd`).
* Unified quadratic-exponential bilateral family `bilatMod16SqFamily` and punctured `S_0` family
  `rankMod4NegS0Family`, with shift invariance (`bilatMod16SqFamily_shift`) and modulo-4 splits
  (`rankMod4Family_neg_mod4_split`, `rankMod4PlusFullFamily_mod4_split`).
* Bridges from `maoTermFamily`, `maoChan1Sum0Family`, `maoChan1ZeroFamily`, and `maoS2` into
  `bilatMod16SqFamily`, `bilatLinearMod16SqFamily`, and `oneSidedSqFamily`.

## Main declarations

* `Papers.arxiv_2307_09853.bilatMod16SqFamily`: bilateral sum
  $\sum_{n \in \mathbb{Z}} \mathrm{alt}^n q^{24n^2 + b_1 n + b_0} / (1 + s \cdot q^{16n+c})^2$.
* `Papers.arxiv_2307_09853.bilatLinearMod16SqFamily`: bilateral sum
  $\sum_{n \in \mathbb{Z}} q^{16n + c} / (1 + \mathrm{sgn} \cdot q^{16n+c})^2$.
* `Papers.arxiv_2307_09853.oneSidedSqFamily`: one-sided sum
  $\sum_{n=1}^\infty q^n / (1 - q^n)^2$.
* `Papers.arxiv_2307_09853.rankMod4NegS0Family`: punctured $n \equiv 0 \pmod 4$ family for
  `rankMod4Family (-1)`.

## Source correspondence

`main.tex`: preparation for Lemma 3.3 (`\eqref{41}`–`\eqref{41010}`,
lines 629–775) and `\eqref{plq}` (lines 820–844).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Nonvanishing and `Xlam` / `qBracket` Integer-Power Shift Laws -/

section ShiftLaws

/-- Exact `order` of an integer power `q ^ n` in `K⸨X⸩` when `q ≠ 0`. -/
theorem order_zpow_of_ne_zero {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (n : ℤ) :
    (q ^ n).order = n * q.order := by
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.order_pow, nsmul_eq_mul]
  | negSucc k =>
    have hinv : q ^ Int.negSucc k * q ^ (k + 1) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero (k + 1) hq0)]
    have hm := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul (zpow_ne_zero _ hq0) (pow_ne_zero _ hq0),
      HahnSeries.order_pow, HahnSeries.order_one, nsmul_eq_mul] at hm
    have h1 : (q ^ Int.negSucc k).order = -((k + 1 : ℕ) : ℤ) * q.order := by linarith
    rw [h1, Int.negSucc_eq]; push_cast; ring

/-- Sign-`±1` nonvanishing against `(q ^ m) ^ n` when `¬ (m : ℤ) ∣ k`. -/
theorem pm_zpow_ne_zpow_mod {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (hq : 0 < q.orderTop)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) {k : ℤ} {m : ℕ} (hnd : ¬ (m : ℤ) ∣ k) (n : ℤ) :
    s * q ^ k ≠ (q ^ m) ^ n := by
  intro h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs_ord : s.order = 0 := by rcases hs with rfl | rfl <;> simp [HahnSeries.order_neg]
  have hord := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul hs0 (zpow_ne_zero k hq0), hs_ord, zero_add,
    order_zpow_of_ne_zero hq0, ← zpow_natCast, ← zpow_mul, order_zpow_of_ne_zero hq0] at hord
  exact hnd ⟨n, mul_right_cancel₀ hqo.ne' hord⟩

/-- Negative self-power avoidance `-(q ^ k) ≠ (q ^ m) ^ n` when `(2 : K) ≠ 0` and `0 < m`. -/
theorem neg_zpow_ne_zpow_self {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {k : ℤ} {m : ℕ} (_hm : 0 < m) (n : ℤ) :
    -(q ^ k) ≠ (q ^ m) ^ n := by
  intro h
  by_cases hdiv : (m : ℤ) ∣ k
  · have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
    have hord := congrArg HahnSeries.order h
    rw [HahnSeries.order_neg, order_zpow_of_ne_zero hq0, ← zpow_natCast, ← zpow_mul,
      order_zpow_of_ne_zero hq0] at hord
    have hkn : k = (m : ℤ) * n := mul_right_cancel₀ hqo.ne' hord
    rw [hkn, zpow_mul, zpow_natCast] at h
    have h2u : (2 : K⸨X⸩) * (q ^ m) ^ n = 0 := by linear_combination -h
    rcases mul_eq_zero.mp h2u with h20 | hqm0
    · exact two_ne_zero_laurent h2 h20
    · exact zpow_ne_zero n (pow_ne_zero m hq0) hqm0
  · exact pm_zpow_ne_zpow_mod hq0 hq (Or.inr rfl) hdiv n (by simpa using h)

/-- Avoidance `-(1 : K⸨X⸩) ≠ Q ^ n` for all `n : ℤ` when `(2 : K) ≠ 0`, `Q ≠ 0`,
`0 < Q.orderTop`. -/
theorem neg_one_ne_zpow {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {Q : K⸨X⸩}
    (hQ0 : Q ≠ 0) (hQ : 0 < Q.orderTop) (n : ℤ) : (-1 : K⸨X⸩) ≠ Q ^ n := by
  simpa using neg_zpow_ne_zpow_self h2 hQ0 hQ (k := 0) (m := 1) one_pos n

/-- Avoidance `q ^ k ≠ (q ^ m) ^ n` when `¬ (m : ℤ) ∣ k`. -/
theorem zpow_ne_zpow_of_not_dvd {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    (hq : 0 < q.orderTop) {k : ℤ} {m : ℕ} (hnd : ¬ (m : ℤ) ∣ k) (n : ℤ) :
    q ^ k ≠ (q ^ m) ^ n := by
  simpa using pm_zpow_ne_zpow_mod hq0 hq (Or.inl rfl) hnd n

/-- Nonzero power `q ^ k` is nonzero when `q ≠ 0`. -/
theorem pm_zpow_ne_zero {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) (k : ℤ) : s * q ^ k ≠ 0 :=
  mul_ne_zero (by rcases hs with rfl | rfl <;> simp) (zpow_ne_zero k hq0)

/-- Evaluation $X(t; t^2) = 0$ for `t ≠ 0` and `0 < t.orderTop` (e.g. $X(q^8; q^{16}) = 0$). -/
theorem Xlam_self_sq_eq_zero {K : Type*} [Field K] {t : K⸨X⸩}
    (ht0 : t ≠ 0) (ht : 0 < t.orderTop) : Xlam t (t ^ 2) = 0 := by
  have ht2 : 0 < (t ^ 2).orderTop :=
    (nsmul_pos ht (by omega : 2 ≠ 0)).trans_le orderTop_nsmul_le_orderTop_pow
  rw [Xlam_def]; ext d
  rw [HahnSeries.SummableFamily.coeff_hsum, HahnSeries.coeff_zero]
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ?_
  rw [xlamFamily_apply ht2 ht0]
  have heq : t * (t ^ 2) ^ n = (t ^ 2) ^ (n + 1) / t := by field_simp [ht0]; ring
  rw [heq, sub_self, HahnSeries.coeff_zero]

/-- Evaluation $X(-1; Q) = -1/2$ when `(2 : K) ≠ 0`, `Q ≠ 0`, and `0 < Q.orderTop`. -/
theorem Xlam_neg_one {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {Q : K⸨X⸩}
    (hQ0 : Q ≠ 0) (hQ : 0 < Q.orderTop) : Xlam (-1) Q = -(2 : K⸨X⸩)⁻¹ := by
  have hm1_ne0 : (-1 : K⸨X⸩) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_ne1 : (-1 : K⸨X⸩) ≠ 1 := fun h ↦ two_ne_zero_laurent h2 (by linear_combination -h)
  have hmul := Xlam_mul_q hQ hQ0 hm1_ne0 hm1_ne1
  rw [neg_one_mul, Xlam_neg_self h2 hQ0 hQ] at hmul
  have heq : Xlam (-1) Q = (2 : K⸨X⸩)⁻¹ - 1 := eq_sub_of_add_eq hmul.symm
  rw [heq]; field_simp [two_ne_zero_laurent h2]; ring

/-- Integer-power shift law $X(a Q^k; Q) = X(a; Q) + k$ for all `k : ℤ` when `a ≠ Q ^ n`. -/
theorem Xlam_mul_q_zpow {K : Type*} [Field K] {a Q : K⸨X⸩} (hQ : 0 < Q.orderTop) (hQ0 : Q ≠ 0)
    (ha : a ≠ 0) (han : ∀ n : ℤ, a ≠ Q ^ n) (k : ℤ) :
    Xlam (a * Q ^ k) Q = Xlam a Q + (k : K⸨X⸩) := by
  have ha_ne1 : ∀ m : ℤ, a * Q ^ m ≠ 1 := fun m h1 ↦
    han (-m) (by rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h1)
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hQ0, ← mul_assoc,
      Xlam_mul_q hQ hQ0 (mul_ne_zero ha (zpow_ne_zero m hQ0)) (ha_ne1 m), ih]
    push_cast; ring
  | pred m ih =>
    have hmul := Xlam_mul_q hQ hQ0 (mul_ne_zero ha (zpow_ne_zero (-(m : ℤ) - 1) hQ0))
      (ha_ne1 (-(m : ℤ) - 1))
    rw [mul_assoc, ← zpow_add_one₀ hQ0, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hmul
    rw [hmul] at ih
    push_cast at ih ⊢; linear_combination ih

/-- Integer-power shift law for `qBracket`:
`[a Q^k; Q]_∞ = (-1)^k a^{-k} Q^{-k(k-1)/2} [a; Q]_∞` for all `k : ℤ`. -/
theorem qBracket_mul_zpow {K : Type*} [Field K] {a Q : K⸨X⸩} (ha : a ≠ 0) (hQ0 : Q ≠ 0)
    (hQ : 0 < Q.orderTop) (k : ℤ) :
    qBracket (a * Q ^ k) Q =
      (-1 : K⸨X⸩) ^ k * a ^ (-k) * Q ^ (-(k * (k - 1) / 2)) * qBracket a Q := by
  have htwo : ∀ x : ℤ, 2 * (x * (x - 1) / 2) = x * (x - 1) := fun x ↦ by
    have hd : 2 ∣ x * (x - 1) := by
      rw [show x * (x - 1) = (x - 1) * ((x - 1) + 1) by ring]
      exact (Int.even_mul_succ_self (x - 1)).two_dvd
    exact Int.mul_ediv_cancel' hd
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep := qBracket_mul_q (mul_ne_zero ha (zpow_ne_zero m hQ0)) hQ0 hQ
    rw [zpow_add_one₀ hQ0, ← mul_assoc, hstep, ih]
    have hpoly : -(((m : ℤ) + 1) * ((m : ℤ) + 1 - 1) / 2) =
        -((m : ℤ) * ((m : ℤ) - 1) / 2) + -(m : ℤ) := by
      have h1 := htwo (m : ℤ)
      have h2 := htwo ((m : ℤ) + 1)
      linarith
    rw [mul_inv, zpow_add_one₀ (neg_ne_zero.mpr one_ne_zero),
      show -((m : ℤ) + 1) = -((m : ℤ)) + (-1 : ℤ) by ring, zpow_add₀ ha, zpow_neg_one,
      hpoly, zpow_add₀ hQ0, zpow_neg Q (m : ℤ)]
    field_simp [ha, zpow_ne_zero (m : ℤ) hQ0]
  | pred m ih =>
    have hstep := qBracket_mul_q
      (mul_ne_zero ha (zpow_ne_zero (-(m : ℤ) - 1) hQ0)) hQ0 hQ
    rw [mul_assoc a _ Q, ← zpow_add_one₀ hQ0, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hstep
    rw [ih] at hstep
    have hexp : -(-(m : ℤ) * (-(m : ℤ) - 1) / 2) =
        -((-(m : ℤ) - 1) * ((-(m : ℤ) - 1) - 1) / 2) + ((m : ℤ) + 1) := by
      have h1 := htwo (-(m : ℤ))
      have h2 := htwo (-(m : ℤ) - 1)
      linarith
    have haq : a * Q ^ (-(m : ℤ) - 1) ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hQ0)
    have heq : qBracket (a * Q ^ (-(m : ℤ) - 1)) Q =
        -(a * Q ^ (-(m : ℤ) - 1)) *
          ((-1 : K⸨X⸩) ^ (-(m : ℤ)) * a ^ (-(-(m : ℤ))) *
            Q ^ (-(-(m : ℤ) * (-(m : ℤ) - 1) / 2)) * qBracket a Q) := by
      calc qBracket (a * Q ^ (-(m : ℤ) - 1)) Q
          = -(a * Q ^ (-(m : ℤ) - 1)) *
              (-(a * Q ^ (-(m : ℤ) - 1))⁻¹ * qBracket (a * Q ^ (-(m : ℤ) - 1)) Q) := by
            field_simp [haq]
        _ = _ := by rw [hstep]
    rw [heq, hexp, zpow_add₀ hQ0, zpow_add_one₀ hQ0,
      show -(m : ℤ) - 1 = -(m : ℤ) + (-1 : ℤ) by ring,
      zpow_add₀ hQ0 (-(m : ℤ)) (-1),
      zpow_add₀ (neg_ne_zero.mpr one_ne_zero) (-(m : ℤ)) (-1),
      show -(-(m : ℤ) + (-1 : ℤ)) = (m : ℤ) + 1 by ring, zpow_add_one₀ ha,
      zpow_neg Q (m : ℤ), zpow_neg_one, neg_neg]
    field_simp [ha, hQ0, zpow_ne_zero (m : ℤ) hQ0]

end ShiftLaws

/-! ### Section 2: Mod-16 Bilateral Families and Mod-4 Splits -/

section Mod16Families

private lemma poly24_ge_abs {b₁ b₀ : ℤ} {n : ℤ}
    (hn : 2 * (b₁.natAbs + b₀.natAbs + 10) ≤ n.natAbs) :
    (n.natAbs : ℤ) ≤ 24 * n ^ 2 + b₁ * n + b₀ := by
  have hb1 : -(b₁.natAbs : ℤ) * (n.natAbs : ℤ) ≤ b₁ * n := by
    have : -(b₁.natAbs : ℤ) ≤ b₁ ∧ b₁ ≤ (b₁.natAbs : ℤ) := by omega
    have : -(n.natAbs : ℤ) ≤ n ∧ n ≤ (n.natAbs : ℤ) := by omega
    nlinarith
  have hb0 : -(b₀.natAbs : ℤ) ≤ b₀ := by omega
  have hnsq : n ^ 2 = (n.natAbs : ℤ) ^ 2 := by nlinarith [Int.natAbs_sq n]
  have hnZ : 2 * ((b₁.natAbs : ℤ) + (b₀.natAbs : ℤ) + 10) ≤ (n.natAbs : ℤ) := by omega
  have hn_nn : (0 : ℤ) ≤ (n.natAbs : ℤ) := Nat.cast_nonneg _
  rw [hnsq]
  nlinarith

private lemma poly_dom_abs_mul {b₁ b₀ c C : ℤ} {n : ℤ}
    (hn : 2 * (b₁.natAbs + b₀.natAbs + c.natAbs + C.natAbs + 20) ≤ n.natAbs) :
    (n.natAbs : ℤ) ≤ 24 * n ^ 2 + b₁ * n + b₀ - 2 * |16 * n + c| + C := by
  have h1 : (n.natAbs : ℤ) ≤ 24 * n ^ 2 + b₁ * n + b₀ :=
    poly24_ge_abs (by omega)
  have h2 : |16 * n + c| ≤ 16 * (n.natAbs : ℤ) + (c.natAbs : ℤ) := by
    have : -(n.natAbs : ℤ) ≤ n ∧ n ≤ (n.natAbs : ℤ) := by omega
    have : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) := by omega
    rw [abs_le]; constructor <;> linarith
  have hnsq : n ^ 2 = (n.natAbs : ℤ) ^ 2 := by nlinarith [Int.natAbs_sq n]
  have hb1 : -(b₁.natAbs : ℤ) * (n.natAbs : ℤ) ≤ b₁ * n := by
    have : -(b₁.natAbs : ℤ) ≤ b₁ ∧ b₁ ≤ (b₁.natAbs : ℤ) := by omega
    have : -(n.natAbs : ℤ) ≤ n ∧ n ≤ (n.natAbs : ℤ) := by omega
    nlinarith
  have hb0 : -(b₀.natAbs : ℤ) ≤ b₀ := by omega
  have hC : -(C.natAbs : ℤ) ≤ C := by omega
  have hnZ : 2 * ((b₁.natAbs : ℤ) + (b₀.natAbs : ℤ) + (c.natAbs : ℤ) + (C.natAbs : ℤ) + 20) ≤
      (n.natAbs : ℤ) := by omega
  have hn_nn : (0 : ℤ) ≤ (n.natAbs : ℤ) := Nat.cast_nonneg _
  rw [hnsq]
  nlinarith

/-- Cofinite order bound for `bilatMod16SqFamily`. -/
theorem finite_bilatMod16Sq {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ c : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (_halt : alt ≠ 0) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      ((HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + b₁ * n + b₀) /
        (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2).orderTop}.Finite := by
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  have halt_ord : ∀ n : ℤ, ((HahnSeries.C alt : K⸨X⸩) ^ n).orderTop = 0 := fun n ↦ by
    have hc_ne : (HahnSeries.C alt : K⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero _halt
    have hc0 : (HahnSeries.C alt : K⸨X⸩).order = 0 := HahnSeries.order_C
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero n hc_ne),
      order_zpow_of_ne_zero hc_ne, hc0, mul_zero, WithTop.coe_zero]
  have hpow_ge : ∀ e : ℤ, ((e * q.order : ℤ) : WithTop ℤ) ≤ (q ^ e).orderTop := fun e ↦ by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero e hq0),
      order_zpow_of_ne_zero hq0]
  set M : ℕ := 2 * (b₁.natAbs + b₀.natAbs + c.natAbs + D.natAbs + 20)
  refine (Finset.Icc (-(M : ℤ)) M).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢; by_contra hnot
  have hMn : M < n.natAbs := by omega
  have h16ne : 16 * n + c ≠ 0 := by omega
  have hden_ord : ((-2 * (16 * n + c).natAbs * q.order : ℤ) : WithTop ℤ) ≤
      (((1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)⁻¹).orderTop := by
    by_cases hsgn : sgn = 0
    · subst hsgn; simp only [map_zero, zero_mul, add_zero, one_pow, inv_one, orderTop_one]
      rw [← WithTop.coe_zero, WithTop.coe_le_coe]; nlinarith
    · rcases lt_or_gt_of_ne h16ne with hneg | hpos
      · have hne_pos : 0 < -(16 * n + c) := by omega
        lift -(16 * n + c) to ℕ using hne_pos.le with k hk
        have hkpos : 0 < k := by omega
        have hu_pos : 0 < (HahnSeries.C sgn⁻¹ * q ^ k).orderTop := by
          have hs_ne : (HahnSeries.C sgn⁻¹ : K⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero (inv_ne_zero hsgn)
          have hord : 0 < (HahnSeries.C sgn⁻¹ * q ^ k).order := by
            rw [HahnSeries.order_mul hs_ne (pow_ne_zero k hq0), HahnSeries.order_C,
              zero_add, HahnSeries.order_pow, nsmul_eq_mul]; nlinarith
          exact (zero_lt_orderTop_iff (mul_ne_zero hs_ne (pow_ne_zero k hq0))).mpr hord
        have h1u : (1 + HahnSeries.C sgn⁻¹ * q ^ k).orderTop = 0 := by
          rw [show (1 : K⸨X⸩) + HahnSeries.C sgn⁻¹ * q ^ k = 1 - (-(HahnSeries.C sgn⁻¹ * q ^ k))
            by ring]
          exact orderTop_one_sub_eq_zero (by rw [orderTop_neg]; exact hu_pos)
        have hfac : 1 + HahnSeries.C sgn * q ^ (16 * n + c) =
            (HahnSeries.C sgn * q ^ (16 * n + c)) * (1 + HahnSeries.C sgn⁻¹ * q ^ k) := by
          rw [show 16 * n + c = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
          have hC : (HahnSeries.C sgn : K⸨X⸩) * HahnSeries.C sgn⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hsgn, map_one]
          rw [mul_add, mul_one, mul_mul_mul_comm, hC,
            inv_mul_cancel₀ (pow_ne_zero k hq0), one_mul, add_comm]
        rw [hfac, mul_pow, mul_inv, orderTop_mul]
        have h1u_inv : (((1 + HahnSeries.C sgn⁻¹ * q ^ k) ^ 2)⁻¹).orderTop = 0 := by
          have hne : 1 + HahnSeries.C sgn⁻¹ * q ^ k ≠ 0 := fun h0 ↦ by
            rw [h0, orderTop_zero] at h1u; exact WithTop.top_ne_zero h1u
          have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero 2 hne))
          have hsq0 : ((1 + HahnSeries.C sgn⁻¹ * q ^ k) ^ 2).orderTop = 0 := by
            rw [sq, orderTop_mul, h1u, zero_add]
          rwa [orderTop_mul, hsq0, zero_add, orderTop_one] at hm
        rw [h1u_inv, add_zero]
        have hc2 : (HahnSeries.C (sgn ^ 2)⁻¹ : K⸨X⸩).orderTop = 0 := by
          have hs2 : (sgn ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hsgn)
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.C_ne_zero hs2),
            HahnSeries.order_C, WithTop.coe_zero]
        have hq2k : ((-2 * (16 * n + c).natAbs * q.order : ℤ) : WithTop ℤ) ≤
            (((q ^ (16 * n + c)) ^ 2)⁻¹).orderTop := by
          rw [← zpow_natCast _ 2, ← zpow_mul, ← zpow_neg,
            ← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero _ hq0),
            order_zpow_of_ne_zero hq0, WithTop.coe_le_coe]
          have habs : ((16 * n + c).natAbs : ℤ) = -(16 * n + c) := by
            have := Int.ofNat_natAbs_of_nonpos hneg.le; omega
          rw [habs]; push_cast; nlinarith
        rw [show ((HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)⁻¹ =
            HahnSeries.C (sgn ^ 2)⁻¹ * ((q ^ (16 * n + c)) ^ 2)⁻¹ by
          rw [mul_pow, mul_inv, ← map_pow, ← map_inv₀], orderTop_mul, hc2, zero_add]
        exact hq2k
      · lift 16 * n + c to ℕ using hpos.le with k hk
        have hkpos : 0 < k := by omega
        have hu_pos : 0 < (HahnSeries.C sgn * q ^ k).orderTop := by
          have hs_ne : (HahnSeries.C sgn : K⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero hsgn
          have hord : 0 < (HahnSeries.C sgn * q ^ k).order := by
            rw [HahnSeries.order_mul hs_ne (pow_ne_zero k hq0), HahnSeries.order_C,
              zero_add, HahnSeries.order_pow, nsmul_eq_mul]; nlinarith
          exact (zero_lt_orderTop_iff (mul_ne_zero hs_ne (pow_ne_zero k hq0))).mpr hord
        have h1u : (1 + HahnSeries.C sgn * q ^ k).orderTop = 0 := by
          rw [show (1 : K⸨X⸩) + HahnSeries.C sgn * q ^ k = 1 - (-(HahnSeries.C sgn * q ^ k))
            by ring]
          exact orderTop_one_sub_eq_zero (by rw [orderTop_neg]; exact hu_pos)
        have hne : 1 + HahnSeries.C sgn * q ^ k ≠ 0 := fun h0 ↦ by
          rw [h0, orderTop_zero] at h1u; exact WithTop.top_ne_zero h1u
        have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero 2 hne))
        have hsq0 : ((1 + HahnSeries.C sgn * q ^ k) ^ 2).orderTop = 0 := by
          rw [sq, orderTop_mul, h1u, zero_add]
        rw [orderTop_mul, hsq0, zero_add, orderTop_one] at hm
        rw [zpow_natCast, hm, ← WithTop.coe_zero, WithTop.coe_le_coe]
        nlinarith [Int.natAbs_natCast k]
  apply hn; rw [div_eq_mul_inv, orderTop_mul, orderTop_mul, halt_ord, zero_add]
  have hpoly : (D : WithTop ℤ) ≤
      (((24 * n ^ 2 + b₁ * n + b₀) * q.order + -2 * (16 * n + c).natAbs * q.order : ℤ) :
        WithTop ℤ) := by
    rw [WithTop.coe_le_coe]
    have hd := poly_dom_abs_mul (b₁ := b₁) (b₀ := b₀) (c := c) (C := -D) (n := n) (by omega)
    have habs : ((16 * n + c).natAbs : ℤ) = |16 * n + c| := (Int.abs_eq_natAbs _).symm
    have hdiff_ge : D ≤ 24 * n ^ 2 + b₁ * n + b₀ - 2 * ↑(16 * n + c).natAbs := by linarith
    have hdiff_nn : 0 ≤ 24 * n ^ 2 + b₁ * n + b₀ - 2 * ↑(16 * n + c).natAbs := by
      have hnD : 0 ≤ (n.natAbs : ℤ) + D := by omega
      linarith
    have hmul : 24 * n ^ 2 + b₁ * n + b₀ - 2 * ↑(16 * n + c).natAbs ≤
        (24 * n ^ 2 + b₁ * n + b₀ - 2 * ↑(16 * n + c).natAbs) * q.order :=
      le_mul_of_one_le_right hdiff_nn hqo
    linarith
  exact hpoly.trans (by
    rw [WithTop.coe_add]
    exact add_le_add (hpow_ge (24 * n ^ 2 + b₁ * n + b₀)) hden_ord)

/-- Unified quadratic-exponential bilateral family over `K⸨X⸩`:
$\sum_{n \in \mathbb{Z}} \mathrm{alt}^n q^{24 n^2 + b_1 n + b_0} / (1 + s \cdot q^{16n + c})^2$,
guarded to `0` unless `0 < q.orderTop ∧ q ≠ 0 ∧ alt ≠ 0`. -/
noncomputable def bilatMod16SqFamily {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ c : ℤ)
    (q : K⸨X⸩) : HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ alt ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + b₁ * n + b₀) /
        (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)
      (finite_bilatMod16Sq alt sgn b₁ b₀ c h.1 h.2.1 h.2.2) else 0)

/-- Pointwise evaluation of `bilatMod16SqFamily`. -/
@[simp, grind =]
theorem bilatMod16SqFamily_apply {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ c : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (halt : alt ≠ 0) (n : ℤ) :
    bilatMod16SqFamily alt sgn b₁ b₀ c q n =
      (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + b₁ * n + b₀) /
        (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2 := by
  classical
  change (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ alt ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + b₁ * n + b₀) /
        (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)
      (finite_bilatMod16Sq alt sgn b₁ b₀ c h.1 h.2.1 h.2.2) else 0) n = _
  rw [dite_eq_left ⟨hq, hq0, halt⟩, summableFamilyOfOrderTopFinite_apply]

/-- Guard value of `bilatMod16SqFamily` outside its convergence conditions. -/
theorem bilatMod16SqFamily_of_not_cond {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ c : ℤ)
    {q : K⸨X⸩} (h : ¬ (0 < q.orderTop ∧ q ≠ 0 ∧ alt ≠ 0)) :
    bilatMod16SqFamily alt sgn b₁ b₀ c q = 0 := by
  classical
  change (if h' : 0 < q.orderTop ∧ q ≠ 0 ∧ alt ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ (HahnSeries.C alt) ^ n * q ^ (24 * n ^ 2 + b₁ * n + b₀) /
        (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)
      (finite_bilatMod16Sq alt sgn b₁ b₀ c h'.1 h'.2.1 h'.2.2) else 0) = 0
  exact dite_eq_right h

/-- Index shift `n ↦ n + k` on `bilatMod16SqFamily`. -/
theorem bilatMod16SqFamily_shift {K : Type*} [Field K] (alt sgn : K) (b₁ b₀ c k : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (halt : alt ≠ 0) :
    (bilatMod16SqFamily alt sgn b₁ b₀ c q).hsum =
      (HahnSeries.C (alt ^ k) : K⸨X⸩) *
        (bilatMod16SqFamily alt sgn (b₁ + 48 * k) (24 * k ^ 2 + b₁ * k + b₀)
          (c + 16 * k) q).hsum := by
  have heq : bilatMod16SqFamily alt sgn b₁ b₀ c q =
      (HahnSeries.C (alt ^ k) : K⸨X⸩) •
        HahnSeries.SummableFamily.Equiv (Equiv.addRight k)
          (bilatMod16SqFamily alt sgn (b₁ + 48 * k) (24 * k ^ 2 + b₁ * k + b₀) (c + 16 * k) q) := by
    ext m d; congr 1
    rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      HahnSeries.SummableFamily.Equiv_toFun]
    have hs : (Equiv.addRight k).symm m = m - k := by simp [Equiv.addRight, sub_eq_add_neg]
    change bilatMod16SqFamily alt sgn b₁ b₀ c q m =
      (HahnSeries.C (alt ^ k) : K⸨X⸩) *
        bilatMod16SqFamily alt sgn (b₁ + 48 * k) (24 * k ^ 2 + b₁ * k + b₀) (c + 16 * k) q
          ((Equiv.addRight k).symm m)
    rw [hs, bilatMod16SqFamily_apply alt sgn b₁ b₀ c hq hq0 halt m,
      bilatMod16SqFamily_apply alt sgn _ _ _ hq hq0 halt (m - k)]
    have hc_alt : (HahnSeries.C alt : K⸨X⸩) ^ m =
        (HahnSeries.C (alt ^ k) : K⸨X⸩) * (HahnSeries.C alt : K⸨X⸩) ^ (m - k) := by
      rw [← map_zpow₀ (HahnSeries.C : K →+* K⸨X⸩), ← map_zpow₀ (HahnSeries.C : K →+* K⸨X⸩),
        ← map_mul, ← zpow_add₀ halt]; congr 2; ring
    have hexp : 24 * (m - k) ^ 2 + (b₁ + 48 * k) * (m - k) + (24 * k ^ 2 + b₁ * k + b₀) =
        24 * m ^ 2 + b₁ * m + b₀ := by ring
    have hden : 16 * (m - k) + (c + 16 * k) = 16 * m + c := by ring
    rw [hc_alt, hexp, hden]; ring
  rw [heq, HahnSeries.SummableFamily.hsum_smul, HahnSeries.SummableFamily.hsum_equiv]

/-- Punctured $n \equiv 0 \pmod 4$ bilateral family for `rankMod4Family (-1) a q`,
with `0` at `m = 0` and term `q^(24m^2 + (4a+2)m) / (1 - q^(16m))^2` at `m ≠ 0`. -/
noncomputable def rankMod4NegS0Family {K : Type*} [Field K] (a : ℤ) (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℤ := by
  classical
  exact (if h : 0 < q.orderTop ∧ q ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun m ↦ if m = 0 then 0 else
        q ^ (24 * m ^ 2 + (4 * a + 2) * m) / (1 - q ^ (16 * m)) ^ 2)
      (fun D ↦ ((finite_bilatMod16Sq (1 : K) (-1) (4 * a + 2) 0 0 h.1 h.2 one_ne_zero D).subset
        fun m hm ↦ by
          simp only [Set.mem_ofPred_eq] at hm ⊢
          by_cases hm0 : m = 0
          · subst hm0; simp at hm
          · rw [ite_eq_right hm0] at hm
            simpa only [zpow_one, one_zpow, one_mul, add_zero, map_neg, map_one,
              neg_one_mul, ← sub_eq_add_neg] using hm))
  else 0)

/-- Pointwise evaluation of `rankMod4NegS0Family`. -/
@[simp, grind =]
theorem rankMod4NegS0Family_apply {K : Type*} [Field K] (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (m : ℤ) :
    rankMod4NegS0Family a q m =
      if m = 0 then 0 else q ^ (24 * m ^ 2 + (4 * a + 2) * m) / (1 - q ^ (16 * m)) ^ 2 := by
  classical
  change (if h : 0 < q.orderTop ∧ q ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun m ↦ if m = 0 then 0 else
        q ^ (24 * m ^ 2 + (4 * a + 2) * m) / (1 - q ^ (16 * m)) ^ 2)
      (fun D ↦ ((finite_bilatMod16Sq (1 : K) (-1) (4 * a + 2) 0 0 h.1 h.2 one_ne_zero D).subset
        fun m hm ↦ by
          simp only [Set.mem_ofPred_eq] at hm ⊢
          by_cases hm0 : m = 0
          · subst hm0; simp at hm
          · rw [ite_eq_right hm0] at hm
            simpa only [zpow_one, one_zpow, one_mul, add_zero, map_neg, map_one,
              neg_one_mul, ← sub_eq_add_neg] using hm))
    else 0) m = _
  rw [dite_eq_left ⟨hq, hq0⟩, summableFamilyOfOrderTopFinite_apply]

/-- Evaluation of `rankMod4NegS0Family` at `m = 0`. -/
theorem rankMod4NegS0Family_zero {K : Type*} [Field K] (a : ℤ) (q : K⸨X⸩) :
    rankMod4NegS0Family a q 0 = 0 := by
  classical
  by_cases h : 0 < q.orderTop ∧ q ≠ 0
  · simp [rankMod4NegS0Family_apply a h.1 h.2]
  · have hz : rankMod4NegS0Family a q = 0 := by
      change (if h' : 0 < q.orderTop ∧ q ≠ 0 then
        summableFamilyOfOrderTopFinite
          (fun m ↦ if m = 0 then 0 else
            q ^ (24 * m ^ 2 + (4 * a + 2) * m) / (1 - q ^ (16 * m)) ^ 2)
          (fun D ↦ ((finite_bilatMod16Sq (1 : K) (-1) (4 * a + 2) 0 0 h'.1 h'.2
              one_ne_zero D).subset
            fun m hm ↦ by
              simp only [Set.mem_ofPred_eq] at hm ⊢
              by_cases hm0 : m = 0
              · subst hm0; simp at hm
              · rw [ite_eq_right hm0] at hm
                simpa only [zpow_one, one_zpow, one_mul, add_zero, map_neg, map_one,
                  neg_one_mul, ← sub_eq_add_neg] using hm))
        else 0) = 0
      exact dite_eq_right h
    rw [hz]; rfl

/-- Evaluation of `rankMod4NegS0Family` at `m ≠ 0`. -/
theorem rankMod4NegS0Family_apply_ne_zero {K : Type*} [Field K] (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    rankMod4NegS0Family a q m =
      q ^ (24 * m ^ 2 + (4 * a + 2) * m) / (1 - q ^ (16 * m)) ^ 2 := by
  rw [rankMod4NegS0Family_apply a hq hq0, ite_eq_right hm]

private lemma hsum_mod4_split_aux {K : Type*} [Field K]
    (F F₀ F₁ F₂ F₃ : HahnSeries.SummableFamily ℤ K ℤ)
    (h0 : ∀ m : ℤ, F (4 * m) = F₀ m)
    (h1 : ∀ m : ℤ, F (4 * m + 1) = F₁ m)
    (h2 : ∀ m : ℤ, F (4 * m + 2) = F₂ m)
    (h3 : ∀ m : ℤ, F (4 * m + 3) = F₃ m) :
    F.hsum = F₀.hsum + F₁.hsum + F₂.hsum + F₃.hsum := by
  ext d
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum]
  let S : Finset ℤ := (F.finite_co_support d).toFinset
  have hS : ∀ n : ℤ, n ∉ S → (F n).coeff d = 0 := fun n hn ↦ by
    by_contra hne; exact hn ((F.finite_co_support d).mem_toFinset.mpr hne)
  set B : ℤ := S.sup Int.natAbs + 10
  have hbound : ∀ r : ℤ, 0 ≤ r → r < 4 → ∀ m : ℤ, B ≤ m.natAbs → (F (4 * m + r)).coeff d = 0 :=
    fun r hr0 hr4 m hm ↦ hS (4 * m + r) fun hmS ↦ by
      have := Finset.le_sup (f := Int.natAbs) hmS; omega
  have hf_sub : ∀ (G : HahnSeries.SummableFamily ℤ K ℤ) (r : ℤ), 0 ≤ r → r < 4 →
      (∀ m : ℤ, F (4 * m + r) = G m) →
      ∑ᶠ m : ℤ, (G m).coeff d = ∑ m ∈ Finset.Icc (-B) B, (F (4 * m + r)).coeff d :=
    fun G r hr0 hr4 hG ↦ by
      have hGsum : ∑ᶠ m : ℤ, (G m).coeff d = ∑ m ∈ Finset.Icc (-B) B, (G m).coeff d := by
        refine finsum_eq_sum_of_support_subset _ fun m hm ↦ ?_
        rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
        simp only [Function.mem_support, ne_eq] at hm
        exact hm (by rw [← hG m]; exact hbound r hr0 hr4 m (by omega))
      rw [hGsum]
      exact Finset.sum_congr rfl fun m _ ↦ (congrArg (fun x : K⸨X⸩ ↦ x.coeff d) (hG m)).symm
  rw [hf_sub F₀ 0 (by omega) (by omega) (by simpa using h0),
    hf_sub F₁ 1 (by omega) (by omega) h1,
    hf_sub F₂ 2 (by omega) (by omega) h2,
    hf_sub F₃ 3 (by omega) (by omega) h3]
  have hF_sum : ∑ᶠ n : ℤ, (F n).coeff d =
      ∑ n ∈ Finset.Icc (-4 * B) (4 * B + 3), (F n).coeff d := by
    refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
    simp only [Function.mem_support, ne_eq] at hn
    exact hn (hS n fun hmS ↦ by have := Finset.le_sup (f := Int.natAbs) hmS; omega)
  have hIcc_eq : Finset.Icc (-4 * B) (4 * B + 3) =
      (Finset.Icc (-B) B).biUnion fun m ↦ {4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3} := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro ⟨hlo, hhi⟩
      refine ⟨n / 4, ⟨by omega, by omega⟩, ?_⟩
      have hmod := Int.emod_nonneg n (by decide : (4 : ℤ) ≠ 0)
      have hlt := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 4)
      have hdiv := Int.mul_ediv_add_emod n 4
      interval_cases h : n % 4 <;> omega
    · rintro ⟨m, ⟨hlo, hhi⟩, rfl | rfl | rfl | rfl⟩ <;> omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc (-B) B : Set ℤ)
      fun m ↦ ({4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3} : Finset ℤ) := by
    intro m₁ _ m₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl | rfl <;> rcases hx2 with h | h | h | h <;> exact hne (by omega)
  rw [hF_sum, hIcc_eq, Finset.sum_biUnion hdisj]
  have h4term : ∀ m ∈ Finset.Icc (-B) B,
      ∑ x ∈ ({4 * m, 4 * m + 1, 4 * m + 2, 4 * m + 3} : Finset ℤ), (F x).coeff d =
        (F (4 * m)).coeff d + (F (4 * m + 1)).coeff d + (F (4 * m + 2)).coeff d +
          (F (4 * m + 3)).coeff d := fun m _ ↦ by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  rw [Finset.sum_congr rfl h4term]
  simp only [Finset.sum_add_distrib, add_zero]

private lemma neg_one_zpow_mod4 {K : Type*} [Field K] (m r : ℤ) :
    (-1 : K⸨X⸩) ^ (4 * m + r) = (-1 : K⸨X⸩) ^ r := by
  have hpow : ((-1 : K⸨X⸩) ^ (4 : ℤ)) ^ m = 1 := by
    have h4 : (-1 : K⸨X⸩) ^ (4 : ℤ) = 1 := by norm_num
    rw [h4, one_zpow]
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, hpow, one_mul]

private lemma mod4_pentagonal_add (a m r : ℤ) :
    (4 * m + r) * (3 * (4 * m + r) + 1) / 2 + a * (4 * m + r) =
      24 * m ^ 2 + (12 * r + 2 + 4 * a) * m + (r * (3 * r + 1) / 2 + a * r) := by
  have hr2 : 2 ∣ r * (3 * r + 1) := by
    rw [show r * (3 * r + 1) = r * (r + 1) + 2 * r ^ 2 by ring]
    exact dvd_add (Int.even_mul_succ_self r).two_dvd (dvd_mul_right 2 _)
  have hdiv : (4 * m + r) * (3 * (4 * m + r) + 1) / 2 =
      24 * m ^ 2 + (12 * r + 2) * m + r * (3 * r + 1) / 2 := by
    have heq : (4 * m + r) * (3 * (4 * m + r) + 1) =
        2 * (24 * m ^ 2 + (12 * r + 2) * m) + r * (3 * r + 1) := by ring
    rw [heq, Int.mul_add_ediv_left _ _ (by omega)]
  rw [hdiv]; ring

/-- Residue-mod-4 splitting of `rankMod4Family (-1) a q`: $S_0 - S_1 + S_2 - S_3$. -/
theorem rankMod4Family_neg_mod4_split {K : Type*} [Field K] (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    (rankMod4Family (-1 : K) a q).hsum =
      (rankMod4NegS0Family a q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (14 + 4 * a) (2 + a) 4 q).hsum +
        (bilatMod16SqFamily (1 : K) (-1) (26 + 4 * a) (7 + 2 * a) 8 q).hsum -
        (bilatMod16SqFamily (1 : K) (-1) (38 + 4 * a) (15 + 3 * a) 12 q).hsum := by
  have heq := hsum_mod4_split_aux (rankMod4Family (-1 : K) a q) (rankMod4NegS0Family a q)
    ((-1 : K⸨X⸩) • bilatMod16SqFamily (1 : K) (-1) (14 + 4 * a) (2 + a) 4 q)
    (bilatMod16SqFamily (1 : K) (-1) (26 + 4 * a) (7 + 2 * a) 8 q)
    ((-1 : K⸨X⸩) • bilatMod16SqFamily (1 : K) (-1) (38 + 4 * a) (15 + 3 * a) 12 q)
    (fun m ↦ by
      rw [rankMod4Family_apply _ _ hq, rankMod4NegS0Family_apply a hq hq0]
      by_cases hm : m = 0
      · subst hm; simp
      · have hm4 : 4 * m ≠ 0 := by omega
        have hpow0 : (-1 : K⸨X⸩) ^ (4 * m) = 1 := by
          simpa using neg_one_zpow_mod4 (K := K) m 0
        have hp0 : (4 * m) * (3 * (4 * m) + 1) / 2 + a * (4 * m) =
            24 * m ^ 2 + (4 * a + 2) * m := by
          simpa [add_comm] using mod4_pentagonal_add a m 0
        rw [ite_eq_right hm, ite_eq_right hm4, hpow0, one_mul, hp0]
        simp only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]; ring_nf)
    (fun m ↦ by
      rw [rankMod4Family_apply _ _ hq, ite_eq_right (by omega : 4 * m + 1 ≠ 0),
        HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
        bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 1, zpow_one, mod4_pentagonal_add a m 1,
        show (12 * 1 + 2 + 4 * a : ℤ) = 14 + 4 * a by ring,
        show (1 * (3 * 1 + 1) / 2 + a * 1 : ℤ) = 2 + a by norm_num,
        show (4 : ℤ) * (4 * m + 1) = 16 * m + 4 by ring]
      simp only [map_one, one_zpow, one_mul, map_neg, neg_one_mul]; ring)
    (fun m ↦ by
      rw [rankMod4Family_apply _ _ hq, ite_eq_right (by omega : 4 * m + 2 ≠ 0),
        bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 2, show (-1 : K⸨X⸩) ^ (2 : ℤ) = 1 by norm_num, one_mul,
        mod4_pentagonal_add a m 2,
        show (12 * 2 + 2 + 4 * a : ℤ) = 26 + 4 * a by ring,
        show (2 * (3 * 2 + 1) / 2 + a * 2 : ℤ) = 7 + 2 * a by norm_num; ring,
        show (4 : ℤ) * (4 * m + 2) = 16 * m + 8 by ring]
      simp only [map_one, one_zpow, one_mul, map_neg, neg_one_mul])
    (fun m ↦ by
      rw [rankMod4Family_apply _ _ hq, ite_eq_right (by omega : 4 * m + 3 ≠ 0),
        HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
        bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 3, show (-1 : K⸨X⸩) ^ (3 : ℤ) = -1 by norm_num,
        mod4_pentagonal_add a m 3,
        show (12 * 3 + 2 + 4 * a : ℤ) = 38 + 4 * a by ring,
        show (3 * (3 * 3 + 1) / 2 + a * 3 : ℤ) = 15 + 3 * a by norm_num; ring,
        show (4 : ℤ) * (4 * m + 3) = 16 * m + 12 by ring]
      simp only [map_one, one_zpow, one_mul, map_neg, neg_one_mul]; ring)
  simp only [HahnSeries.SummableFamily.hsum_smul, neg_one_mul] at heq
  rw [heq]; ring

/-- Residue-mod-4 splitting of `rankMod4PlusFullFamily a q`: $S_0 - S_1 + S_2 - S_3$. -/
theorem rankMod4PlusFullFamily_mod4_split {K : Type*} [Field K] (a : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    (rankMod4PlusFullFamily a q).hsum =
      (bilatMod16SqFamily (1 : K) 1 (2 + 4 * a) 0 0 q).hsum -
        (bilatMod16SqFamily (1 : K) 1 (14 + 4 * a) (2 + a) 4 q).hsum +
        (bilatMod16SqFamily (1 : K) 1 (26 + 4 * a) (7 + 2 * a) 8 q).hsum -
        (bilatMod16SqFamily (1 : K) 1 (38 + 4 * a) (15 + 3 * a) 12 q).hsum := by
  have heq := hsum_mod4_split_aux (rankMod4PlusFullFamily a q)
    (bilatMod16SqFamily (1 : K) 1 (2 + 4 * a) 0 0 q)
    ((-1 : K⸨X⸩) • bilatMod16SqFamily (1 : K) 1 (14 + 4 * a) (2 + a) 4 q)
    (bilatMod16SqFamily (1 : K) 1 (26 + 4 * a) (7 + 2 * a) 8 q)
    ((-1 : K⸨X⸩) • bilatMod16SqFamily (1 : K) 1 (38 + 4 * a) (15 + 3 * a) 12 q)
    (fun m ↦ by
      rw [rankMod4PlusFullFamily_apply _ hq,
        bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero]
      have hpow0 : (-1 : K⸨X⸩) ^ (4 * m) = 1 := by
        simpa using neg_one_zpow_mod4 (K := K) m 0
      have hp0 : (4 * m) * (3 * (4 * m) + 1) / 2 + a * (4 * m) =
          24 * m ^ 2 + (2 + 4 * a) * m := by
        simpa using mod4_pentagonal_add a m 0
      rw [hpow0, one_mul, hp0]
      simp only [map_one, one_zpow, one_mul, add_zero]; ring_nf)
    (fun m ↦ by
      rw [rankMod4PlusFullFamily_apply _ hq, HahnSeries.SummableFamily.smul_apply,
        HahnSeries.of_symm_smul_of_eq_mul, bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 1, zpow_one, mod4_pentagonal_add a m 1,
        show (12 * 1 + 2 + 4 * a : ℤ) = 14 + 4 * a by ring,
        show (1 * (3 * 1 + 1) / 2 + a * 1 : ℤ) = 2 + a by norm_num,
        show (4 : ℤ) * (4 * m + 1) = 16 * m + 4 by ring]
      simp only [map_one, one_zpow, one_mul]; ring)
    (fun m ↦ by
      rw [rankMod4PlusFullFamily_apply _ hq,
        bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 2, show (-1 : K⸨X⸩) ^ (2 : ℤ) = 1 by norm_num, one_mul,
        mod4_pentagonal_add a m 2,
        show (12 * 2 + 2 + 4 * a : ℤ) = 26 + 4 * a by ring,
        show (2 * (3 * 2 + 1) / 2 + a * 2 : ℤ) = 7 + 2 * a by norm_num; ring,
        show (4 : ℤ) * (4 * m + 2) = 16 * m + 8 by ring]
      simp only [map_one, one_zpow, one_mul])
    (fun m ↦ by
      rw [rankMod4PlusFullFamily_apply _ hq, HahnSeries.SummableFamily.smul_apply,
        HahnSeries.of_symm_smul_of_eq_mul, bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 one_ne_zero,
        neg_one_zpow_mod4 (K := K) m 3, show (-1 : K⸨X⸩) ^ (3 : ℤ) = -1 by norm_num,
        mod4_pentagonal_add a m 3,
        show (12 * 3 + 2 + 4 * a : ℤ) = 38 + 4 * a by ring,
        show (3 * (3 * 3 + 1) / 2 + a * 3 : ℤ) = 15 + 3 * a by norm_num; ring,
        show (4 : ℤ) * (4 * m + 3) = 16 * m + 12 by ring]
      simp only [map_one, one_zpow, one_mul]; ring)
  simp only [HahnSeries.SummableFamily.hsum_smul, neg_one_mul] at heq
  rw [heq]; ring

end Mod16Families

/-! ### Section 3: Bridges to `maoTermFamily`, `maoChan1Sum0Family`, `maoChan1ZeroFamily` -/

section Bridges

/-- Express `maoTermFamily (C s₁ * q^d₁) (C s₂ * q^d₂) (C s₃ * q^d₃) (q^16)` in terms of
`bilatMod16SqFamily` when `sᵢ² = 1`. -/
theorem maoTermFamily_pow16_eq_bilatMod16Sq {K : Type*} [Field K] (s₁ s₂ s₃ : K)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) (d₁ d₂ d₃ : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    (maoTermFamily (HahnSeries.C s₁ * q ^ d₁) (HahnSeries.C s₂ * q ^ d₂)
        (HahnSeries.C s₃ * q ^ d₃) (q ^ 16)).hsum =
      HahnSeries.C s₁ *
        (bilatMod16SqFamily (-s₂ * s₃) (-s₁) (40 + 2 * d₁ - d₂ - d₃) d₁ d₁ q).hsum := by
  have hs_ne : ∀ {s : K}, s ^ 2 = 1 → s ≠ 0 := fun h h0 ↦ by
    rw [h0, sq, zero_mul] at h; exact one_ne_zero h.symm
  have hs1n := hs_ne hs₁; have hs2n := hs_ne hs₂; have hs3n := hs_ne hs₃
  have halt : -s₂ * s₃ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs2n) hs3n
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hb1 : HahnSeries.C s₁ * q ^ d₁ ≠ 0 :=
    mul_ne_zero (HahnSeries.C_ne_zero hs1n) (zpow_ne_zero _ hq0)
  have hb2 : HahnSeries.C s₂ * q ^ d₂ ≠ 0 :=
    mul_ne_zero (HahnSeries.C_ne_zero hs2n) (zpow_ne_zero _ hq0)
  have hb3 : HahnSeries.C s₃ * q ^ d₃ ≠ 0 :=
    mul_ne_zero (HahnSeries.C_ne_zero hs3n) (zpow_ne_zero _ hq0)
  rw [← HahnSeries.SummableFamily.hsum_smul]
  congr 1; ext n d; congr 1
  rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
    maoTermFamily_apply hq16 hq16_0 hb1 hb2 hb3 n,
    bilatMod16SqFamily_apply _ _ _ _ _ hq hq0 halt n]
  have htri : 16 * (3 * n * (n + 1) / 2) = 24 * n ^ 2 + 24 * n := by
    have h2 : 2 ∣ 3 * n * (n + 1) := by
      rw [show 3 * n * (n + 1) = 3 * (n * (n + 1)) by ring]
      exact dvd_mul_of_dvd_right (Int.even_mul_succ_self n).two_dvd 3
    have h2eq : 2 * (3 * n * (n + 1) / 2) = 3 * n * (n + 1) := Int.mul_ediv_cancel' h2
    linarith
  have hq16_pow : ∀ m : ℤ, (q ^ 16) ^ m = q ^ (16 * m) := fun m ↦ by
    rw [← zpow_natCast q 16, ← zpow_mul]; congr 1
  have hs_inv : ∀ {s : K}, s ^ 2 = 1 → (HahnSeries.C s : K⸨X⸩) ^ 2 = 1 := fun h ↦ by
    rw [← map_pow, h, map_one]
  have hrat : (HahnSeries.C s₁ * q ^ d₁) ^ 2 * q ^ 16 /
      ((HahnSeries.C s₂ * q ^ d₂) * (HahnSeries.C s₃ * q ^ d₃)) =
      HahnSeries.C (s₂ * s₃) * q ^ (2 * d₁ + 16 - d₂ - d₃) := by
    have hC23 : (HahnSeries.C s₂ * HahnSeries.C s₃ : K⸨X⸩)⁻¹ = HahnSeries.C (s₂ * s₃) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, ← map_mul, show (s₂ * s₃) * (s₂ * s₃) = s₂ ^ 2 * s₃ ^ 2 by ring,
        hs₂, hs₃, mul_one, map_one]
    have hq_exp : (q ^ d₁) ^ 2 * q ^ 16 / (q ^ d₂ * q ^ d₃) = q ^ (2 * d₁ + 16 - d₂ - d₃) := by
      rw [← zpow_natCast (q ^ d₁) 2, ← zpow_mul, ← zpow_natCast q 16, ← zpow_add₀ hq0,
        div_eq_mul_inv, mul_inv, ← zpow_neg q d₂, ← zpow_neg q d₃, ← mul_assoc, ← zpow_add₀ hq0,
        ← zpow_add₀ hq0]
      congr 1; push_cast; ring
    rw [mul_pow, hs_inv hs₁, one_mul]
    calc (q ^ d₁) ^ 2 * q ^ 16 / (HahnSeries.C s₂ * q ^ d₂ * (HahnSeries.C s₃ * q ^ d₃))
        = (HahnSeries.C s₂ * HahnSeries.C s₃)⁻¹ * ((q ^ d₁) ^ 2 * q ^ 16 / (q ^ d₂ * q ^ d₃)) := by
          ring
      _ = HahnSeries.C (s₂ * s₃) * q ^ (2 * d₁ + 16 - d₂ - d₃) := by rw [hC23, hq_exp]
  have halt_pow : (-1 : K⸨X⸩) ^ n * (HahnSeries.C (s₂ * s₃) : K⸨X⸩) ^ n =
      (HahnSeries.C (-s₂ * s₃) : K⸨X⸩) ^ n := by
    rw [← mul_zpow, show (-1 : K⸨X⸩) * HahnSeries.C (s₂ * s₃) = HahnSeries.C (-s₂ * s₃) by
      rw [show -s₂ * s₃ = -(s₂ * s₃) by ring, map_neg, map_mul, neg_one_mul]]
  have hnum : (-1 : K⸨X⸩) ^ n * (HahnSeries.C s₁ * q ^ d₁) *
      (q ^ 16) ^ (3 * n * (n + 1) / 2) *
      ((HahnSeries.C s₁ * q ^ d₁) ^ 2 * q ^ 16 /
        (HahnSeries.C s₂ * q ^ d₂ * (HahnSeries.C s₃ * q ^ d₃))) ^ n =
      HahnSeries.C s₁ * ((HahnSeries.C (-s₂ * s₃) : K⸨X⸩) ^ n *
        q ^ (24 * n ^ 2 + (40 + 2 * d₁ - d₂ - d₃) * n + d₁)) := by
    rw [hq16_pow (3 * n * (n + 1) / 2), htri, hrat, mul_zpow,
      show (q ^ (2 * d₁ + 16 - d₂ - d₃)) ^ n = q ^ ((2 * d₁ + 16 - d₂ - d₃) * n) by
        rw [← zpow_mul],
      show (-1 : K⸨X⸩) ^ n * (HahnSeries.C s₁ * q ^ d₁) * q ^ (24 * n ^ 2 + 24 * n) *
          (HahnSeries.C (s₂ * s₃) ^ n * q ^ ((2 * d₁ + 16 - d₂ - d₃) * n)) =
        HahnSeries.C s₁ * ((-1 : K⸨X⸩) ^ n * HahnSeries.C (s₂ * s₃) ^ n) *
          (q ^ d₁ * q ^ (24 * n ^ 2 + 24 * n) * q ^ ((2 * d₁ + 16 - d₂ - d₃) * n)) by ring,
      halt_pow, ← zpow_add₀ hq0, ← zpow_add₀ hq0, mul_assoc]
    congr 2; ring
  rw [hq16_pow n, hnum,
    show 1 + HahnSeries.C (-s₁) * q ^ (16 * n + d₁) =
      1 - HahnSeries.C s₁ * q ^ d₁ * q ^ (16 * n) by
      rw [map_neg, zpow_add₀ hq0]; ring,
    mul_div_assoc']

/-- Bridge from `maoChan1Sum0Family (q ^ (12 + 16 * k)) (-q ^ 22) (q ^ 16)` to
`rankMod4NegS0Family (1 - 4 * k) q`. -/
theorem maoChan1Sum0Family_pow16_eq_rankMod4NegS0 {K : Type*} [Field K] (k : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    maoChan1Sum0Family (q ^ (12 + 16 * k)) (-q ^ 22) (q ^ 16) =
      rankMod4NegS0Family (1 - 4 * k) q := by
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hb1 : q ^ (12 + 16 * k) ≠ 0 := zpow_ne_zero _ hq0
  have hb2 : -q ^ 22 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 22 hq0)
  ext m d; congr 1
  rw [maoChan1Sum0Family_apply hq16 hq16_0 hb1 hb2 m, rankMod4NegS0Family_apply _ hq hq0 m]
  by_cases hm : m = 0
  · simp [hm]
  · rw [ite_eq_right hm, ite_eq_right hm]
    have htri : 16 * (3 * m * (m + 1) / 2) = 24 * m ^ 2 + 24 * m := by
      have h2 : 2 ∣ 3 * m * (m + 1) := by
        rw [show 3 * m * (m + 1) = 3 * (m * (m + 1)) by ring]
        exact dvd_mul_of_dvd_right (Int.even_mul_succ_self m).two_dvd 3
      have h2eq : 2 * (3 * m * (m + 1) / 2) = 3 * m * (m + 1) := Int.mul_ediv_cancel' h2
      linarith
    have hq16_pow : ∀ u : ℤ, (q ^ 16) ^ u = q ^ (16 * u) := fun u ↦ by
      rw [← zpow_natCast q 16, ← zpow_mul]; congr 1
    have hrat : q ^ 16 / (q ^ (12 + 16 * k) * -q ^ 22) = (-1 : K⸨X⸩) * q ^ (-18 - 16 * k) := by
      rw [← zpow_natCast q 16, ← zpow_natCast q 22, mul_neg, div_neg, ← zpow_add₀ hq0,
        ← zpow_sub₀ hq0]
      simp only [Nat.cast_ofNat]; ring_nf
    rw [hq16_pow (3 * m * (m + 1) / 2), htri, hq16_pow m, hrat, mul_zpow,
      show (-1 : K⸨X⸩) ^ m * q ^ (24 * m ^ 2 + 24 * m) / (1 - q ^ (16 * m)) ^ 2 *
          ((-1 : K⸨X⸩) ^ m * (q ^ (-18 - 16 * k)) ^ m) =
        ((-1 : K⸨X⸩) ^ m * (-1 : K⸨X⸩) ^ m) * (q ^ (24 * m ^ 2 + 24 * m) *
          (q ^ (-18 - 16 * k)) ^ m) / (1 - q ^ (16 * m)) ^ 2 by ring,
      ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_mul, ← zpow_mul, ← zpow_add₀ hq0]
    congr 2; ring

private lemma finite_bilatLinearMod16Sq {K : Type*} [Field K] (sgn : K) (hsgn : sgn ≠ 0)
    (c : ℤ) {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (D : ℤ) :
    {n : ℤ | ¬ (D : WithTop ℤ) ≤
      (q ^ (16 * n + c) / (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2).orderTop}.Finite := by
  have hqo : 1 ≤ q.order := by have := (zero_lt_orderTop_iff hq0).mp hq; omega
  have hpow_ge : ∀ e : ℤ, ((e * q.order : ℤ) : WithTop ℤ) ≤ (q ^ e).orderTop := fun e ↦ by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero (zpow_ne_zero e hq0), order_zpow_of_ne_zero hq0]
  set M : ℕ := c.natAbs + D.natAbs + 10
  refine (Finset.Icc (-(M : ℤ)) M).finite_toSet.subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc] at hn ⊢; by_contra hnot
  have hMn : M < n.natAbs := by omega
  have h16ne : 16 * n + c ≠ 0 := by omega
  apply hn
  rcases lt_or_gt_of_ne h16ne with hneg | hpos
  · lift -(16 * n + c) to ℕ using (by omega) with k hk
    have hkpos : 0 < k := by omega
    have hkD : D ≤ (k : ℤ) := by
      have hc_abs : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) := by omega
      have hn_neg : (n.natAbs : ℤ) = -n := by omega
      omega
    have hu_pos : 0 < (HahnSeries.C sgn⁻¹ * q ^ k).orderTop := by
      have hs_ne : (HahnSeries.C sgn⁻¹ : K⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero (inv_ne_zero hsgn)
      have hord : 0 < (HahnSeries.C sgn⁻¹ * q ^ k).order := by
        rw [HahnSeries.order_mul hs_ne (pow_ne_zero k hq0), HahnSeries.order_C,
          zero_add, HahnSeries.order_pow, nsmul_eq_mul]; nlinarith
      exact (zero_lt_orderTop_iff (mul_ne_zero hs_ne (pow_ne_zero k hq0))).mpr hord
    have h1u : (1 + HahnSeries.C sgn⁻¹ * q ^ k).orderTop = 0 := by
      rw [show 1 + HahnSeries.C sgn⁻¹ * q ^ k = 1 - (-(HahnSeries.C sgn⁻¹ * q ^ k)) by ring]
      exact orderTop_one_sub_eq_zero (by rw [orderTop_neg]; exact hu_pos)
    have hne : 1 + HahnSeries.C sgn⁻¹ * q ^ k ≠ 0 := fun h0 ↦ by
      rw [h0, orderTop_zero] at h1u; exact WithTop.top_ne_zero h1u
    have hinv_sq : (((1 + HahnSeries.C sgn⁻¹ * q ^ k) ^ 2)⁻¹).orderTop = 0 := by
      have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero 2 hne))
      have hsq0 : ((1 + HahnSeries.C sgn⁻¹ * q ^ k) ^ 2).orderTop = 0 := by
        rw [sq, orderTop_mul, h1u, zero_add]
      rwa [orderTop_mul, hsq0, zero_add, orderTop_one] at hm
    have heq : q ^ (16 * n + c) / (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2 =
        HahnSeries.C (sgn ^ 2)⁻¹ * q ^ k / (1 + HahnSeries.C sgn⁻¹ * q ^ k) ^ 2 := by
      have hqkn : q ^ (16 * n + c) = (q ^ k)⁻¹ := by
        rw [show 16 * n + c = -(k : ℤ) by omega, zpow_neg, zpow_natCast]
      have hC : (HahnSeries.C sgn : K⸨X⸩) * HahnSeries.C sgn⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hsgn, map_one]
      have hCs : (HahnSeries.C (sgn ^ 2)⁻¹ : K⸨X⸩) * (HahnSeries.C sgn) ^ 2 = 1 := by
        rw [← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 2 hsgn), map_one]
      rw [hqkn]
      have hden_fac : 1 + HahnSeries.C sgn * (q ^ k)⁻¹ =
          (HahnSeries.C sgn * (q ^ k)⁻¹) * (1 + HahnSeries.C sgn⁻¹ * q ^ k) := by
        rw [mul_add, mul_one, mul_mul_mul_comm, hC, inv_mul_cancel₀ (pow_ne_zero k hq0),
          one_mul, add_comm]
      rw [hden_fac, mul_pow, mul_pow, inv_pow, div_mul_eq_div_div]
      have h1 : (q ^ k)⁻¹ / ((HahnSeries.C sgn) ^ 2 * ((q ^ k) ^ 2)⁻¹) =
          HahnSeries.C (sgn ^ 2)⁻¹ * q ^ k := by
        field_simp [HahnSeries.C_ne_zero hsgn, pow_ne_zero k hq0]
        rw [map_div₀, map_one, map_pow]
      rw [h1]
    rw [heq, div_eq_mul_inv, orderTop_mul, orderTop_mul, hinv_sq, add_zero]
    have hCs : (HahnSeries.C (sgn ^ 2)⁻¹ : K⸨X⸩).orderTop = 0 := by
      have hs2 : (sgn ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hsgn)
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero (HahnSeries.C_ne_zero hs2),
        HahnSeries.order_C, WithTop.coe_zero]
    rw [hCs, zero_add]
    have hDq : (D : WithTop ℤ) ≤ (((k : ℤ) * q.order : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_le_coe]; nlinarith
    exact hDq.trans (by simpa using hpow_ge k)
  · lift 16 * n + c to ℕ using hpos.le with k hk
    have hkpos : 0 < k := by omega
    have hkD : D ≤ (k : ℤ) := by
      have hc_abs : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) := by omega
      have hn_pos : (n.natAbs : ℤ) = n := by omega
      omega
    have hu_pos : 0 < (HahnSeries.C sgn * q ^ k).orderTop := by
      have hs_ne : (HahnSeries.C sgn : K⸨X⸩) ≠ 0 := HahnSeries.C_ne_zero hsgn
      have hord : 0 < (HahnSeries.C sgn * q ^ k).order := by
        rw [HahnSeries.order_mul hs_ne (pow_ne_zero k hq0), HahnSeries.order_C,
          zero_add, HahnSeries.order_pow, nsmul_eq_mul]; nlinarith
      exact (zero_lt_orderTop_iff (mul_ne_zero hs_ne (pow_ne_zero k hq0))).mpr hord
    have h1u : (1 + HahnSeries.C sgn * q ^ k).orderTop = 0 := by
      rw [show 1 + HahnSeries.C sgn * q ^ k = 1 - (-(HahnSeries.C sgn * q ^ k)) by ring]
      exact orderTop_one_sub_eq_zero (by rw [orderTop_neg]; exact hu_pos)
    have hne : 1 + HahnSeries.C sgn * q ^ k ≠ 0 := fun h0 ↦ by
      rw [h0, orderTop_zero] at h1u; exact WithTop.top_ne_zero h1u
    have hinv_sq : (((1 + HahnSeries.C sgn * q ^ k) ^ 2)⁻¹).orderTop = 0 := by
      have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero 2 hne))
      have hsq0 : ((1 + HahnSeries.C sgn * q ^ k) ^ 2).orderTop = 0 := by
        rw [sq, orderTop_mul, h1u, zero_add]
      rwa [orderTop_mul, hsq0, zero_add, orderTop_one] at hm
    rw [zpow_natCast, div_eq_mul_inv, orderTop_mul, hinv_sq, add_zero]
    have hDq : (D : WithTop ℤ) ≤ (((k : ℤ) * q.order : ℤ) : WithTop ℤ) := by
      rw [WithTop.coe_le_coe]; nlinarith
    exact hDq.trans (by simpa using hpow_ge k)

/-- Bilateral linear-exponent squared-denominator family:
$\sum_{n \in \mathbb{Z}} q^{16n + c} / (1 + \mathrm{sgn} \cdot q^{16n + c})^2$,
guarded to `0` unless `0 < q.orderTop ∧ q ≠ 0 ∧ sgn ≠ 0`. -/
noncomputable def bilatLinearMod16SqFamily {K : Type*} [Field K] (sgn : K) (c : ℤ)
    (q : K⸨X⸩) : HahnSeries.SummableFamily ℤ K ℤ := by
  classical exact (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ sgn ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ q ^ (16 * n + c) / (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)
      (finite_bilatLinearMod16Sq sgn h.2.2 c h.1 h.2.1) else 0)

/-- Pointwise evaluation of `bilatLinearMod16SqFamily`. -/
@[simp, grind =]
theorem bilatLinearMod16SqFamily_apply {K : Type*} [Field K] (sgn : K) (c : ℤ) {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hsgn : sgn ≠ 0) (n : ℤ) :
    bilatLinearMod16SqFamily sgn c q n =
      q ^ (16 * n + c) / (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2 := by
  classical
  change (if h : 0 < q.orderTop ∧ q ≠ 0 ∧ sgn ≠ 0 then
    summableFamilyOfOrderTopFinite
      (fun n ↦ q ^ (16 * n + c) / (1 + HahnSeries.C sgn * q ^ (16 * n + c)) ^ 2)
      (finite_bilatLinearMod16Sq sgn h.2.2 c h.1 h.2.1) else 0) n = _
  rw [dite_eq_left ⟨hq, hq0, hsgn⟩, summableFamilyOfOrderTopFinite_apply]

/-- Shift invariance `(c + 16 * k) ↔ c` of `bilatLinearMod16SqFamily`. -/
theorem bilatLinearMod16SqFamily_shift {K : Type*} [Field K] (sgn : K) (c k : ℤ)
    {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (hsgn : sgn ≠ 0) :
    (bilatLinearMod16SqFamily sgn (c + 16 * k) q).hsum =
      (bilatLinearMod16SqFamily sgn c q).hsum := by
  have heq : bilatLinearMod16SqFamily sgn (c + 16 * k) q =
      HahnSeries.SummableFamily.Equiv (Equiv.addRight (-k))
        (bilatLinearMod16SqFamily sgn c q) := by
    ext m d; congr 1
    rw [HahnSeries.SummableFamily.Equiv_toFun]
    have hs : (Equiv.addRight (-k)).symm m = m + k := by simp [Equiv.addRight]
    change bilatLinearMod16SqFamily sgn (c + 16 * k) q m =
      bilatLinearMod16SqFamily sgn c q ((Equiv.addRight (-k)).symm m)
    rw [hs, bilatLinearMod16SqFamily_apply sgn _ hq hq0 hsgn,
      bilatLinearMod16SqFamily_apply sgn _ hq hq0 hsgn,
      show 16 * (m + k) + c = 16 * m + (c + 16 * k) by ring]
  rw [heq, HahnSeries.SummableFamily.hsum_equiv]

/-- Cofinite order bound for `oneSidedSqFamily`. -/
theorem finite_oneSidedSq {K : Type*} [Field K] (q : K⸨X⸩) (hq : 0 < q.orderTop) (D : ℤ) :
    {n : ℕ | ¬ (D : WithTop ℤ) ≤
      (if n = 0 then (0 : K⸨X⸩) else q ^ n / (1 - q ^ n) ^ 2).orderTop}.Finite := by
  by_cases hq0 : q = 0
  · subst hq0
    refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hn0; rw [ite_eq_right hn0, zero_pow hn0] at hn; simp at hn
  · refine (Finset.range (D.toNat + 1)).finite_toSet.subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
    by_contra hnot
    have hn0 : n ≠ 0 := by omega
    have hqn_ord : ((n : ℤ) : WithTop ℤ) ≤ (q ^ n).orderTop := orderTop_pow_ge_nat hq0 hq n
    have hqn_pos : 0 < (q ^ n).orderTop :=
      (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < n)).trans_le hqn_ord
    have h1u : (1 - q ^ n).orderTop = 0 := orderTop_one_sub_eq_zero hqn_pos
    have h1u_ne : 1 - q ^ n ≠ 0 := fun h0 ↦ by
      rw [h0, orderTop_zero] at h1u; exact WithTop.top_ne_zero h1u
    have hinv : (((1 - q ^ n) ^ 2)⁻¹).orderTop = 0 := by
      have hm := congrArg HahnSeries.orderTop (mul_inv_cancel₀ (pow_ne_zero 2 h1u_ne))
      have hsq0 : ((1 - q ^ n) ^ 2).orderTop = 0 := by rw [sq, orderTop_mul, h1u, zero_add]
      rwa [orderTop_mul, hsq0, zero_add, orderTop_one] at hm
    apply hn; rw [ite_eq_right hn0, div_eq_mul_inv, orderTop_mul, hinv, add_zero]
    exact (WithTop.coe_le_coe.mpr (by omega : D ≤ n)).trans hqn_ord

/-- One-sided squared-denominator family $\sum_{n=1}^\infty q^n / (1 - q^n)^2$
(returning `0` at `n = 0`), guarded to `0` if `¬ 0 < q.orderTop`. -/
noncomputable def oneSidedSqFamily {K : Type*} [Field K] (q : K⸨X⸩) :
    HahnSeries.SummableFamily ℤ K ℕ := by
  classical exact (if hq : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ if n = 0 then 0 else q ^ n / (1 - q ^ n) ^ 2)
      (finite_oneSidedSq q hq) else 0)

/-- Pointwise evaluation of `oneSidedSqFamily` for `0 < q.orderTop`. -/
@[simp, grind =]
theorem oneSidedSqFamily_apply {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop) (n : ℕ) :
    oneSidedSqFamily q n = if n = 0 then 0 else q ^ n / (1 - q ^ n) ^ 2 := by
  classical
  change (if h : 0 < q.orderTop then
    summableFamilyOfOrderTopFinite (fun n ↦ if n = 0 then 0 else q ^ n / (1 - q ^ n) ^ 2)
      (finite_oneSidedSq q h) else 0) n = _
  rw [dite_eq_left hq, summableFamilyOfOrderTopFinite_apply]

/-- Evaluation of `oneSidedSqFamily` at `n = 0`. -/
theorem oneSidedSqFamily_zero {K : Type*} [Field K] (q : K⸨X⸩) : oneSidedSqFamily q 0 = 0 := by
  classical by_cases hq : 0 < q.orderTop
  · simp [oneSidedSqFamily_apply hq]
  · change (if h : 0 < q.orderTop then
      summableFamilyOfOrderTopFinite (fun n ↦ if n = 0 then 0 else q ^ n / (1 - q ^ n) ^ 2)
        (finite_oneSidedSq q h) else 0) 0 = 0
    rw [dite_eq_right hq]; simp

/-- Evaluation of `oneSidedSqFamily` at `1 ≤ n`. -/
theorem oneSidedSqFamily_apply_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {n : ℕ} (hn : 1 ≤ n) : oneSidedSqFamily q n = q ^ n / (1 - q ^ n) ^ 2 := by
  rw [oneSidedSqFamily_apply hq, ite_eq_right (by omega)]

/-- Relation `(maoChan1ZeroFamily q).hsum = (-2) * (oneSidedSqFamily q).hsum`. -/
theorem maoChan1ZeroFamily_hsum_eq_neg_two_mul_oneSidedSq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    (maoChan1ZeroFamily q).hsum = (-2 : K⸨X⸩) * (oneSidedSqFamily q).hsum := by
  rw [← HahnSeries.SummableFamily.hsum_smul]
  congr 1; ext n d; congr 1
  rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
    maoChan1ZeroFamily_apply hq n, oneSidedSqFamily_apply hq n]
  split_ifs with hn
  · ring
  · ring

private lemma hsum_int_split_nat {K : Type*} [Field K]
    (F : HahnSeries.SummableFamily ℤ K ℤ)
    (Fpos Fneg : HahnSeries.SummableFamily ℤ K ℕ)
    (hpos : ∀ n : ℕ, Fpos n = F (n : ℤ))
    (hneg : ∀ n : ℕ, Fneg n = F (-((n + 1 : ℕ) : ℤ))) :
    F.hsum = Fpos.hsum + Fneg.hsum := by
  ext d
  rw [HahnSeries.coeff_add, HahnSeries.SummableFamily.coeff_hsum,
    HahnSeries.SummableFamily.coeff_hsum, HahnSeries.SummableFamily.coeff_hsum]
  let S : Finset ℤ := (F.finite_co_support d).toFinset
  have hS : ∀ n : ℤ, n ∉ S → (F n).coeff d = 0 := fun n hn ↦ by
    by_contra hne; exact hn ((F.finite_co_support d).mem_toFinset.mpr hne)
  set B : ℕ := S.sup Int.natAbs + 1
  have hbound : ∀ n : ℤ, B ≤ n.natAbs → (F n).coeff d = 0 := fun n hn ↦ hS n fun hnS ↦ by
    have := Finset.le_sup (f := Int.natAbs) hnS; omega
  have hF_sum : ∑ᶠ n : ℤ, (F n).coeff d = ∑ n ∈ Finset.Icc (-(B : ℤ)) B, (F n).coeff d :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc]; by_contra hnot
      simp only [Function.mem_support, ne_eq] at hn
      exact hn (hbound n (by omega))
  have hP0 : ∑ᶠ n : ℕ, (Fpos n).coeff d = ∑ n ∈ Finset.range (B + 1), (Fpos n).coeff d :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hnot
      simp only [Function.mem_support, ne_eq] at hn
      rw [hpos n] at hn; exact hn (hbound (n : ℤ) (by omega))
  have hP_sum : ∑ᶠ n : ℕ, (Fpos n).coeff d =
      ∑ n ∈ Finset.range (B + 1), (F (n : ℤ)).coeff d := by
    rw [hP0]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hpos n]
  have hN0 : ∑ᶠ n : ℕ, (Fneg n).coeff d = ∑ n ∈ Finset.range B, (Fneg n).coeff d :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_range]; by_contra hnot
      simp only [Function.mem_support, ne_eq] at hn
      rw [hneg n] at hn; exact hn (hbound (-((n + 1 : ℕ) : ℤ)) (by omega))
  have hN_sum : ∑ᶠ n : ℕ, (Fneg n).coeff d =
      ∑ n ∈ Finset.range B, (F (-((n + 1 : ℕ) : ℤ))).coeff d := by
    rw [hN0]; exact Finset.sum_congr rfl fun n _ ↦ by rw [hneg n]
  let fPos : ℕ → ℤ := fun n ↦ (n : ℤ)
  let fNeg : ℕ → ℤ := fun n ↦ -((n + 1 : ℕ) : ℤ)
  have hfPos : ∀ a ∈ Finset.range (B + 1), ∀ b ∈ Finset.range (B + 1),
      fPos a = fPos b → a = b := fun a _ b _ h ↦ Nat.cast_inj.mp h
  have hfNeg : ∀ a ∈ Finset.range B, ∀ b ∈ Finset.range B, fNeg a = fNeg b → a = b :=
    fun a _ b _ h ↦ by dsimp [fNeg] at h; omega
  have hdisj : Disjoint ((Finset.range (B + 1)).image fPos) ((Finset.range B).image fNeg) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_image, Finset.mem_range, fPos, fNeg] at hz1 hz2
    rcases hz1 with ⟨a, _, rfl⟩; rcases hz2 with ⟨b, _, hb⟩; omega
  have hIcc : Finset.Icc (-(B : ℤ)) B =
      ((Finset.range (B + 1)).image fPos) ∪ ((Finset.range B).image fNeg) := by
    ext z
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range, fPos, fNeg]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases le_or_gt 0 z with hz | hz
      · left; exact ⟨z.toNat, by omega, Int.toNat_of_nonneg hz⟩
      · right; refine ⟨(-z - 1).toNat, by omega, ?_⟩
        rw [Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]; ring
    · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩) <;> omega
  rw [hF_sum, hIcc, Finset.sum_union hdisj, Finset.sum_image hfPos,
    Finset.sum_image hfNeg, hP_sum, hN_sum]

/-- Splitting `maoS2` at `Q = q ^ 16` into `Xlam` plus `bilatLinearMod16SqFamily` sums for
arbitrary shifts `k₁ k₂ : ℤ` and signs `s₁² = s₂² = 1`. -/
theorem maoS2_pow16_eq {K : Type*} [Field K] (s₁ s₂ : K) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (c₁ c₂ k₁ k₂ : ℤ) {q : K⸨X⸩} (hq : 0 < q.orderTop) (hq0 : q ≠ 0) :
    maoS2 (HahnSeries.C s₁ * q ^ (c₁ + 16 * k₁)) (HahnSeries.C s₂ * q ^ (c₂ + 16 * k₂))
        (q ^ 16) =
      Xlam (HahnSeries.C s₁ * q ^ (c₁ + 16 * k₁)) (q ^ 16) +
        Xlam (HahnSeries.C s₂ * q ^ (c₂ + 16 * k₂)) (q ^ 16) +
        HahnSeries.C s₁ * (bilatLinearMod16SqFamily (-s₁) c₁ q).hsum +
        HahnSeries.C s₂ * (bilatLinearMod16SqFamily (-s₂) c₂ q).hsum := by
  have hs_ne : ∀ {s : K}, s ^ 2 = 1 → s ≠ 0 := fun h h0 ↦ by
    rw [h0, sq, zero_mul] at h; exact one_ne_zero h.symm
  have hs1n := hs_ne hs₁; have hs2n := hs_ne hs₂
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  let b₁ : K⸨X⸩ := HahnSeries.C s₁ * q ^ (c₁ + 16 * k₁)
  let b₂ : K⸨X⸩ := HahnSeries.C s₂ * q ^ (c₂ + 16 * k₂)
  have hb1 : b₁ ≠ 0 := mul_ne_zero (HahnSeries.C_ne_zero hs1n) (zpow_ne_zero _ hq0)
  have hb2 : b₂ ≠ 0 := mul_ne_zero (HahnSeries.C_ne_zero hs2n) (zpow_ne_zero _ hq0)
  let Bpos : ∀ (s : K) (c : ℤ), s ≠ 0 → HahnSeries.SummableFamily ℤ K ℕ := fun s c hs ↦
    summableFamilyOfOrderTopFinite (fun n : ℕ ↦ bilatLinearMod16SqFamily (-s) c q (n : ℤ))
      fun D ↦ ((finite_bilatLinearMod16Sq (-s) (neg_ne_zero.mpr hs) c hq hq0 D).preimage
        fun a _ b _ h ↦ Int.ofNat.inj h).subset fun n hn ↦ by
          simpa only [Set.mem_ofPred_eq, Set.mem_preimage, Int.ofNat_eq_natCast,
            bilatLinearMod16SqFamily_apply (-s) c hq hq0 (neg_ne_zero.mpr hs)] using hn
  let Bneg : ∀ (s : K) (c : ℤ), s ≠ 0 → HahnSeries.SummableFamily ℤ K ℕ := fun s c hs ↦
    summableFamilyOfOrderTopFinite
      (fun n : ℕ ↦ bilatLinearMod16SqFamily (-s) c q (-((n + 1 : ℕ) : ℤ)))
      fun D ↦ ((finite_bilatLinearMod16Sq (-s) (neg_ne_zero.mpr hs) c hq hq0 D).preimage
        fun a _ b _ h ↦ by
          have : ((a + 1 : ℕ) : ℤ) = ((b + 1 : ℕ) : ℤ) := neg_inj.mp h; omega).subset
        fun n hn ↦ by
          simpa only [Set.mem_ofPred_eq, Set.mem_preimage,
            bilatLinearMod16SqFamily_apply (-s) c hq hq0 (neg_ne_zero.mpr hs)] using hn
  have hB_split : ∀ (s : K) (c : ℤ) (hs : s ≠ 0),
      (bilatLinearMod16SqFamily (-s) c q).hsum = (Bpos s c hs).hsum + (Bneg s c hs).hsum :=
    fun s c hs ↦ hsum_int_split_nat (bilatLinearMod16SqFamily (-s) c q)
      (Bpos s c hs) (Bneg s c hs)
      (fun n ↦ summableFamilyOfOrderTopFinite_apply _ _ n)
      (fun n ↦ summableFamilyOfOrderTopFinite_apply _ _ n)
  have hbranch : ∀ (s : K) (hs : s ^ 2 = 1) (d : ℤ) (n : ℕ),
      let b : K⸨X⸩ := HahnSeries.C s * q ^ d
      (2 * b * (q ^ 16) ^ n - b ^ 2 * (q ^ 16) ^ (2 * n)) / (1 - b * (q ^ 16) ^ n) ^ 2 +
          (q ^ 16) ^ (2 * n + 2) / b ^ 2 / (1 - (q ^ 16) ^ (n + 1) / b) ^ 2 =
        (geomLambertFamily b (q ^ 16) n - geomLambertFamily (q ^ 16 / b) (q ^ 16) n) +
          (HahnSeries.C s * Bpos s d (hs_ne hs) n +
            HahnSeries.C s * Bneg s d (hs_ne hs) n) := by
    intro s hs d n b
    have hsn := hs_ne hs
    have hC2 : (HahnSeries.C s : K⸨X⸩) ^ 2 = 1 := by rw [← map_pow, hs, map_one]
    have hq16_pow : ∀ m : ℤ, (q ^ 16) ^ m = q ^ (16 * m) := fun m ↦ by
      rw [← zpow_natCast q 16, ← zpow_mul]; congr 1
    let u : K⸨X⸩ := b * (q ^ 16) ^ n
    have hu_eq : u = HahnSeries.C s * q ^ (16 * (n : ℤ) + d) := by
      dsimp [u, b]; rw [← zpow_natCast (q ^ 16) n, hq16_pow, mul_assoc, ← zpow_add₀ hq0]
      congr 2; ring
    have hBp : HahnSeries.C s * Bpos s d hsn n = u / (1 - u) ^ 2 := by
      change HahnSeries.C s * bilatLinearMod16SqFamily (-s) d q (n : ℤ) = u / (1 - u) ^ 2
      rw [bilatLinearMod16SqFamily_apply (-s) d hq hq0 (neg_ne_zero.mpr hsn), hu_eq, map_neg]
      rw [show 1 + -HahnSeries.C s * q ^ (16 * (n : ℤ) + d) =
          1 - HahnSeries.C s * q ^ (16 * (n : ℤ) + d) by ring]; ring
    let v : K⸨X⸩ := (q ^ 16) ^ (n + 1) / b
    have hv0 : v ≠ 0 := div_ne_zero (pow_ne_zero _ hq16_0)
      (mul_ne_zero (HahnSeries.C_ne_zero hsn) (zpow_ne_zero _ hq0))
    have hv_inv : v⁻¹ = HahnSeries.C s * q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d) := by
      dsimp [v, b]; rw [inv_div, ← zpow_natCast (q ^ 16) (n + 1), hq16_pow, div_eq_mul_inv,
        mul_assoc, ← zpow_neg, ← zpow_add₀ hq0]
      congr 2; push_cast; ring
    have hBn : HahnSeries.C s * Bneg s d hsn n = v⁻¹ / (1 - v⁻¹) ^ 2 := by
      change HahnSeries.C s * bilatLinearMod16SqFamily (-s) d q (-((n + 1 : ℕ) : ℤ)) =
        v⁻¹ / (1 - v⁻¹) ^ 2
      rw [bilatLinearMod16SqFamily_apply (-s) d hq hq0 (neg_ne_zero.mpr hsn)]
      have hCn : (HahnSeries.C s : K⸨X⸩) * q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d) = v⁻¹ :=
        hv_inv.symm
      rw [map_neg, show HahnSeries.C s * (q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d) /
          (1 + -HahnSeries.C s * q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d)) ^ 2) =
          (HahnSeries.C s * q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d)) /
            (1 - HahnSeries.C s * q ^ (16 * (-((n + 1 : ℕ) : ℤ)) + d)) ^ 2 by ring, hCn]
    have ht1 : (2 * u - u ^ 2) / (1 - u) ^ 2 = u / (1 - u) + u / (1 - u) ^ 2 := by
      by_cases h1u : 1 - u = 0
      · simp [h1u]
      · have h1u2 := pow_ne_zero 2 h1u; field_simp [h1u, h1u2]; ring
    have ht2 : v ^ 2 / (1 - v) ^ 2 = -(v / (1 - v)) + v⁻¹ / (1 - v⁻¹) ^ 2 := by
      by_cases h1v : 1 - v = 0
      · have hv1 : v = 1 := (sub_eq_zero.mp h1v).symm
        simp [hv1]
      · have hvi_eq : 1 - v⁻¹ = -(1 - v) / v := by field_simp [hv0]; ring
        have h1v2 := pow_ne_zero 2 h1v
        rw [hvi_eq]; field_simp [hv0, h1v, h1v2]; ring
    have hv_pow : v ^ 2 = (q ^ 16) ^ (2 * n + 2) / b ^ 2 := by
      dsimp [v]; rw [div_pow, ← pow_mul]; congr 2; ring
    have hu_pow : u ^ 2 = b ^ 2 * (q ^ 16) ^ (2 * n) := by
      dsimp [u]; rw [mul_pow, ← pow_mul, mul_comm n 2]
    have hL1 : geomLambertFamily b (q ^ 16) n = u / (1 - u) := by
      rw [geomLambertFamily_apply _ hq16]
    have hL2 : geomLambertFamily (q ^ 16 / b) (q ^ 16) n = v / (1 - v) := by
      rw [geomLambertFamily_apply _ hq16, show q ^ 16 / b * (q ^ 16) ^ n = v by
        dsimp [v]; rw [pow_succ']; ring]
    rw [hL1, hL2, hBp, hBn, ← hv_pow, ← hu_pow]
    dsimp only [u, v] at ht1 ht2 ⊢
    rw [show (2 * b * (q ^ 16) ^ n - (b * (q ^ 16) ^ n) ^ 2) / (1 - b * (q ^ 16) ^ n) ^ 2 =
        (2 * (b * (q ^ 16) ^ n) - (b * (q ^ 16) ^ n) ^ 2) / (1 - b * (q ^ 16) ^ n) ^ 2 by ring]
    linear_combination ht1 + ht2
  have hfam : maoS2Family b₁ b₂ (q ^ 16) =
      (geomLambertFamily b₁ (q ^ 16) - geomLambertFamily (q ^ 16 / b₁) (q ^ 16)) +
      (geomLambertFamily b₂ (q ^ 16) - geomLambertFamily (q ^ 16 / b₂) (q ^ 16)) +
      ((HahnSeries.C s₁ : K⸨X⸩) • Bpos s₁ (c₁ + 16 * k₁) hs1n +
        (HahnSeries.C s₁ : K⸨X⸩) • Bneg s₁ (c₁ + 16 * k₁) hs1n) +
      ((HahnSeries.C s₂ : K⸨X⸩) • Bpos s₂ (c₂ + 16 * k₂) hs2n +
        (HahnSeries.C s₂ : K⸨X⸩) • Bneg s₂ (c₂ + 16 * k₂) hs2n) := by
    ext n d; congr 1
    simp only [HahnSeries.SummableFamily.add_apply, HahnSeries.SummableFamily.sub_apply,
      HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul]
    rw [maoS2Family_apply hq16 hb1 hb2 n]
    have hb_1 := hbranch s₁ hs₁ (c₁ + 16 * k₁) n
    have hb_2 := hbranch s₂ hs₂ (c₂ + 16 * k₂) n
    dsimp only at hb_1 hb_2
    change (2 * b₁ * (q ^ 16) ^ n - b₁ ^ 2 * (q ^ 16) ^ (2 * n)) / (1 - b₁ * (q ^ 16) ^ n) ^ 2 +
        (q ^ 16) ^ (2 * n + 2) / b₁ ^ 2 / (1 - (q ^ 16) ^ (n + 1) / b₁) ^ 2 +
      (2 * b₂ * (q ^ 16) ^ n - b₂ ^ 2 * (q ^ 16) ^ (2 * n)) / (1 - b₂ * (q ^ 16) ^ n) ^ 2 +
        (q ^ 16) ^ (2 * n + 2) / b₂ ^ 2 / (1 - (q ^ 16) ^ (n + 1) / b₂) ^ 2 = _
    linear_combination hb_1 + hb_2
  rw [maoS2_def, hfam, HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_add,
    HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_add,
    HahnSeries.SummableFamily.hsum_add, HahnSeries.SummableFamily.hsum_sub,
    HahnSeries.SummableFamily.hsum_sub, HahnSeries.SummableFamily.hsum_smul,
    HahnSeries.SummableFamily.hsum_smul, HahnSeries.SummableFamily.hsum_smul,
    HahnSeries.SummableFamily.hsum_smul, ← Xlam_eq_sub_geom hq16 hb1,
    ← Xlam_eq_sub_geom hq16 hb2, ← mul_add, ← hB_split s₁ (c₁ + 16 * k₁) hs1n,
    ← mul_add, ← hB_split s₂ (c₂ + 16 * k₂) hs2n,
    bilatLinearMod16SqFamily_shift (-s₁) c₁ k₁ hq hq0 (neg_ne_zero.mpr hs1n),
    bilatLinearMod16SqFamily_shift (-s₂) c₂ k₂ hq hq0 (neg_ne_zero.mpr hs2n)]

/-- Nonvanishing `qBracket (s * q ^ k) (q ^ 16) ≠ 0` when `s = ±1` and `¬ 16 ∣ k`. -/
theorem qBracket_pm_zpow_ne_zero_of_not_dvd {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {s : K⸨X⸩} (hs : s = 1 ∨ s = -1)
    {k : ℤ} (hnd : ¬ (16 : ℤ) ∣ k) :
    qBracket (s * q ^ k) (q ^ 16) ≠ 0 := by
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  exact (qBracket_ne_zero_iff (pm_zpow_ne_zero hq0 hs k) (pow_ne_zero 16 hq0) hq16).mpr
    (pm_zpow_ne_zpow_mod hq0 hq hs hnd)

/-- Nonvanishing `qBracket (-q ^ k) (q ^ 16) ≠ 0` for all `k : ℤ` when `(2 : K) ≠ 0`. -/
theorem qBracket_neg_zpow_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℤ) :
    qBracket (-q ^ k) (q ^ 16) ≠ 0 := by
  have hq16 : 0 < (q ^ 16).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 16)).trans_le (orderTop_pow_ge_nat hq0 hq 16)
  exact (qBracket_ne_zero_iff (neg_ne_zero.mpr (zpow_ne_zero k hq0)) (pow_ne_zero 16 hq0) hq16).mpr
    (neg_zpow_ne_zpow_self h2 hq0 hq (by omega : 0 < 16))

private lemma qBracket_pm_two_mul_six {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) :
    qBracket (s * q ^ 2) (q ^ 16) * qBracket (s * q ^ 6) (q ^ 16) =
      qPochInf (s * q ^ 2) (q ^ 4) := by
  have hq4_pos : 0 < (q ^ 4).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 4)).trans_le (orderTop_pow_ge_nat hq0 hq 4)
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  rw [qPochInf_mod_split (s * q ^ 2) hq4_pos (by omega : 0 < 4)]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [show (q ^ 4) ^ 4 = q ^ 16 by ring, pow_zero, pow_one, mul_one,
    show s * q ^ 2 * q ^ 4 = s * q ^ 6 by ring,
    show s * q ^ 2 * (q ^ 4) ^ 2 = s * q ^ 10 by ring,
    show s * q ^ 2 * (q ^ 4) ^ 3 = s * q ^ 14 by ring,
    qBracket_def, qBracket_def,
    show q ^ 16 / (s * q ^ 2) = s * q ^ 14 by
      rw [div_eq_iff (mul_ne_zero hs0 (pow_ne_zero 2 hq0)), mul_mul_mul_comm, hs2, one_mul,
        ← pow_add],
    show q ^ 16 / (s * q ^ 6) = s * q ^ 10 by
      rw [div_eq_iff (mul_ne_zero hs0 (pow_ne_zero 6 hq0)), mul_mul_mul_comm, hs2, one_mul,
        ← pow_add]]
  ring

private lemma jSeries_two_sq_mod16 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    jSeries 2 q ^ 2 =
      qBracket (q ^ 2) (q ^ 16) ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 2 *
        qBracket (q ^ 6) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) * jSeries 16 q ^ 2 := by
  have hq2_pos : 0 < (q ^ 2).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 2)).trans_le (orderTop_pow_ge_nat hq0 hq 2)
  have hj2_1 : jSeries 2 q =
      qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) *
        qPochInf (q ^ 8) (q ^ 16) * jSeries 16 q := by
    rw [jSeries_def, qPochInf_mod_split (q ^ 2) hq2_pos (by omega : 0 < 8)]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [show (q ^ 2) ^ 8 = q ^ 16 by ring, pow_zero, mul_one, pow_one,
      show q ^ 2 * q ^ 2 = q ^ 4 by ring, show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring,
      show q ^ 2 * (q ^ 2) ^ 3 = q ^ 8 by ring, show q ^ 2 * (q ^ 2) ^ 4 = q ^ 10 by ring,
      show q ^ 2 * (q ^ 2) ^ 5 = q ^ 12 by ring, show q ^ 2 * (q ^ 2) ^ 6 = q ^ 14 by ring,
      show q ^ 2 * (q ^ 2) ^ 7 = q ^ 16 by ring, ← jSeries_def 16 q,
      qBracket_def, qBracket_def, qBracket_def,
      show q ^ 16 / q ^ 2 = q ^ 14 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add],
      show q ^ 16 / q ^ 4 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add],
      show q ^ 16 / q ^ 6 = q ^ 10 by rw [div_eq_iff (pow_ne_zero 6 hq0), ← pow_add]]
    ring
  have hb8_eq : qBracket (q ^ 8) (q ^ 16) = qPochInf (q ^ 8) (q ^ 16) ^ 2 := by
    rw [qBracket_def, show q ^ 16 / q ^ 8 = q ^ 8 by
      rw [div_eq_iff (pow_ne_zero 8 hq0), ← pow_add], sq]
  rw [hj2_1, hb8_eq]; ring

/-- Reciprocal `\eqref{j1}` identity shared by Lemma 3.3:
`[q^4; q^{16}]_\infty (q / [-q^6; q^{16}]_\infty - 1 / [-q^2; q^{16}]_\infty) = -J_1 / J_{16}`. -/
theorem qBracket_four_mul_j1_recip {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    qBracket (q ^ 4) (q ^ 16) *
        (q / qBracket (-q ^ 6) (q ^ 16) - 1 / qBracket (-q ^ 2) (q ^ 16)) =
      -(jSeries 1 q / jSeries 16 q) := by
  have hq4_pos : 0 < (q ^ 4).orderTop :=
    (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 4)).trans_le (orderTop_pow_ge_nat hq0 hq 4)
  have hbm2 : qBracket (-q ^ 2) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (s := -1) (Or.inr rfl)
      (by decide : ¬ (16 : ℤ) ∣ 2)
  have hbm6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_zpow_ne_zero_of_not_dvd hq0 hq (s := -1) (Or.inr rfl)
      (by decide : ¬ (16 : ℤ) ∣ 6)
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hj16 : jSeries 16 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hpos_prod : qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) =
      qPochInf (q ^ 2) (q ^ 4) := by
    simpa using qBracket_pm_two_mul_six hq0 hq (s := 1) (Or.inl rfl)
  have hneg_prod : qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) =
      qPochInf (-q ^ 2) (q ^ 4) := by
    simpa using qBracket_pm_two_mul_six hq0 hq (s := -1) (Or.inr rfl)
  have hb4_eq : qPochInf (q ^ 4) (q ^ 8) = qBracket (q ^ 4) (q ^ 16) := by
    have hq8_pos : 0 < (q ^ 8).orderTop :=
      (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < 8)).trans_le (orderTop_pow_ge_nat hq0 hq 8)
    rw [qPochInf_even_odd_split (q ^ 4) hq8_pos, show (q ^ 8) ^ 2 = q ^ 16 by ring,
      show q ^ 4 * q ^ 8 = q ^ 12 by ring, qBracket_def,
      show q ^ 16 / q ^ 4 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add]]
  have hb4_prod : qBracket (q ^ 4) (q ^ 16) =
      qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) *
        (qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16)) := by
    have hprod := (qPochInf_mul_qPochInf_neg (q ^ 2) hq4_pos).symm
    rw [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 4) ^ 2 = q ^ 8 by ring] at hprod
    rw [hpos_prod, hneg_prod, ← hb4_eq]; exact hprod
  have hj2sq := jSeries_two_sq_mod16 hq0 hq
  have hj1 := q_mul_bracket_neg_two_sub_neg_six hq
  calc qBracket (q ^ 4) (q ^ 16) *
        (q / qBracket (-q ^ 6) (q ^ 16) - 1 / qBracket (-q ^ 2) (q ^ 16))
      = qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) *
          (q * qBracket (-q ^ 2) (q ^ 16) - qBracket (-q ^ 6) (q ^ 16)) := by
        rw [hb4_prod]; field_simp [hbm2, hbm6]
    _ = -(qBracket (q ^ 2) (q ^ 16) ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 2 *
            qBracket (q ^ 6) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
            jSeries 16 q ^ 2 / jSeries 2 q ^ 2) * (jSeries 1 q / jSeries 16 q) := by
        rw [hj1]; field_simp [hj2, hj16]
    _ = -(jSeries 1 q / jSeries 16 q) := by
        rw [← hj2sq, div_self (pow_ne_zero 2 hj2), neg_one_mul]

end Bridges

end Papers.arxiv_2307_09853
