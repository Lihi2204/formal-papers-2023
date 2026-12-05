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

public import Papers.arxiv_2310_14869.Periodicity

/-!
# Numerical Examples, Tables 1–10, and Errata Witnesses

This module formalizes all concrete numerical examples and tables from Sections 1 and 3 of
Belhadef and Esbelin, *Periodicity of $p$-adic Expansion of Rational Number* (`arXiv:2310.14869v1`),
together with compiling counterexamples to the three source discrepancies documented in
`README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2310_14869.example_neg_half_padic3`,
  `Papers.arxiv_2310_14869.example_eleven_fifths_padic3`,
  `Papers.arxiv_2310_14869.example_213_sevenths_padic5`: Section 1 introductory $p$-adic digit
  expansions of $-1/2 \in \mathbb{Q}_3$, $11/5 \in \mathbb{Q}_3$, and $213/7 \in \mathbb{Q}_5$.
- `Papers.arxiv_2310_14869.example_table1` through `Papers.arxiv_2310_14869.example_table5`:
  Section 3, Example 3.2, Tables 1–5 ($p = 3$).
- `Papers.arxiv_2310_14869.example_table6` through `Papers.arxiv_2310_14869.example_table10`:
  Section 3, Example 3.4, Tables 6–10 ($p = 2$).
- `Papers.arxiv_2310_14869.erratum_main_theorem_case2_2_counterexample`,
  `Papers.arxiv_2310_14869.erratum_corollary_two_case2_2_counterexample`,
  `Papers.arxiv_2310_14869.erratum_table4_counterexample`: compiling counterexamples to the
  unrepaired strict/inclusive inequalities in Case 2.2 and the omitted $\beta_2 = 13$ entry in
  Table 4.

## Source correspondence

- `main.tex`:
  - Section 1, examples (lines 107–113): `example_neg_half_padic3`,
    `example_eleven_fifths_padic3`, `example_213_sevenths_padic5`.
  - Section 3, Example 3.2, Tables 1–5 (lines 398–473): `example_table1`, `example_table2`,
    `example_table3`, `example_table4`, `example_table5`.
  - Section 3, Example 3.4, Tables 6–10 (lines 521–595): `example_table6`, `example_table7`,
    `example_table8`, `example_table9`, `example_table10`.

## Formalization Notes

See `README.md#formalization-notes` for full details:
1. Section 3, Main Theorem 3.1, Case 2.2 (line 276) writes $d < |\beta_i| < c$ for
   $0 \le i < m + 1$, which fails at $i = 0$ because $\beta_0 = c > 0$ gives $|\beta_0| = c$.
2. Section 3, Corollary 3.3, Cas 2.2 (line 505) writes $0 \le |\beta_i| \le d$ for
   $m + 1 \le i$, which fails at $i = m + 1$ for $p = 2, c = 11, d = 3$ ($m = 0$,
   $|\beta_1| = 4 > 3$).
3. Section 3, Example 3.2, Table 4 (line 454) omits $\beta_2 = 13$ from the $\beta_k$ row for
   $(p, c, d) = (3, 124, 7)$ and shifts subsequent $\beta$-entries left, listing $\beta_2 = 2$.
-/

public section

namespace Papers.arxiv_2310_14869

open Padic

section Examples

/-! ### Concrete $p$-adic examples and errata witnesses -/

private lemma ratStep_eq {p : ℕ} [hp : Fact p.Prime] {c d i a : ℕ} {b b' : ℤ}
    (hb : ratRemainder p c d i = b) (hd0 : (d : ZMod p) ≠ 0) (ha : a < p)
    (hdiv : b - (a : ℤ) * (d : ℤ) = (p : ℤ) * b') :
    ratDigit p c d i = a ∧ ratRemainder p c d (i + 1) = b' := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hmod : ((b - (a : ℤ) * (d : ℤ) : ℤ) : ZMod p) = 0 := by
    rw [hdiv]
    push_cast
    simp
  have hbz : (b : ZMod p) = (a : ZMod p) * (d : ZMod p) := sub_eq_zero.mp (by simpa using hmod)
  have hdig : ratDigit p c d i = a := by
    rw [ratDigit_def, hb, hbz, mul_assoc, mul_inv_cancel₀ hd0, mul_one, ZMod.val_natCast,
      Nat.mod_eq_of_lt ha]
  refine ⟨hdig, ?_⟩
  rw [ratRemainder_succ, hdig, hb, hdiv]
  exact Int.mul_ediv_cancel_left b' (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- In $\mathbb{Q}_3$, $-1 / 2$ has constant digit $1$ for all $n \ge 0$ (and $0$ for $n < 0$) and
has purely periodic canonical Laurent base-$3$ digits. -/
theorem example_neg_half_padic3 :
    (∀ n : ℤ, (-1 / 2 : ℚ_[3]).digit n = if n < 0 then 0 else 1) ∧
      (-1 / 2 : ℚ_[3]).HasPurelyPeriodicDigits := by
  have hsum : HasSum (fun k : ℕ ↦ (1 : ℚ_[3]) * (3 : ℚ_[3]) ^ ((0 : ℤ) + (k : ℤ)))
      (-1 / 2 : ℚ_[3]) := by
    have hnorm3 : ‖(3 : ℚ_[3])‖ < 1 := by
      have hp3 : ‖((3 : ℕ) : ℚ_[3])‖ = (3 : ℝ)⁻¹ := Padic.norm_p (p := 3)
      norm_num at hp3
      linarith
    have hgeom : HasSum (fun k : ℕ ↦ (3 : ℚ_[3]) ^ k) ((1 - (3 : ℚ_[3]))⁻¹) :=
      hasSum_geometric_of_norm_lt_one hnorm3
    have heq : (1 - (3 : ℚ_[3]))⁻¹ = (-1 / 2 : ℚ_[3]) := by norm_num
    rw [heq] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    rw [zero_add, zpow_natCast, one_mul]
  have hdig := digit_eq_of_hasSum_from (p := 3) (fun _ ↦ by norm_num) hsum
  have hall : ∀ n : ℤ, (-1 / 2 : ℚ_[3]).digit n = if n < 0 then 0 else 1 := by
    intro n
    by_cases hn : n < 0
    · rw [ite_eq_left hn]; exact hdig.1 n hn
    · push Not at hn
      rw [ite_eq_right (not_lt.mpr hn)]
      have hn_eq : n = (0 : ℤ) + ((n.toNat : ℕ) : ℤ) := by omega
      rw [hn_eq, hdig.2]
  have hval : (-1 / 2 : ℚ_[3]).valuation = 0 := by
    have hnorm : ‖(-1 / 2 : ℚ_[3])‖ = 1 := by
      rw [show (-1 / 2 : ℚ_[3]) = -(2 : ℚ_[3])⁻¹ by ring, norm_neg, norm_inv]
      have h2 : ‖(2 : ℚ_[3])‖ = 1 := by
        rw [Padic.norm_eq_zpow_neg_valuation (by norm_num)]
        have hv : (2 : ℚ_[3]).valuation = 0 := by
          rw [show (2 : ℚ_[3]) = ((2 : ℕ) : ℚ_[3]) by norm_num, Padic.valuation_natCast,
            multiplicity_eq_zero_of_not_dvd (by norm_num), Nat.cast_zero]
        rw [hv, neg_zero, zpow_zero]
      rw [h2, inv_one]
    have hne : (-1 / 2 : ℚ_[3]) ≠ 0 := by norm_num
    rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm
    have h3pow : ((3 : ℝ) ^ (-(-1 / 2 : ℚ_[3]).valuation)) = (3 : ℝ) ^ (0 : ℤ) := by
      simpa using hnorm
    exact neg_eq_zero.mp ((zpow_right_injective₀ (by norm_num) (by norm_num)) h3pow)
  refine ⟨hall, ?_⟩
  rw [hasPurelyPeriodicDigits_iff]
  refine ⟨1, le_rfl, fun n ↦ ?_⟩
  rw [hval, hall, hall, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- In $\mathbb{Q}_3$, $11 / 5$ has first ten digits `[1, 1, 1, 2, 1, 0, 1, 2, 1, 0]` and periodic
digit block `[1, 2, 1, 0]` of period $4$ starting at index $2$. -/
theorem example_eleven_fifths_padic3 :
    ((List.range 10).map (fun i : ℕ ↦ ((11 : ℚ_[3]) / 5).digit i)) =
      [1, 1, 1, 2, 1, 0, 1, 2, 1, 0] ∧
      (∀ n : ℕ, n ≥ 2 → ((11 : ℚ_[3]) / 5).digit (n + 4) = ((11 : ℚ_[3]) / 5).digit n) := by
  have hd0 : ((5 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 0) (a := 1) (b := 11) (b' := 2)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 1) (a := 1) (b := 2) (b' := -1)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 2) (a := 1) (b := -1) (b' := -2)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 3) (a := 2) (b := -2) (b' := -4)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 4) (a := 1) (b := -4) (b' := -3)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 11) (d := 5) (i := 5) (a := 0) (b := -3) (b' := -1)
    s4.2 hd0 (by omega) (by norm_num)
  have hcop : Nat.Coprime 5 3 := by decide
  have hper : ∀ n ≥ 2, ratDigit 3 11 5 (n + 4) = ratDigit 3 11 5 n :=
    ratDigit_periodic_of_ratRemainder_eq (s5.2.trans s1.2.symm)
  have hdig : ∀ i : ℕ, ((11 : ℚ_[3]) / 5).digit i = ratDigit 3 11 5 i := fun i ↦ by
    simpa using digit_div_eq_ratDigit (p := 3) (c := 11) (d := 5) hcop i
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, hdig, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1,
      hper 2 (by omega), hper 3 (by omega), hper 4 (by omega), hper 5 (by omega)]
  · have h1 : ((n + 4 : ℕ) : ℤ) = (n : ℤ) + 4 := by push_cast; rfl
    rw [← h1, hdig (n + 4), hdig n]
    exact hper n hn

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- In $\mathbb{Q}_5$, $213 / 7$ has first fifteen digits
`[4, 1, 3, 1, 4, 2, 3, 0, 2, 1, 4, 2, 3, 0, 2]` and periodic digit block `[1, 4, 2, 3, 0, 2]` of
period $6$ starting at index $3$. -/
theorem example_213_sevenths_padic5 :
    ((List.range 15).map (fun i : ℕ ↦ ((213 : ℚ_[5]) / 7).digit i)) =
      [4, 1, 3, 1, 4, 2, 3, 0, 2, 1, 4, 2, 3, 0, 2] ∧
      (∀ n : ℕ, n ≥ 3 → ((213 : ℚ_[5]) / 7).digit (n + 6) = ((213 : ℚ_[5]) / 7).digit n) := by
  have hd0 : ((7 : ℕ) : ZMod 5) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 0) (a := 4) (b := 213) (b' := 37)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 1) (a := 1) (b := 37) (b' := 6)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 2) (a := 3) (b := 6) (b' := -3)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 3) (a := 1) (b := -3) (b' := -2)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 4) (a := 4) (b := -2) (b' := -6)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 5) (a := 2) (b := -6) (b' := -4)
    s4.2 hd0 (by omega) (by norm_num)
  have s6 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 6) (a := 3) (b := -4) (b' := -5)
    s5.2 hd0 (by omega) (by norm_num)
  have s7 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 7) (a := 0) (b := -5) (b' := -1)
    s6.2 hd0 (by omega) (by norm_num)
  have s8 := ratStep_eq (p := 5) (c := 213) (d := 7) (i := 8) (a := 2) (b := -1) (b' := -3)
    s7.2 hd0 (by omega) (by norm_num)
  have hcop : Nat.Coprime 7 5 := by decide
  have hper : ∀ n ≥ 3, ratDigit 5 213 7 (n + 6) = ratDigit 5 213 7 n :=
    ratDigit_periodic_of_ratRemainder_eq (s8.2.trans s2.2.symm)
  have hdig : ∀ i : ℕ, ((213 : ℚ_[5]) / 7).digit i = ratDigit 5 213 7 i := fun i ↦ by
    simpa using digit_div_eq_ratDigit (p := 5) (c := 213) (d := 7) hcop i
  refine ⟨?_, fun n hn ↦ ?_⟩
  · simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
      List.nil_append, List.cons_append, hdig, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1,
      s8.1, hper 3 (by omega), hper 4 (by omega), hper 5 (by omega), hper 6 (by omega),
      hper 7 (by omega), hper 8 (by omega)]
  · have h1 : ((n + 6 : ℕ) : ℤ) = (n : ℤ) + 6 := by push_cast; rfl
    rw [← h1, hdig (n + 6), hdig n]
    exact hper n hn

private lemma list_range16_eq {α : Type*} (f : ℕ → α)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 : α)
    (h0 : f 0 = v0) (h1 : f 1 = v1) (h2 : f 2 = v2) (h3 : f 3 = v3)
    (h4 : f 4 = v4) (h5 : f 5 = v5) (h6 : f 6 = v6) (h7 : f 7 = v7)
    (h8 : f 8 = v8) (h9 : f 9 = v9) (h10 : f 10 = v10) (h11 : f 11 = v11)
    (h12 : f 12 = v12) (h13 : f 13 = v13) (h14 : f 14 = v14) (h15 : f 15 = v15) :
    (List.range 16).map f =
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

/-- Rational-expansion digits and remainders ($0 \le k \le 15$) for $p = 3, c = 7, d = 11$
($c < d$, period $5$ from $k = 1$). -/
theorem example_table1 :
    (List.range 16 |>.map (ratDigit 3 7 11)) = [2, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1, 2, 0, 0, 1, 1] ∧
      (List.range 16 |>.map (ratRemainder 3 7 11)) =
        [7, -5, -9, -3, -1, -4, -5, -9, -3, -1, -4, -5, -9, -3, -1, -4] := by
  have hd0 : ((11 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 0) (a := 2) (b := 7) (b' := -5)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 1) (a := 2) (b := -5) (b' := -9)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 2) (a := 0) (b := -9) (b' := -3)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 3) (a := 0) (b := -3) (b' := -1)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 4) (a := 1) (b := -1) (b' := -4)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 7) (d := 11) (i := 5) (a := 1) (b := -4) (b' := -5)
    s4.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 3 7 11 (1 + 5) = ratRemainder 3 7 11 1 := s5.2.trans s0.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1
      ((hpd 1 (by omega)).trans s1.1) ((hpd 2 (by omega)).trans s2.1)
      ((hpd 3 (by omega)).trans s3.1) ((hpd 4 (by omega)).trans s4.1)
      ((hpd 5 (by omega)).trans s5.1) ((hpd 6 (by omega)).trans ((hpd 1 (by omega)).trans s1.1))
      ((hpd 7 (by omega)).trans ((hpd 2 (by omega)).trans s2.1))
      ((hpd 8 (by omega)).trans ((hpd 3 (by omega)).trans s3.1))
      ((hpd 9 (by omega)).trans ((hpd 4 (by omega)).trans s4.1))
      ((hpd 10 (by omega)).trans ((hpd 5 (by omega)).trans s5.1)),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2
      ((hpr 1 (by omega)).trans s0.2) ((hpr 2 (by omega)).trans s1.2)
      ((hpr 3 (by omega)).trans s2.2) ((hpr 4 (by omega)).trans s3.2)
      ((hpr 5 (by omega)).trans s4.2) ((hpr 6 (by omega)).trans ((hpr 1 (by omega)).trans s0.2))
      ((hpr 7 (by omega)).trans ((hpr 2 (by omega)).trans s1.2))
      ((hpr 8 (by omega)).trans ((hpr 3 (by omega)).trans s2.2))
      ((hpr 9 (by omega)).trans ((hpr 4 (by omega)).trans s3.2))
      ((hpr 10 (by omega)).trans ((hpr 5 (by omega)).trans s4.2))⟩

/-- Rational-expansion digits and remainders ($0 \le k \le 15$) for $p = 3, c = 8, d = 5$
($d < c$ with $c(p-1)/(2dp) < 1$, period $4$ from $k = 2$). -/
theorem example_table2 :
    (List.range 16 |>.map (ratDigit 3 8 5)) = [1, 2, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1] ∧
      (List.range 16 |>.map (ratRemainder 3 8 5)) =
        [8, 1, -3, -1, -2, -4, -3, -1, -2, -4, -3, -1, -2, -4, -3, -1] := by
  have hd0 : ((5 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 0) (a := 1) (b := 8) (b' := 1)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 1) (a := 2) (b := 1) (b' := -3)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 2) (a := 0) (b := -3) (b' := -1)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 3) (a := 1) (b := -1) (b' := -2)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 4) (a := 2) (b := -2) (b' := -4)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 8) (d := 5) (i := 5) (a := 1) (b := -4) (b' := -3)
    s4.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 3 8 5 (2 + 4) = ratRemainder 3 8 5 2 := s5.2.trans s1.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1
      ((hpd 2 (by omega)).trans s2.1) ((hpd 3 (by omega)).trans s3.1)
      ((hpd 4 (by omega)).trans s4.1) ((hpd 5 (by omega)).trans s5.1)
      ((hpd 6 (by omega)).trans ((hpd 2 (by omega)).trans s2.1))
      ((hpd 7 (by omega)).trans ((hpd 3 (by omega)).trans s3.1))
      ((hpd 8 (by omega)).trans ((hpd 4 (by omega)).trans s4.1))
      ((hpd 9 (by omega)).trans ((hpd 5 (by omega)).trans s5.1))
      ((hpd 10 (by omega)).trans ((hpd 6 (by omega)).trans ((hpd 2 (by omega)).trans s2.1)))
      ((hpd 11 (by omega)).trans ((hpd 7 (by omega)).trans ((hpd 3 (by omega)).trans s3.1))),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2
      ((hpr 2 (by omega)).trans s1.2) ((hpr 3 (by omega)).trans s2.2)
      ((hpr 4 (by omega)).trans s3.2) ((hpr 5 (by omega)).trans s4.2)
      ((hpr 6 (by omega)).trans ((hpr 2 (by omega)).trans s1.2))
      ((hpr 7 (by omega)).trans ((hpr 3 (by omega)).trans s2.2))
      ((hpr 8 (by omega)).trans ((hpr 4 (by omega)).trans s3.2))
      ((hpr 9 (by omega)).trans ((hpr 5 (by omega)).trans s4.2))
      ((hpr 10 (by omega)).trans ((hpr 6 (by omega)).trans ((hpr 2 (by omega)).trans s1.2)))
      ((hpr 11 (by omega)).trans ((hpr 7 (by omega)).trans ((hpr 3 (by omega)).trans s2.2)))⟩

/-- Computed threshold `rankBound 3 17 5 = 0` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 3, c = 17, d = 5$. -/
theorem example_table3 :
    rankBound 3 17 5 = 0 ∧
      (List.range 16 |>.map (ratDigit 3 17 5)) = [1, 2, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1, 0, 1, 2, 1] ∧
      (List.range 16 |>.map (ratRemainder 3 17 5)) =
        [17, 4, -2, -4, -3, -1, -2, -4, -3, -1, -2, -4, -3, -1, -2, -4] := by
  have hd0 : ((5 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 0) (a := 1) (b := 17) (b' := 4)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 1) (a := 2) (b := 4) (b' := -2)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 2) (a := 2) (b := -2) (b' := -4)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 3) (a := 1) (b := -4) (b' := -3)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 4) (a := 0) (b := -3) (b' := -1)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 17) (d := 5) (i := 5) (a := 1) (b := -1) (b' := -2)
    s4.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 3 17 5 (2 + 4) = ratRemainder 3 17 5 2 := s5.2.trans s1.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨rankBound_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1
      ((hpd 2 (by omega)).trans s2.1) ((hpd 3 (by omega)).trans s3.1)
      ((hpd 4 (by omega)).trans s4.1) ((hpd 5 (by omega)).trans s5.1)
      ((hpd 6 (by omega)).trans ((hpd 2 (by omega)).trans s2.1))
      ((hpd 7 (by omega)).trans ((hpd 3 (by omega)).trans s3.1))
      ((hpd 8 (by omega)).trans ((hpd 4 (by omega)).trans s4.1))
      ((hpd 9 (by omega)).trans ((hpd 5 (by omega)).trans s5.1))
      ((hpd 10 (by omega)).trans ((hpd 6 (by omega)).trans ((hpd 2 (by omega)).trans s2.1)))
      ((hpd 11 (by omega)).trans ((hpd 7 (by omega)).trans ((hpd 3 (by omega)).trans s3.1))),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2
      ((hpr 2 (by omega)).trans s1.2) ((hpr 3 (by omega)).trans s2.2)
      ((hpr 4 (by omega)).trans s3.2) ((hpr 5 (by omega)).trans s4.2)
      ((hpr 6 (by omega)).trans ((hpr 2 (by omega)).trans s1.2))
      ((hpr 7 (by omega)).trans ((hpr 3 (by omega)).trans s2.2))
      ((hpr 8 (by omega)).trans ((hpr 4 (by omega)).trans s3.2))
      ((hpr 9 (by omega)).trans ((hpr 5 (by omega)).trans s4.2))
      ((hpr 10 (by omega)).trans ((hpr 6 (by omega)).trans ((hpr 2 (by omega)).trans s1.2)))
      ((hpr 11 (by omega)).trans ((hpr 7 (by omega)).trans ((hpr 3 (by omega)).trans s2.2)))⟩

/-- Computed threshold `rankBound 3 124 7 = 1` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 3, c = 124, d = 7$ (including $\alpha_2 = 1$ and $\beta_2 = 13$). -/
theorem example_table4 :
    rankBound 3 124 7 = 1 ∧
      (List.range 16 |>.map (ratDigit 3 124 7)) =
        [1, 0, 1, 2, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1] ∧
      (List.range 16 |>.map (ratRemainder 3 124 7)) =
        [124, 39, 13, 2, -4, -6, -2, -3, -1, -5, -4, -6, -2, -3, -1, -5] := by
  have hd0 : ((7 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 0) (a := 1) (b := 124) (b' := 39)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 1) (a := 0) (b := 39) (b' := 13)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 2) (a := 1) (b := 13) (b' := 2)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 3) (a := 2) (b := 2) (b' := -4)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 4) (a := 2) (b := -4) (b' := -6)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 5) (a := 0) (b := -6) (b' := -2)
    s4.2 hd0 (by omega) (by norm_num)
  have s6 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 6) (a := 1) (b := -2) (b' := -3)
    s5.2 hd0 (by omega) (by norm_num)
  have s7 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 7) (a := 0) (b := -3) (b' := -1)
    s6.2 hd0 (by omega) (by norm_num)
  have s8 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 8) (a := 2) (b := -1) (b' := -5)
    s7.2 hd0 (by omega) (by norm_num)
  have s9 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 9) (a := 1) (b := -5) (b' := -4)
    s8.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 3 124 7 (4 + 6) = ratRemainder 3 124 7 4 := s9.2.trans s3.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨rankBound_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1
      s8.1 s9.1 ((hpd 4 (by omega)).trans s4.1) ((hpd 5 (by omega)).trans s5.1)
      ((hpd 6 (by omega)).trans s6.1) ((hpd 7 (by omega)).trans s7.1)
      ((hpd 8 (by omega)).trans s8.1) ((hpd 9 (by omega)).trans s9.1),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2
      s7.2 s8.2 ((hpr 4 (by omega)).trans s3.2) ((hpr 5 (by omega)).trans s4.2)
      ((hpr 6 (by omega)).trans s5.2) ((hpr 7 (by omega)).trans s6.2)
      ((hpr 8 (by omega)).trans s7.2) ((hpr 9 (by omega)).trans s8.2)⟩

/-- Computed threshold `rankBound 3 247 7 = 2` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 3, c = 247, d = 7$. -/
theorem example_table5 :
    rankBound 3 247 7 = 2 ∧
      (List.range 16 |>.map (ratDigit 3 247 7)) =
        [1, 2, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1] ∧
      (List.range 16 |>.map (ratRemainder 3 247 7)) =
        [247, 80, 22, 5, -3, -1, -5, -4, -6, -2, -3, -1, -5, -4, -6, -2] := by
  have hd0 : ((7 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 0) (a := 1) (b := 247) (b' := 80)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 1) (a := 2) (b := 80) (b' := 22)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 2) (a := 1) (b := 22) (b' := 5)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 3) (a := 2) (b := 5) (b' := -3)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 4) (a := 0) (b := -3) (b' := -1)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 5) (a := 2) (b := -1) (b' := -5)
    s4.2 hd0 (by omega) (by norm_num)
  have s6 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 6) (a := 1) (b := -5) (b' := -4)
    s5.2 hd0 (by omega) (by norm_num)
  have s7 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 7) (a := 2) (b := -4) (b' := -6)
    s6.2 hd0 (by omega) (by norm_num)
  have s8 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 8) (a := 0) (b := -6) (b' := -2)
    s7.2 hd0 (by omega) (by norm_num)
  have s9 := ratStep_eq (p := 3) (c := 247) (d := 7) (i := 9) (a := 1) (b := -2) (b' := -3)
    s8.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 3 247 7 (4 + 6) = ratRemainder 3 247 7 4 := s9.2.trans s3.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨rankBound_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1
      s8.1 s9.1 ((hpd 4 (by omega)).trans s4.1) ((hpd 5 (by omega)).trans s5.1)
      ((hpd 6 (by omega)).trans s6.1) ((hpd 7 (by omega)).trans s7.1)
      ((hpd 8 (by omega)).trans s8.1) ((hpd 9 (by omega)).trans s9.1),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2 s5.2 s6.2
      s7.2 s8.2 ((hpr 4 (by omega)).trans s3.2) ((hpr 5 (by omega)).trans s4.2)
      ((hpr 6 (by omega)).trans s5.2) ((hpr 7 (by omega)).trans s6.2)
      ((hpr 8 (by omega)).trans s7.2) ((hpr 9 (by omega)).trans s8.2)⟩

/-- Rational-expansion digits and remainders ($0 \le k \le 15$) for $p = 2, c = 5, d = 9$
($c < d$). -/
theorem example_table6 :
    (List.range 16 |>.map (ratDigit 2 5 9)) = [1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1] ∧
      (List.range 16 |>.map (ratRemainder 2 5 9)) =
        [5, -2, -1, -5, -7, -8, -4, -2, -1, -5, -7, -8, -4, -2, -1, -5] := by
  have hd0 : ((9 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 0) (a := 1) (b := 5) (b' := -2)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 1) (a := 0) (b := -2) (b' := -1)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 2) (a := 1) (b := -1) (b' := -5)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 3) (a := 1) (b := -5) (b' := -7)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 4) (a := 1) (b := -7) (b' := -8)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 5) (a := 0) (b := -8) (b' := -4)
    s4.2 hd0 (by omega) (by norm_num)
  have s6 := ratStep_eq (p := 2) (c := 5) (d := 9) (i := 6) (a := 0) (b := -4) (b' := -2)
    s5.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 2 5 9 (1 + 6) = ratRemainder 2 5 9 1 := s6.2.trans s0.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  refine ⟨list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1
      ((hpd 1 (by omega)).trans s1.1) ((hpd 2 (by omega)).trans s2.1)
      ((hpd 3 (by omega)).trans s3.1) ((hpd 4 (by omega)).trans s4.1)
      ((hpd 5 (by omega)).trans s5.1) ((hpd 6 (by omega)).trans s6.1)
      ((hpd 7 (by omega)).trans ((hpd 1 (by omega)).trans s1.1))
      ((hpd 8 (by omega)).trans ((hpd 2 (by omega)).trans s2.1))
      ((hpd 9 (by omega)).trans ((hpd 3 (by omega)).trans s3.1)),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2 s5.2
      ((hpr 1 (by omega)).trans s0.2) ((hpr 2 (by omega)).trans s1.2)
      ((hpr 3 (by omega)).trans s2.2) ((hpr 4 (by omega)).trans s3.2)
      ((hpr 5 (by omega)).trans s4.2) ((hpr 6 (by omega)).trans s5.2)
      ((hpr 7 (by omega)).trans ((hpr 1 (by omega)).trans s0.2))
      ((hpr 8 (by omega)).trans ((hpr 2 (by omega)).trans s1.2))
      ((hpr 9 (by omega)).trans ((hpr 3 (by omega)).trans s2.2))⟩

/-- Rational-expansion digits and remainders ($0 \le k \le 15$) for $p = 2, c = 5, d = 3$
($d < c$ with $c / (2d) < 1$). -/
theorem example_table7 :
    (List.range 16 |>.map (ratDigit 2 5 3)) = [1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0] ∧
      (List.range 16 |>.map (ratRemainder 2 5 3)) =
        [5, 1, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2] := by
  have hd0 : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 5) (d := 3) (i := 0) (a := 1) (b := 5) (b' := 1)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 2) (c := 5) (d := 3) (i := 1) (a := 1) (b := 1) (b' := -1)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 2) (c := 5) (d := 3) (i := 2) (a := 1) (b := -1) (b' := -2)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 2) (c := 5) (d := 3) (i := 3) (a := 0) (b := -2) (b' := -1)
    s2.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 2 5 3 (2 + 2) = ratRemainder 2 5 3 2 := s3.2.trans s1.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  have d4 : ratDigit 2 5 3 4 = 1 := (hpd 2 (by omega)).trans s2.1
  have d5 : ratDigit 2 5 3 5 = 0 := (hpd 3 (by omega)).trans s3.1
  have d6 : ratDigit 2 5 3 6 = 1 := (hpd 4 (by omega)).trans d4
  have d7 : ratDigit 2 5 3 7 = 0 := (hpd 5 (by omega)).trans d5
  have d8 : ratDigit 2 5 3 8 = 1 := (hpd 6 (by omega)).trans d6
  have d9 : ratDigit 2 5 3 9 = 0 := (hpd 7 (by omega)).trans d7
  have d10 : ratDigit 2 5 3 10 = 1 := (hpd 8 (by omega)).trans d8
  have d11 : ratDigit 2 5 3 11 = 0 := (hpd 9 (by omega)).trans d9
  have d12 : ratDigit 2 5 3 12 = 1 := (hpd 10 (by omega)).trans d10
  have d13 : ratDigit 2 5 3 13 = 0 := (hpd 11 (by omega)).trans d11
  have d14 : ratDigit 2 5 3 14 = 1 := (hpd 12 (by omega)).trans d12
  have d15 : ratDigit 2 5 3 15 = 0 := (hpd 13 (by omega)).trans d13
  have r4 : ratRemainder 2 5 3 4 = -1 := (hpr 2 (by omega)).trans s1.2
  have r5 : ratRemainder 2 5 3 5 = -2 := (hpr 3 (by omega)).trans s2.2
  have r6 : ratRemainder 2 5 3 6 = -1 := (hpr 4 (by omega)).trans r4
  have r7 : ratRemainder 2 5 3 7 = -2 := (hpr 5 (by omega)).trans r5
  have r8 : ratRemainder 2 5 3 8 = -1 := (hpr 6 (by omega)).trans r6
  have r9 : ratRemainder 2 5 3 9 = -2 := (hpr 7 (by omega)).trans r7
  have r10 : ratRemainder 2 5 3 10 = -1 := (hpr 8 (by omega)).trans r8
  have r11 : ratRemainder 2 5 3 11 = -2 := (hpr 9 (by omega)).trans r9
  have r12 : ratRemainder 2 5 3 12 = -1 := (hpr 10 (by omega)).trans r10
  have r13 : ratRemainder 2 5 3 13 = -2 := (hpr 11 (by omega)).trans r11
  have r14 : ratRemainder 2 5 3 14 = -1 := (hpr 12 (by omega)).trans r12
  have r15 : ratRemainder 2 5 3 15 = -2 := (hpr 13 (by omega)).trans r13
  refine ⟨list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1
      d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15,
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2
      r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15⟩

/-- Computed threshold `rankBoundTwo 7 3 = 0` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 2, c = 7, d = 3$. -/
theorem example_table8 :
    rankBoundTwo 7 3 = 0 ∧
      (List.range 16 |>.map (ratDigit 2 7 3)) = [1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] ∧
      (List.range 16 |>.map (ratRemainder 2 7 3)) =
        [7, 2, 1, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1] := by
  have hd0 : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 7) (d := 3) (i := 0) (a := 1) (b := 7) (b' := 2)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 2) (c := 7) (d := 3) (i := 1) (a := 0) (b := 2) (b' := 1)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 2) (c := 7) (d := 3) (i := 2) (a := 1) (b := 1) (b' := -1)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 2) (c := 7) (d := 3) (i := 3) (a := 1) (b := -1) (b' := -2)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 2) (c := 7) (d := 3) (i := 4) (a := 0) (b := -2) (b' := -1)
    s3.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 2 7 3 (3 + 2) = ratRemainder 2 7 3 3 := s4.2.trans s2.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  have d5 : ratDigit 2 7 3 5 = 1 := (hpd 3 (by omega)).trans s3.1
  have d6 : ratDigit 2 7 3 6 = 0 := (hpd 4 (by omega)).trans s4.1
  have d7 : ratDigit 2 7 3 7 = 1 := (hpd 5 (by omega)).trans d5
  have d8 : ratDigit 2 7 3 8 = 0 := (hpd 6 (by omega)).trans d6
  have d9 : ratDigit 2 7 3 9 = 1 := (hpd 7 (by omega)).trans d7
  have d10 : ratDigit 2 7 3 10 = 0 := (hpd 8 (by omega)).trans d8
  have d11 : ratDigit 2 7 3 11 = 1 := (hpd 9 (by omega)).trans d9
  have d12 : ratDigit 2 7 3 12 = 0 := (hpd 10 (by omega)).trans d10
  have d13 : ratDigit 2 7 3 13 = 1 := (hpd 11 (by omega)).trans d11
  have d14 : ratDigit 2 7 3 14 = 0 := (hpd 12 (by omega)).trans d12
  have d15 : ratDigit 2 7 3 15 = 1 := (hpd 13 (by omega)).trans d13
  have r5 : ratRemainder 2 7 3 5 = -1 := (hpr 3 (by omega)).trans s2.2
  have r6 : ratRemainder 2 7 3 6 = -2 := (hpr 4 (by omega)).trans s3.2
  have r7 : ratRemainder 2 7 3 7 = -1 := (hpr 5 (by omega)).trans r5
  have r8 : ratRemainder 2 7 3 8 = -2 := (hpr 6 (by omega)).trans r6
  have r9 : ratRemainder 2 7 3 9 = -1 := (hpr 7 (by omega)).trans r7
  have r10 : ratRemainder 2 7 3 10 = -2 := (hpr 8 (by omega)).trans r8
  have r11 : ratRemainder 2 7 3 11 = -1 := (hpr 9 (by omega)).trans r9
  have r12 : ratRemainder 2 7 3 12 = -2 := (hpr 10 (by omega)).trans r10
  have r13 : ratRemainder 2 7 3 13 = -1 := (hpr 11 (by omega)).trans r11
  have r14 : ratRemainder 2 7 3 14 = -2 := (hpr 12 (by omega)).trans r12
  have r15 : ratRemainder 2 7 3 15 = -1 := (hpr 13 (by omega)).trans r13
  refine ⟨rankBoundTwo_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1
      d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15,
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2
      r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15⟩

/-- Computed threshold `rankBoundTwo 13 3 = 1` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 2, c = 13, d = 3$. -/
theorem example_table9 :
    rankBoundTwo 13 3 = 1 ∧
      (List.range 16 |>.map (ratDigit 2 13 3)) = [1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] ∧
      (List.range 16 |>.map (ratRemainder 2 13 3)) =
        [13, 5, 1, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1] := by
  have hd0 : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 13) (d := 3) (i := 0) (a := 1) (b := 13) (b' := 5)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 2) (c := 13) (d := 3) (i := 1) (a := 1) (b := 5) (b' := 1)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 2) (c := 13) (d := 3) (i := 2) (a := 1) (b := 1) (b' := -1)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 2) (c := 13) (d := 3) (i := 3) (a := 1) (b := -1) (b' := -2)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 2) (c := 13) (d := 3) (i := 4) (a := 0) (b := -2) (b' := -1)
    s3.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 2 13 3 (3 + 2) = ratRemainder 2 13 3 3 := s4.2.trans s2.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  have d5 : ratDigit 2 13 3 5 = 1 := (hpd 3 (by omega)).trans s3.1
  have d6 : ratDigit 2 13 3 6 = 0 := (hpd 4 (by omega)).trans s4.1
  have d7 : ratDigit 2 13 3 7 = 1 := (hpd 5 (by omega)).trans d5
  have d8 : ratDigit 2 13 3 8 = 0 := (hpd 6 (by omega)).trans d6
  have d9 : ratDigit 2 13 3 9 = 1 := (hpd 7 (by omega)).trans d7
  have d10 : ratDigit 2 13 3 10 = 0 := (hpd 8 (by omega)).trans d8
  have d11 : ratDigit 2 13 3 11 = 1 := (hpd 9 (by omega)).trans d9
  have d12 : ratDigit 2 13 3 12 = 0 := (hpd 10 (by omega)).trans d10
  have d13 : ratDigit 2 13 3 13 = 1 := (hpd 11 (by omega)).trans d11
  have d14 : ratDigit 2 13 3 14 = 0 := (hpd 12 (by omega)).trans d12
  have d15 : ratDigit 2 13 3 15 = 1 := (hpd 13 (by omega)).trans d13
  have r5 : ratRemainder 2 13 3 5 = -1 := (hpr 3 (by omega)).trans s2.2
  have r6 : ratRemainder 2 13 3 6 = -2 := (hpr 4 (by omega)).trans s3.2
  have r7 : ratRemainder 2 13 3 7 = -1 := (hpr 5 (by omega)).trans r5
  have r8 : ratRemainder 2 13 3 8 = -2 := (hpr 6 (by omega)).trans r6
  have r9 : ratRemainder 2 13 3 9 = -1 := (hpr 7 (by omega)).trans r7
  have r10 : ratRemainder 2 13 3 10 = -2 := (hpr 8 (by omega)).trans r8
  have r11 : ratRemainder 2 13 3 11 = -1 := (hpr 9 (by omega)).trans r9
  have r12 : ratRemainder 2 13 3 12 = -2 := (hpr 10 (by omega)).trans r10
  have r13 : ratRemainder 2 13 3 13 = -1 := (hpr 11 (by omega)).trans r11
  have r14 : ratRemainder 2 13 3 14 = -2 := (hpr 12 (by omega)).trans r12
  have r15 : ratRemainder 2 13 3 15 = -1 := (hpr 13 (by omega)).trans r13
  refine ⟨rankBoundTwo_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1
      d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15,
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2
      r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15⟩

/-- Computed threshold `rankBoundTwo 25 3 = 2` and rational-expansion digits and remainders
($0 \le k \le 15$) for $p = 2, c = 25, d = 3$. -/
theorem example_table10 :
    rankBoundTwo 25 3 = 2 ∧
      (List.range 16 |>.map (ratDigit 2 25 3)) = [1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1] ∧
      (List.range 16 |>.map (ratRemainder 2 25 3)) =
        [25, 11, 4, 2, 1, -1, -2, -1, -2, -1, -2, -1, -2, -1, -2, -1] := by
  have hd0 : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 0) (a := 1) (b := 25) (b' := 11)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 1) (a := 1) (b := 11) (b' := 4)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 2) (a := 0) (b := 4) (b' := 2)
    s1.2 hd0 (by omega) (by norm_num)
  have s3 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 3) (a := 0) (b := 2) (b' := 1)
    s2.2 hd0 (by omega) (by norm_num)
  have s4 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 4) (a := 1) (b := 1) (b' := -1)
    s3.2 hd0 (by omega) (by norm_num)
  have s5 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 5) (a := 1) (b := -1) (b' := -2)
    s4.2 hd0 (by omega) (by norm_num)
  have s6 := ratStep_eq (p := 2) (c := 25) (d := 3) (i := 6) (a := 0) (b := -2) (b' := -1)
    s5.2 hd0 (by omega) (by norm_num)
  have heq : ratRemainder 2 25 3 (5 + 2) = ratRemainder 2 25 3 5 := s6.2.trans s4.2.symm
  have hpr := ratRemainder_periodic_of_eq heq
  have hpd := ratDigit_periodic_of_ratRemainder_eq heq
  have d7 : ratDigit 2 25 3 7 = 1 := (hpd 5 (by omega)).trans s5.1
  have d8 : ratDigit 2 25 3 8 = 0 := (hpd 6 (by omega)).trans s6.1
  have d9 : ratDigit 2 25 3 9 = 1 := (hpd 7 (by omega)).trans d7
  have d10 : ratDigit 2 25 3 10 = 0 := (hpd 8 (by omega)).trans d8
  have d11 : ratDigit 2 25 3 11 = 1 := (hpd 9 (by omega)).trans d9
  have d12 : ratDigit 2 25 3 12 = 0 := (hpd 10 (by omega)).trans d10
  have d13 : ratDigit 2 25 3 13 = 1 := (hpd 11 (by omega)).trans d11
  have d14 : ratDigit 2 25 3 14 = 0 := (hpd 12 (by omega)).trans d12
  have d15 : ratDigit 2 25 3 15 = 1 := (hpd 13 (by omega)).trans d13
  have r7 : ratRemainder 2 25 3 7 = -1 := (hpr 5 (by omega)).trans s4.2
  have r8 : ratRemainder 2 25 3 8 = -2 := (hpr 6 (by omega)).trans s5.2
  have r9 : ratRemainder 2 25 3 9 = -1 := (hpr 7 (by omega)).trans r7
  have r10 : ratRemainder 2 25 3 10 = -2 := (hpr 8 (by omega)).trans r8
  have r11 : ratRemainder 2 25 3 11 = -1 := (hpr 9 (by omega)).trans r9
  have r12 : ratRemainder 2 25 3 12 = -2 := (hpr 10 (by omega)).trans r10
  have r13 : ratRemainder 2 25 3 13 = -1 := (hpr 11 (by omega)).trans r11
  have r14 : ratRemainder 2 25 3 14 = -2 := (hpr 12 (by omega)).trans r12
  have r15 : ratRemainder 2 25 3 15 = -1 := (hpr 13 (by omega)).trans r13
  refine ⟨rankBoundTwo_eq_of_pow_le_of_lt (by norm_num) (by norm_num),
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1
      d7 d8 d9 d10 d11 d12 d13 d14 d15,
    list_range16_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl s0.2 s1.2 s2.2 s3.2 s4.2 s5.2
      r7 r8 r9 r10 r11 r12 r13 r14 r15⟩

/-- Boundary counterexample at $p = 3, c = 17, d = 5$: $p$ is prime with $p \ge 3$,
$\gcd(c, p) = \gcd(d, p) = \gcd(c, d) = 1$, $d < c$, $1 < \frac{c(p-1)}{2dp}$,
`rankBound 3 17 5 = 0`, and $0 < 0 + 1$, yet $|\beta_0| = 17 = c$, refuting $|\beta_0| < c$. -/
theorem erratum_main_theorem_case2_2_counterexample :
    Nat.Prime 3 ∧ 3 ≤ 3 ∧ Nat.Coprime 17 3 ∧ Nat.Coprime 5 3 ∧ Nat.Coprime 17 5 ∧
      5 < 17 ∧ (1 : ℝ) < (17 : ℝ) * ((3 : ℝ) - 1) / (2 * (5 : ℝ) * (3 : ℝ)) ∧
      rankBound 3 17 5 = 0 ∧ 0 < rankBound 3 17 5 + 1 ∧
      ¬ |ratRemainder 3 17 5 0| < (17 : ℤ) := by
  refine ⟨by decide, le_rfl, by decide, by decide, by decide, by omega, by norm_num,
    example_table3.1, ?_, by decide⟩
  rw [example_table3.1]
  omega

/-- Boundary counterexample at $p = 2, c = 11, d = 3$: $p = 2$ is prime,
$\gcd(c, 2) = \gcd(d, 2) = \gcd(c, d) = 1$, $d < c$, $1 < \frac{c}{2d}$,
`rankBoundTwo 11 3 = 0`, and $0 + 1 \le 1$, yet $|\beta_1| = 4 > 3 = d$, refuting
$|\beta_1| \le d$. -/
theorem erratum_corollary_two_case2_2_counterexample :
    Nat.Prime 2 ∧ Nat.Coprime 11 2 ∧ Nat.Coprime 3 2 ∧ Nat.Coprime 11 3 ∧
      3 < 11 ∧ (1 : ℝ) < (11 : ℝ) / (2 * (3 : ℝ)) ∧
      rankBoundTwo 11 3 = 0 ∧ rankBoundTwo 11 3 + 1 ≤ 1 ∧
      ¬ |ratRemainder 2 11 3 1| ≤ (3 : ℤ) := by
  have hm : rankBoundTwo 11 3 = 0 :=
    rankBoundTwo_eq_of_pow_le_of_lt (n := 0) (by norm_num) (by norm_num)
  have hd0 : ((3 : ℕ) : ZMod 2) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 2) (c := 11) (d := 3) (i := 0) (a := 1) (b := 11) (b' := 4)
    rfl hd0 (by omega) (by norm_num)
  refine ⟨Nat.prime_two, by decide, by decide, by decide, by omega, by norm_num, hm, ?_, ?_⟩
  · rw [hm]
  · rw [s0.2]
    norm_num

/-- Exact algorithm values $\alpha_2 = 1$ and $\beta_2 = 13 \neq 2$ at index $2$ for
$(p, c, d) = (3, 124, 7)$. -/
theorem erratum_table4_counterexample :
    ratDigit 3 124 7 2 = 1 ∧ ratRemainder 3 124 7 2 = 13 ∧ ratRemainder 3 124 7 2 ≠ 2 := by
  have hd0 : ((7 : ℕ) : ZMod 3) ≠ 0 := by decide
  have s0 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 0) (a := 1) (b := 124) (b' := 39)
    rfl hd0 (by omega) (by norm_num)
  have s1 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 1) (a := 0) (b := 39) (b' := 13)
    s0.2 hd0 (by omega) (by norm_num)
  have s2 := ratStep_eq (p := 3) (c := 124) (d := 7) (i := 2) (a := 1) (b := 13) (b' := 2)
    s1.2 hd0 (by omega) (by norm_num)
  exact ⟨s2.1, s1.2, by rw [s1.2]; norm_num⟩

end Examples

end Papers.arxiv_2310_14869
