module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Harrington, Matthew Litman, Tony W.
   H. Wong, "Every arithmetic progression contains infinitely many $b$-Niven numbers",
   arXiv:2303.06534 (v1), https://arxiv.org/abs/2303.06534v1, DOI:
   https://doi.org/10.1017/S0004972723000758. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06534.Existence
public import Papers.arxiv_2303_06534.Multiples

/-!
# Infinitely Many `b`-Niven Numbers in Every Arithmetic Progression

This module combines the multiple-reduction proposition (`Papers.arxiv_2303_06534.Multiples`) and
the coprime-sum existence proposition (`Papers.arxiv_2303_06534.Existence`) to prove the main
theorem of Harrington, Litman, and Wong: for every integer base `b ≥ 2` and positive integers
`m` and `r`, the positive arithmetic progression `{m * x + r | 0 < x}`
(`Papers.arxiv_2303_06534.arithProgPos m r`) contains at least one and hence infinitely many
`b`-Niven numbers.

It also includes concrete non-degenerate intended-domain witness theorems checking joint
satisfiability when `gcd(s_b(m), s_b(r), b - 1) > 1`, when the direct coprimality hypothesis of the
existence proposition fails so multiple reduction is strictly needed, and in composite non-decimal
bases.

## Main declarations

* `Papers.arxiv_2303_06534.exists_isNiven_in_arithProgPos`: every positive arithmetic progression
  `arithProgPos m r` with `0 < m` and `0 < r` contains at least one `b`-Niven number (`2 ≤ b`).
* `Papers.arxiv_2303_06534.infinite_setOf_isNiven_in_arithProgPos`: every positive arithmetic
  progression `arithProgPos m r` with `0 < m` and `0 < r` contains infinitely many `b`-Niven numbers
  (`2 ≤ b`).
* `Papers.arxiv_2303_06534.infinite_isNiven_ten_arithProgPos_nine_three`: joint satisfiability and
  infinitude witness for `(b, m, r) = (10, 9, 3)`, where `gcd(s_10(9), s_10(3), 9) = 3 > 1` and
  `12` is `10`-Niven.
* `Papers.arxiv_2303_06534.infinite_isNiven_ten_arithProgPos_thirteen_twentyTwo`: non-coprime-sum
  witness for `(b, m, r) = (10, 13, 22)` where `gcd(s_10(13), s_10(22)) = 4 ≠ 1 = gcd(4, 9)`, `48`
  is `10`-Niven, and infinitely many `10`-Niven members exist.
* `Papers.arxiv_2303_06534.infinite_isNiven_six_arithProgPos_twelve_five`: composite-base witness
  for `(b, m, r) = (6, 12, 5)`, where `77` is `6`-Niven and infinitely many `6`-Niven members
  exist.

## Source correspondence

* `main.tex` (`arXiv:2303.06534v1`):
  * Section 2, Main Theorem: `Papers.arxiv_2303_06534.exists_isNiven_in_arithProgPos`,
    `Papers.arxiv_2303_06534.infinite_setOf_isNiven_in_arithProgPos`

## Formalization notes

See `Multiples.lean` (`Papers.arxiv_2303_06534.propMultiple_overflow_counterexample`) and
`Papers/arxiv_2303_06534/README.md` (`## Formalization Notes`) for the leading-digit carry-overflow
guard used in the proof of .
-/

public section

namespace Papers.arxiv_2303_06534

/-- Every positive arithmetic progression `arithProgPos m r` (`0 < m`, `0 < r`) contains at least
one `b`-Niven number for every integer base `b ≥ 2`. -/
theorem exists_isNiven_in_arithProgPos {b m r : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hr : 0 < r) :
    ∃ n ∈ arithProgPos m r, IsNiven b n := by
  obtain ⟨mBar, hmBar_pos, hm_dvd, hgcd⟩ := exists_mul_gcd_sum_digits_eq hb hm hr
  have hgcd' :
      Nat.gcd (Nat.digits b mBar).sum (Nat.digits b r).sum =
        Nat.gcd (Nat.digits b mBar).sum (Nat.gcd (Nat.digits b r).sum (b - 1)) := by
    set d := Nat.gcd (Nat.digits b m).sum (Nat.gcd (Nat.digits b r).sum (b - 1))
    have hd_b1 : d ∣ b - 1 := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
    rw [← Nat.gcd_assoc, hgcd, Nat.gcd_eq_left hd_b1]
  obtain ⟨n, hn_ap, hn_niv⟩ :=
    exists_isNiven_in_arithProgPos_of_gcd_eq hb hmBar_pos hr hgcd'
  exact ⟨n, arithProgPos_subset_arithProgPos_of_dvd hm_dvd hmBar_pos hn_ap, hn_niv⟩

/-- For every integer base `b ≥ 2` and positive integers `m` and `r`, the positive arithmetic
progression `arithProgPos m r` contains infinitely many `b`-Niven numbers. -/
theorem infinite_setOf_isNiven_in_arithProgPos {b m r : ℕ}
    (hb : 2 ≤ b) (hm : 0 < m) (hr : 0 < r) :
    {n ∈ arithProgPos m r | IsNiven b n}.Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
  obtain ⟨n, hn_ap, hn_niv⟩ :=
    exists_isNiven_in_arithProgPos hb hm (Nat.add_pos_right ((M + 1) * m) hr)
  have hn_mem : n ∈ {n ∈ arithProgPos m r | IsNiven b n} :=
    ⟨arithProgPos_shift_subset m r (M + 1) hn_ap, hn_niv⟩
  have hn_le : n ≤ M := hM hn_mem
  rcases mem_arithProgPos_iff.mp hn_ap with ⟨x, _, rfl⟩
  have hm1 : M + 1 ≤ (M + 1) * m := Nat.le_mul_of_pos_right (M + 1) hm
  omega

/-- Concrete non-degenerate base-`10` witness for `(m, r) = (9, 3)` with nontrivial common
divisor `d = 3 > 1` (`12 = 9 * 1 + 3` is `10`-Niven and infinitely many exist). -/
theorem infinite_isNiven_ten_arithProgPos_nine_three :
    Nat.gcd (Nat.digits 10 9).sum (Nat.digits 10 3).sum =
        Nat.gcd (Nat.digits 10 9).sum (Nat.gcd (Nat.digits 10 3).sum (10 - 1)) ∧
      1 < Nat.gcd (Nat.digits 10 9).sum (Nat.digits 10 3).sum ∧
      (12 ∈ arithProgPos 9 3 ∧ IsNiven 10 12) ∧
      {n ∈ arithProgPos 9 3 | IsNiven 10 n}.Infinite := by
  refine ⟨by decide, by decide, ⟨⟨1, by omega, by norm_num⟩, by decide⟩, ?_⟩
  exact infinite_setOf_isNiven_in_arithProgPos (by omega) (by omega) (by omega)

/-- Concrete base-`10` witness for `(m, r) = (13, 22)` where `gcd(s_10(13), s_10(22)) = 4 ≠ 1`,
showing that the multiple-reduction step is non-vacuous, `48` is `10`-Niven, and infinitely many
`10`-Niven members lie in `arithProgPos 13 22`. -/
theorem infinite_isNiven_ten_arithProgPos_thirteen_twentyTwo :
    Nat.gcd (Nat.digits 10 13).sum (Nat.digits 10 22).sum ≠
        Nat.gcd (Nat.digits 10 13).sum (Nat.gcd (Nat.digits 10 22).sum (10 - 1)) ∧
      (48 ∈ arithProgPos 13 22 ∧ IsNiven 10 48) ∧
      {n ∈ arithProgPos 13 22 | IsNiven 10 n}.Infinite := by
  refine ⟨by decide, ⟨⟨2, by omega, by norm_num⟩, by decide⟩, ?_⟩
  exact infinite_setOf_isNiven_in_arithProgPos (by omega) (by omega) (by omega)

/-- Concrete composite-base witness for `(b, m, r) = (6, 12, 5)`, where `77 = 12 * 6 + 5` is
`6`-Niven (`2 + 0 + 5 = 7 ∣ 77`) and infinitely many `6`-Niven numbers belong to
`arithProgPos 12 5`. -/
theorem infinite_isNiven_six_arithProgPos_twelve_five :
    (77 ∈ arithProgPos 12 5 ∧ IsNiven 6 77) ∧
      {n ∈ arithProgPos 12 5 | IsNiven 6 n}.Infinite := by
  refine ⟨⟨⟨6, by omega, by norm_num⟩, by decide⟩, ?_⟩
  exact infinite_setOf_isNiven_in_arithProgPos (by omega) (by omega) (by omega)

end Papers.arxiv_2303_06534
