module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, Azizul
   Hoque, "Diophantine $D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$", arXiv:2302.04145,
   https://arxiv.org/abs/2302.04145. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04145.Defs
public import PaperLib.NumberTheory.Diophantine.DiophantineTuple.RingTuple
public import Mathlib.NumberTheory.Zsqrtd.Basic

import Papers.arxiv_2302_04145.TheoremOneTwo
import Papers.arxiv_2302_04145.TheoremOneThree
import PaperLib.NumberTheory.Diophantine.DiophantineTuple.QuadraticQuadruple
import PaperLib.NumberTheory.Zsqrtd.GeneralizedPell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks, $d = 10$ Examples, and Classification for `arXiv:2302.04145`

This module formalizes Section 5 of Chakraborty, Gupta, and Hoque, *Diophantine
$D(n)$-quadruples in $\mathbb{Z}[\sqrt{4k + 2}]$* (`arXiv:2302.04145`), covering the general
$d = 2 N$ reductions for the remaining residue families, Examples 1--4 in $\mathbb{Z}[\sqrt{10}]$
together with their analogous companion families, the exceptional sets $S_1$--$S_4$ and
$\mathcal{S}_0$, the complete $\mathbb{Z}[\sqrt{10}]$ classification outside $\mathcal{S}_0$,
Question 5.1, the printed-$S_4$ counterexample $2 + 24\sqrt{10}$, and the Section 5
exponent-parity counterexamples.

## Main declarations

- `Papers.arxiv_2302_04145.sec5_general_div_48m_20`,
  `Papers.arxiv_2302_04145.sec5_general_48m_20`,
  `Papers.arxiv_2302_04145.sec5_general_div_48m_44`,
  `Papers.arxiv_2302_04145.sec5_general_48m_44`,
  `Papers.arxiv_2302_04145.sec5_general_div_48m_38`,
  `Papers.arxiv_2302_04145.sec5_general_48m_38`,
  `Papers.arxiv_2302_04145.sec5_general_div_48m_2`,
  `Papers.arxiv_2302_04145.sec5_general_48m_2`:
  general $d = 2 N$ divisibility and arithmetic-progression reductions for the four exceptional
  families.
- `Papers.arxiv_2302_04145.example1_part1`, `Papers.arxiv_2302_04145.example1_part2`,
  `Papers.arxiv_2302_04145.example2_part1`, `Papers.arxiv_2302_04145.example2_part2`,
  `Papers.arxiv_2302_04145.example3_part1`, `Papers.arxiv_2302_04145.example3_part2`,
  `Papers.arxiv_2302_04145.example4_part1`, `Papers.arxiv_2302_04145.example4_part2`:
  infinitude of $D(n)$-quadruples in $\mathbb{Z}[\sqrt{10}]$ for the explicit residue classes of
  Examples 1--4 and their companion families.
- `Papers.arxiv_2302_04145.sec5_example3_even_pow_counterexample`,
  `Papers.arxiv_2302_04145.sec5_example4_odd_pow_counterexample`:
  exponent-parity counterexamples showing that $(19, 6)^t(0, 1) = (20\alpha, 10\beta - 1)$ fails
  at even $t = 2$ and $(19, 6)^t(10, 3) = (20\alpha + 10, 10\beta + 3)$ fails at odd $t = 1$.
- `Papers.arxiv_2302_04145.exceptionalS1`, `Papers.arxiv_2302_04145.exceptionalS2`,
  `Papers.arxiv_2302_04145.exceptionalS3`, `Papers.arxiv_2302_04145.exceptionalS4`,
  `Papers.arxiv_2302_04145.exceptionalSetTen`, `Papers.arxiv_2302_04145.exceptionalS4Printed`:
  the exceptional sets $S_1, S_2, S_3, S_4, \mathcal{S}_0 \subseteq \mathbb{Z}[\sqrt{10}]$ and
  the printed version of $S_4$.
- `Papers.arxiv_2302_04145.erratum_sec5_two_twentyFour_uncovered`:
  witness $2 + 24\sqrt{10} \in \mathcal{T} \cap S_4$ left uncovered by the printed $S_4$.
- `Papers.arxiv_2302_04145.classification_ten_complete`:
  complete $\mathbb{Z}[\sqrt{10}]$ classification on $\mathcal{S} \cup (\mathcal{T} \setminus
  \mathcal{S}_0)$.
- `Papers.arxiv_2302_04145.question5_1`: the open question for $n \in \mathcal{S}_0$.

## Source correspondence

* `main.tex` (`arXiv:2302.04145`):
  * Section 5, L586--590: `sec5_general_div_48m_20`, `sec5_general_48m_20`,
    `sec5_general_div_48m_44`, `sec5_general_48m_44`, `sec5_general_div_48m_38`,
    `sec5_general_48m_38`, `sec5_general_div_48m_2`, `sec5_general_48m_2`.
  * Section 5, Example 1 (L594--596): `example1_part1`, `example1_part2`.
  * Section 5, Example 2 (L597--599): `example2_part1`, `example2_part2`.
  * Section 5, Example 3 (L600--617): `example3_part1`, `example3_part2`,
    `sec5_example3_even_pow_counterexample`.
  * Section 5, Example 4 (L619--629): `example4_part1`, `example4_part2`,
    `sec5_example4_odd_pow_counterexample`.
  * Section 5, L631--634: `exceptionalS1`, `exceptionalS2`, `exceptionalS3`, `exceptionalS4`,
    `exceptionalSetTen`, `exceptionalS4Printed`, `classification_ten_complete`.
  * Section 5, Question 5.1 (`\begin{q}`, L637--640): `question5_1`.

## Formalization notes

* Line 634 prints $S_4 = \{48m + 2, 36k) : \dots\}$ (both omitting the opening parenthesis and
  writing $36k$ in place of $24k$). From Theorem 1.3 (`(m, k) \equiv (0, 0) \pmod{(12, 6)}`),
  the remaining $\sqrt{10}$-coefficient is $4(6k) = 24k$. The element $2 + 24\sqrt{10}$ lies in
  $\mathcal{T} \cap S_4$ (`m = 0, k = 1`), is not covered by Theorem A, Theorem 1.2, Theorem 1.3,
  Example 2, or Example 4, and does not belong to
  $S_1 \cup S_2 \cup S_3 \cup S_{4,\mathrm{print}}$ because $36 \nmid 24$
  (`erratum_sec5_two_twentyFour_uncovered`).
* Line 612 writes $a = (19, 6)^t (0, 1) = (20\alpha, 10\beta - 1)$ for $t \in \mathbb{N}$; this
  congruence holds specifically for odd exponents $t = 2s + 1$, whereas even exponents satisfy
  $a_{\mathrm{im}} \equiv 1 \pmod{10}$ (witnessed by `sec5_example3_even_pow_counterexample`).
  `example3_part1` and `example4_part2` use $a = (19, 6)^{2s + 1}(0, 1)$.
* Line 625 writes $a = (19, 6)^t (10, 3) = (20\alpha + 10, 10\beta + 3)$ for $t \in \mathbb{N}$;
  this congruence holds specifically for even exponents $t = 2s$, whereas odd exponents satisfy
  $a_{\mathrm{im}} \equiv 7 \pmod{10}$ (witnessed by `sec5_example4_odd_pow_counterexample`).
  `example3_part2` and `example4_part1` use $a = (19, 6)^{2s}(10, 3)$.
-/

public section

namespace Papers.arxiv_2302_04145

open PaperLib

/-! ### General $d = 2 N$ reductions -/

private lemma zsqrtd_isDomain_of_emod_four_eq_two {d : ℤ} (hd4 : d % 4 = 2) :
    IsDomain (ℤ√d) := by
  have hd : ¬ IsSquare d := Zsqrtd.not_isSquare_of_emod_four_eq_two hd4
  have : NoZeroDivisors (ℤ√d) := ⟨fun {a b} hab ↦ by
    rcases mul_eq_zero.mp (by rw [← Zsqrtd.norm_mul, hab, Zsqrtd.norm_zero] :
        a.norm * b.norm = 0) with ha | hb
    · exact Or.inl ((Zsqrtd.norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) a).mp ha)
    · exact Or.inr ((Zsqrtd.norm_eq_zero (fun r hr ↦ hd ⟨r, hr⟩) b).mp hb)⟩
  exact NoZeroDivisors.to_isDomain (ℤ√d)

private lemma zsqrtd_charZero (d : ℤ) : CharZero (ℤ√d) := by
  refine ⟨fun m n h ↦ ?_⟩
  have hre : ((m : ℤ√d).re) = ((n : ℤ√d).re) := congrArg Zsqrtd.re h
  simp only [Zsqrtd.re_natCast] at hre
  exact Int.ofNat.inj hre

private lemma infinite_quadruple_mul_two_N {N x y : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    (hxy : ∃ t₁ t₂ : ℤ,
      (⟨x, y⟩ : ℤ√(2 * N)) = ⟨4 * t₁ + 1, 4 * t₂⟩ ∨
      (⟨x, y⟩ : ℤ√(2 * N)) = ⟨4 * t₁ + 1, 4 * t₂ + 2⟩ ∨
      (⟨x, y⟩ : ℤ√(2 * N)) = ⟨4 * t₁ + 3, 4 * t₂⟩ ∨
      (⟨x, y⟩ : ℤ√(2 * N)) = ⟨4 * t₁ + 3, 4 * t₂ + 2⟩ ∨
      (⟨x, y⟩ : ℤ√(2 * N)) = ⟨4 * t₁ + 2, 4 * t₂ + 2⟩) :
    {S : Finset (ℤ√(2 * N)) | S.IsRingDiophantineTuple ⟨2 * N * x, 2 * N * y⟩ 4}.Infinite := by
  have := zsqrtd_isDomain_of_emod_four_eq_two hd4
  have hw : (⟨0, 1⟩ : ℤ√(2 * N)) ≠ 0 := fun h ↦ by
    have him := congrArg Zsqrtd.im h
    simp at him
  have hmul : (⟨2 * N * x, 2 * N * y⟩ : ℤ√(2 * N)) =
      (⟨0, 1⟩ : ℤ√(2 * N)) ^ 2 * ⟨x, y⟩ := by
    apply Zsqrtd.ext <;> simp [sq]
  rw [hmul]
  exact Finset.infinite_isRingDiophantineTuple_four_of_mul_sq (theoremA hd4 hneg1 h6 hxy) hw

private lemma infinite_quadruple_four_of_N_dvd_odd {N a b : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    (ha : a % 2 = 1) (hb : b % 2 = 1) (haN : N ∣ a) (hbN : N ∣ b) :
    {S : Finset (ℤ√(2 * N)) | S.IsRingDiophantineTuple (4 * ⟨a, b⟩) 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  rcases haN with ⟨γ, hγ⟩
  rcases hbN with ⟨γ₁, hγ₁⟩
  have hN2 : N % 2 = 1 := by omega
  have hγ_odd : γ % 2 = 1 := by
    have hmod : (N * γ) % 2 = 1 := hγ ▸ ha
    rw [Int.mul_emod, hN2] at hmod
    omega
  have hγ₁_odd : γ₁ % 2 = 1 := by
    have hmod : (N * γ₁) % 2 = 1 := hγ₁ ▸ hb
    rw [Int.mul_emod, hN2] at hmod
    omega
  have heq : (4 : ℤ√(2 * N)) * ⟨a, b⟩ = ⟨2 * N * (2 * γ), 2 * N * (2 * γ₁)⟩ := by
    apply Zsqrtd.ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, zero_mul, mul_zero, add_zero]
      linear_combination 4 * hγ
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, zero_mul, add_zero]
      linear_combination 4 * hγ₁
  rw [heq]
  refine infinite_quadruple_mul_two_N hd4 hneg1 h6 ⟨(γ - 1) / 2, (γ₁ - 1) / 2, ?_⟩
  right; right; right; right
  ext <;> dsimp <;> omega

private lemma infinite_quadruple_two_of_N_dvd {N a b s₁ s₂ : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    (haN : N ∣ a) (hbN : N ∣ b) (ha4 : a % 4 = s₁) (hb4 : b % 4 = s₂)
    (hs : (s₁ = 1 ∧ s₂ = 0) ∨ (s₁ = 3 ∧ s₂ = 2)) :
    {S : Finset (ℤ√(2 * N)) | S.IsRingDiophantineTuple ⟨2 * a, 2 * b⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  rcases haN with ⟨γ, hγ⟩
  rcases hbN with ⟨γ₁, hγ₁⟩
  have hN4 : N % 4 = 1 := by omega
  have hγ4 : γ % 4 = s₁ := by
    have hmod : (N * γ) % 4 = s₁ := hγ ▸ ha4
    rw [Int.mul_emod, hN4] at hmod
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hγ₁4 : γ₁ % 4 = s₂ := by
    have hmod : (N * γ₁) % 4 = s₂ := hγ₁ ▸ hb4
    rw [Int.mul_emod, hN4] at hmod
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have heq : (⟨2 * a, 2 * b⟩ : ℤ√(2 * N)) = ⟨2 * N * γ, 2 * N * γ₁⟩ := by
    ext <;> dsimp <;> [linear_combination 2 * hγ; linear_combination 2 * hγ₁]
  rw [heq]
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine infinite_quadruple_mul_two_N hd4 hneg1 h6 ⟨(γ - 1) / 4, γ₁ / 4, Or.inl ?_⟩
    ext <;> dsimp <;> omega
  · refine infinite_quadruple_mul_two_N hd4 hneg1 h6
      ⟨(γ - 3) / 4, (γ₁ - 2) / 4, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    ext <;> dsimp <;> omega

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, if $N \mid 12 m + 5$ and $N \mid 6 k + 3$, then infinitely many
$D(4(12m + 5, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{2N}]$. -/
theorem sec5_general_div_48m_20 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    {m k : ℤ} (hm : N ∣ 12 * m + 5) (hk : N ∣ 6 * k + 3) :
    {S : Finset (ℤ√(2 * N)) |
      S.IsRingDiophantineTuple (4 * ⟨12 * m + 5, 6 * k + 3⟩) 4}.Infinite :=
  infinite_quadruple_four_of_N_dvd_odd hd4 hneg1 h6 (by omega) (by omega) hm hk

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, there exist $\beta, \beta_1 \in \mathbb{Z}$ and odd integers
$\gamma, \gamma_1$ with $12\beta + 5 = N\gamma$ and $6\beta_1 + 3 = N\gamma_1$ such that
infinitely many $D(4(12(\alpha N + \beta) + 5, 6(\alpha_1 N + \beta_1) + 3))$-quadruples exist
in $\mathbb{Z}[\sqrt{2N}]$ for all $\alpha, \alpha_1 \in \mathbb{Z}$. -/
theorem sec5_general_48m_20 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N)) :
    ∃ β β₁ : ℤ,
      (∃ γ γ₁ : ℤ, γ % 2 = 1 ∧ γ₁ % 2 = 1 ∧ 12 * β + 5 = N * γ ∧ 6 * β₁ + 3 = N * γ₁) ∧
      ∀ α α₁ : ℤ, {S : Finset (ℤ√(2 * N)) |
        S.IsRingDiophantineTuple
          (4 * ⟨12 * (α * N + β) + 5, 6 * (α₁ * N + β₁) + 3⟩) 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  let q : ℤ := N / 24
  have hN : N = 24 * q + 5 := by dsimp [q]; omega
  refine ⟨2 * q, 12 * q + 2, ⟨1, 3, by decide, by decide, by omega, by omega⟩, fun α α₁ ↦ ?_⟩
  exact sec5_general_div_48m_20 hd4 hneg1 h6
    ⟨12 * α + 1, by rw [hN]; ring⟩ ⟨6 * α₁ + 3, by rw [hN]; ring⟩

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, if $N \mid 12 m + 11$ and $N \mid 6 k + 3$, then infinitely many
$D(4(12m + 11, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{2N}]$. -/
theorem sec5_general_div_48m_44 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    {m k : ℤ} (hm : N ∣ 12 * m + 11) (hk : N ∣ 6 * k + 3) :
    {S : Finset (ℤ√(2 * N)) |
      S.IsRingDiophantineTuple (4 * ⟨12 * m + 11, 6 * k + 3⟩) 4}.Infinite :=
  infinite_quadruple_four_of_N_dvd_odd hd4 hneg1 h6 (by omega) (by omega) hm hk

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, there exist $\beta, \beta_1 \in \mathbb{Z}$ and odd integers
$\gamma, \gamma_1$ with $12\beta + 11 = N\gamma$ and $6\beta_1 + 3 = N\gamma_1$ such that
infinitely many $D(4(12(\alpha N + \beta) + 11, 6(\alpha_1 N + \beta_1) + 3))$-quadruples exist
in $\mathbb{Z}[\sqrt{2N}]$ for all $\alpha, \alpha_1 \in \mathbb{Z}$. -/
theorem sec5_general_48m_44 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N)) :
    ∃ β β₁ : ℤ,
      (∃ γ γ₁ : ℤ, γ % 2 = 1 ∧ γ₁ % 2 = 1 ∧ 12 * β + 11 = N * γ ∧ 6 * β₁ + 3 = N * γ₁) ∧
      ∀ α α₁ : ℤ, {S : Finset (ℤ√(2 * N)) |
        S.IsRingDiophantineTuple
          (4 * ⟨12 * (α * N + β) + 11, 6 * (α₁ * N + β₁) + 3⟩) 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  let q : ℤ := N / 24
  have hN : N = 24 * q + 5 := by dsimp [q]; omega
  refine ⟨14 * q + 2, 12 * q + 2, ⟨7, 3, by decide, by decide, by omega, by omega⟩,
    fun α α₁ ↦ ?_⟩
  exact sec5_general_div_48m_44 hd4 hneg1 h6
    ⟨12 * α + 7, by rw [hN]; ring⟩ ⟨6 * α₁ + 3, by rw [hN]; ring⟩

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, if $N \mid 24 m + 19$ and $N \mid 12 k + 6$, then infinitely many
$D((4(12m + 9) + 2, 4(6k + 3)))$-quadruples exist in $\mathbb{Z}[\sqrt{2N}]$. -/
theorem sec5_general_div_48m_38 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    {m k : ℤ} (hm : N ∣ 24 * m + 19) (hk : N ∣ 12 * k + 6) :
    {S : Finset (ℤ√(2 * N)) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ 4}.Infinite := by
  have heq : (⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ : ℤ√(2 * N)) =
      ⟨2 * (24 * m + 19), 2 * (12 * k + 6)⟩ := by
    ext <;> dsimp <;> ring
  rw [heq]
  exact infinite_quadruple_two_of_N_dvd hd4 hneg1 h6 hm hk (by omega) (by omega)
    (Or.inr ⟨rfl, rfl⟩)

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, there exist $\beta, \beta_1 \in \mathbb{Z}$ and integers $\gamma \equiv 3
\pmod{4}$ and $\gamma_1 \equiv 2 \pmod{4}$ with $24\beta + 19 = N\gamma$ and
$12\beta_1 + 6 = N\gamma_1$ such that infinitely many
$D((4(12(\alpha N + \beta) + 9) + 2, 4(6(\alpha_1 N + \beta_1) + 3)))$-quadruples exist in
$\mathbb{Z}[\sqrt{2N}]$ for all $\alpha, \alpha_1 \in \mathbb{Z}$. -/
theorem sec5_general_48m_38 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N)) :
    ∃ β β₁ : ℤ,
      (∃ γ γ₁ : ℤ, γ % 4 = 3 ∧ γ₁ % 4 = 2 ∧ 24 * β + 19 = N * γ ∧ 12 * β₁ + 6 = N * γ₁) ∧
      ∀ α α₁ : ℤ, {S : Finset (ℤ√(2 * N)) |
        S.IsRingDiophantineTuple
          ⟨4 * (12 * (α * N + β) + 9) + 2, 4 * (6 * (α₁ * N + β₁) + 3)⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  let q : ℤ := N / 24
  have hN : N = 24 * q + 5 := by dsimp [q]; omega
  refine ⟨23 * q + 4, 12 * q + 2, ⟨23, 6, by decide, by decide, by omega, by omega⟩,
    fun α α₁ ↦ ?_⟩
  exact sec5_general_div_48m_38 hd4 hneg1 h6
    ⟨24 * α + 23, by rw [hN]; ring⟩ ⟨12 * α₁ + 6, by rw [hN]; ring⟩

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, if $N \mid 24 m + 1$ and $N \mid 12 k$, then infinitely many
$D((4(12m) + 2, 4(6k)))$-quadruples exist in $\mathbb{Z}[\sqrt{2N}]$. -/
theorem sec5_general_div_48m_2 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N))
    {m k : ℤ} (hm : N ∣ 24 * m + 1) (hk : N ∣ 12 * k) :
    {S : Finset (ℤ√(2 * N)) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m) + 2, 4 * (6 * k)⟩ 4}.Infinite := by
  have heq : (⟨4 * (12 * m) + 2, 4 * (6 * k)⟩ : ℤ√(2 * N)) =
      ⟨2 * (24 * m + 1), 2 * (12 * k)⟩ := by
    ext <;> dsimp <;> ring
  rw [heq]
  exact infinite_quadruple_two_of_N_dvd hd4 hneg1 h6 hm hk (by omega) (by omega)
    (Or.inl ⟨rfl, rfl⟩)

/-- When $d = 2 N \equiv 2 \pmod{4}$ and both $x^2 - d y^2 = -1$ and $x^2 - d y^2 = 6$ are
solvable in integers, there exist $\beta, \beta_1 \in \mathbb{Z}$ and integers $\gamma \equiv 1
\pmod{4}$ and $\gamma_1 \equiv 0 \pmod{4}$ with $24\beta + 1 = N\gamma$ and
$12\beta_1 = N\gamma_1$ such that infinitely many
$D((4(12(\alpha N + \beta)) + 2, 4(6(\alpha_1 N + \beta_1))))$-quadruples exist in
$\mathbb{Z}[\sqrt{2N}]$ for all $\alpha, \alpha_1 \in \mathbb{Z}$. -/
theorem sec5_general_48m_2 {N : ℤ} (hd4 : (2 * N) % 4 = 2)
    (hneg1 : PellNegOneSolvable (2 * N)) (h6 : PellSixSolvable (2 * N)) :
    ∃ β β₁ : ℤ,
      (∃ γ γ₁ : ℤ, γ % 4 = 1 ∧ γ₁ % 4 = 0 ∧ 24 * β + 1 = N * γ ∧ 12 * β₁ = N * γ₁) ∧
      ∀ α α₁ : ℤ, {S : Finset (ℤ√(2 * N)) |
        S.IsRingDiophantineTuple
          ⟨4 * (12 * (α * N + β)) + 2, 4 * (6 * (α₁ * N + β₁))⟩ 4}.Infinite := by
  have hd48 := Zsqrtd.emod_48_eq_ten_of_pell_neg_one_six hd4 hneg1 h6
  let q : ℤ := N / 24
  have hN : N = 24 * q + 5 := by dsimp [q]; omega
  refine ⟨5 * q + 1, 0, ⟨5, 0, by decide, by decide, by omega, by omega⟩, fun α α₁ ↦ ?_⟩
  exact sec5_general_div_48m_2 hd4 hneg1 h6
    ⟨24 * α + 5, by rw [hN]; ring⟩ ⟨12 * α₁, by ring⟩

/-! ### Explicit residue families in $\mathbb{Z}[\sqrt{10}]$ -/

/-- Infinitely many $D(4(12m + 5, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 0 \pmod{5}$ and $k \equiv 2 \pmod{5}$. -/
theorem example1_part1 {m k : ℤ} (hm : m % 5 = 0) (hk : k % 5 = 2) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple (4 * ⟨12 * m + 5, 6 * k + 3⟩) 4}.Infinite :=
  sec5_general_div_48m_20 (N := 5) (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))

/-- Infinitely many $D(4(12m + 11, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 2 \pmod{5}$ and $k \equiv 2 \pmod{5}$. -/
theorem example1_part2 {m k : ℤ} (hm : m % 5 = 2) (hk : k % 5 = 2) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple (4 * ⟨12 * m + 11, 6 * k + 3⟩) 4}.Infinite :=
  sec5_general_div_48m_44 (N := 5) (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))

/-- Infinitely many $D((4(12m + 9) + 2, 4(6k + 3)))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$
whenever $m \equiv 4 \pmod{5}$ and $k \equiv 2 \pmod{5}$. -/
theorem example2_part1 {m k : ℤ} (hm : m % 5 = 4) (hk : k % 5 = 2) :
    {S : Finset (ℤ√10) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ 4}.Infinite :=
  sec5_general_div_48m_38 (N := 5) (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))

/-- Infinitely many $D((4(12m) + 2, 4(6k)))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 1 \pmod{5}$ and $k \equiv 0 \pmod{5}$. -/
theorem example2_part2 {m k : ℤ} (hm : m % 5 = 1) (hk : k % 5 = 0) :
    {S : Finset (ℤ√10) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m) + 2, 4 * (6 * k)⟩ 4}.Infinite :=
  sec5_general_div_48m_2 (N := 5) (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))

private lemma zsqrtd_ten_unit_even_pow (s : ℕ) :
    let z : ℤ√10 := (⟨19, 6⟩ : ℤ√10) ^ (2 * s)
    z.norm = 1 ∧ z.re % 20 = 1 ∧ z.im % 2 = 0 := by
  induction s with
  | zero =>
    refine ⟨?_, by decide, by decide⟩
    rw [mul_zero, pow_zero, Zsqrtd.norm_one]
  | succ s ih =>
    intro z
    have hstep : z = ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)) * ⟨721, 228⟩ := by
      dsimp [z]
      rw [mul_add, pow_add]
      rfl
    rcases ih with ⟨ihn, ihr, ihi⟩
    have hn : z.norm = 1 := by
      rw [hstep, Zsqrtd.norm_mul, ihn, one_mul, Zsqrtd.norm_def]
      decide
    have hr : z.re % 20 = 1 := by
      rw [hstep, Zsqrtd.re_mul]
      dsimp
      obtain ⟨qx, hqx⟩ : ∃ qx, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re = 20 * qx + 1 :=
        ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re / 20, by omega⟩
      obtain ⟨qy, hqy⟩ : ∃ qy, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im = 2 * qy :=
        ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im / 2, by omega⟩
      rw [hqx, hqy]
      omega
    have hi : z.im % 2 = 0 := by
      rw [hstep, Zsqrtd.im_mul]
      dsimp
      omega
    exact ⟨hn, hr, hi⟩

private lemma infinite_genPell_ten_even_pow {x₀ y₀ : ℤ} (hx₀ : 1 ≤ x₀) (hy₀ : 1 ≤ y₀) :
    (Set.range (fun s : ℕ ↦ (⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨x₀, y₀⟩)).Infinite := by
  have hmono : StrictMono (fun s : ℕ ↦ Pell.genPellX 10 19 6 x₀ y₀ (2 * s)) :=
    (Pell.genPellX_strictMono (by decide) (by decide) (by decide) hx₀ hy₀).comp
      (fun a b hab ↦ by omega)
  refine Set.infinite_range_of_injective fun s₁ s₂ hs ↦ ?_
  have hs' : (⟨19, 6⟩ : ℤ√10) ^ (2 * s₁) * ⟨x₀, y₀⟩ =
      (⟨19, 6⟩ : ℤ√10) ^ (2 * s₂) * ⟨x₀, y₀⟩ := hs
  have hre : Pell.genPellX 10 19 6 x₀ y₀ (2 * s₁) = Pell.genPellX 10 19 6 x₀ y₀ (2 * s₂) := by
    rw [Pell.genPellX_def, Pell.genPellZsqrtd_def, Pell.genPellX_def, Pell.genPellZsqrtd_def]
    exact congrArg Zsqrtd.re hs'
  exact hmono.injective hre

private lemma infinite_quadruple_ten_of_mod_ten {n c α : ℤ√10} (K : ℤ) (hK : K = 10 ∨ K = -10)
    (h3n : 3 * n = (c + α) * (c - α)) (hc_re : c.re % 2 = 0) (hc_im : c.im % 2 = 1)
    {A : Set (ℤ√10)} (hA_inf : A.Infinite)
    (hA_spec : ∀ a ∈ A, a.norm = K ∧ a.re % 10 = 0 ∧
      (c.re - a.re) % 2 = 0 ∧ (c.im - a.im) % 2 = 0 ∧
      (((c.re - a.re) / 2) ^ 2 - n.re) % 10 = 0) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite := by
  have := zsqrtd_isDomain_of_emod_four_eq_two (d := 10) (by decide)
  have := zsqrtd_charZero 10
  have hc : c ≠ 0 := fun h ↦ by
    have him := congrArg Zsqrtd.im h
    simp at him
    omega
  have hc2 : c ^ 2 ≠ 4 * n := fun h ↦ by
    have hre := congrArg Zsqrtd.re h
    obtain ⟨qx, hqx⟩ : ∃ qx, c.re = 2 * qx := ⟨c.re / 2, by omega⟩
    obtain ⟨qy, hqy⟩ : ∃ qy, c.im = 2 * qy + 1 := ⟨c.im / 2, by omega⟩
    have hlhs : (c ^ 2).re = 4 * (qx ^ 2 + 10 * qy ^ 2 + 10 * qy + 2) + 2 := by
      rw [sq, Zsqrtd.re_mul, hqx, hqy]; ring
    have hrhs : (4 * n).re = 4 * n.re := by
      simp [Zsqrtd.re_mul]
    rw [hlhs, hrhs] at hre
    omega
  refine Finset.infinite_isRingDiophantineTuple_four_of_euler h3n hc hc2 hA_inf fun a ha ↦ ?_
  obtain ⟨hnorm, hare, hcre, hcim, hsq10⟩ := hA_spec a ha
  have hK0 : K ≠ 0 := by rcases hK with rfl | rfl <;> decide
  set r : ℤ√10 := ⟨(c.re - a.re) / 2, (c.im - a.im) / 2⟩
  have hr_sq_re : (r ^ 2 - n).re % 10 = 0 := by
    rw [Zsqrtd.re_sub, sq, Zsqrtd.re_mul]
    dsimp [r]
    have hid : ((c.re - a.re) / 2) * ((c.re - a.re) / 2) +
        10 * ((c.im - a.im) / 2) * ((c.im - a.im) / 2) - n.re =
        (((c.re - a.re) / 2) ^ 2 - n.re) + 10 * (((c.im - a.im) / 2) ^ 2) := by ring
    rw [hid]
    omega
  obtain ⟨qd, hqd⟩ := Int.dvd_of_emod_eq_zero hr_sq_re
  obtain ⟨qa, hqa⟩ := Int.dvd_of_emod_eq_zero hare
  have hdiv10_re : ((r ^ 2 - n) * star a).re % 10 = 0 := by
    rw [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star, hqd, hqa]
    have hid : 10 * qd * (10 * qa) + 10 * (r ^ 2 - n).im * -a.im =
        10 * (10 * qd * qa + (r ^ 2 - n).im * -a.im) := by ring
    omega
  have hdiv10_im : ((r ^ 2 - n) * star a).im % 10 = 0 := by
    rw [Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, hqd, hqa]
    have hid : 10 * qd * -a.im + (r ^ 2 - n).im * (10 * qa) =
        10 * (qd * -a.im + (r ^ 2 - n).im * qa) := by ring
    omega
  refine exists_r_b_of_dvd_norm hK0 hnorm hcre hcim ?_ ?_
  · rcases hK with rfl | rfl
    · exact hdiv10_re
    · exact Int.emod_eq_zero_of_dvd (neg_dvd.mpr (Int.dvd_of_emod_eq_zero hdiv10_re))
  · rcases hK with rfl | rfl
    · exact hdiv10_im
    · exact Int.emod_eq_zero_of_dvd (neg_dvd.mpr (Int.dvd_of_emod_eq_zero hdiv10_im))

private lemma mod_five_sq_add_one {m : ℤ} (hm : m % 5 = 2 ∨ m % 5 = 3) :
    (m ^ 2 + 1) % 5 = 0 := by
  have hsq : (m ^ 2) % 5 = ((m % 5) * (m % 5)) % 5 := by
    rw [sq]; exact Int.mul_emod m m 5
  rcases hm with h | h <;> rw [h] at hsq <;> omega

private lemma mod_five_mul_succ {m : ℤ} (hm : m % 5 = 0 ∨ m % 5 = 4) :
    (m * (m + 1)) % 5 = 0 := by
  rcases hm with h | h
  · rw [Int.mul_emod, h]; simp
  · rw [Int.mul_emod, Int.add_emod, h]; simp

private lemma mod_five_sub_one_two {m : ℤ} (hm : m % 5 = 1 ∨ m % 5 = 2) :
    ((m - 1) * (m - 2)) % 5 = 0 := by
  rcases hm with h | h
  · have h1 : (m - 1) % 5 = 0 := by omega
    rw [Int.mul_emod, h1]; simp
  · have h2 : (m - 2) % 5 = 0 := by omega
    rw [Int.mul_emod, h2]; simp

private lemma mod_five_sub_three_four {m : ℤ} (hm : m % 5 = 3 ∨ m % 5 = 4) :
    ((m - 3) * (m - 4)) % 5 = 0 := by
  rcases hm with h | h
  · have h1 : (m - 3) % 5 = 0 := by omega
    rw [Int.mul_emod, h1]; simp
  · have h2 : (m - 4) % 5 = 0 := by omega
    rw [Int.mul_emod, h2]; simp

private lemma ten_odd_pow_props (s : ℕ) :
    let a : ℤ√10 := (⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩
    a.norm = -10 ∧ a.re % 20 = 0 ∧ a.im % 10 = 9 := by
  intro a
  have ha_eq : a = ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)) * ⟨60, 19⟩ := by
    dsimp [a]
    rw [pow_succ, mul_assoc]
    rfl
  obtain ⟨zn, zr, zi⟩ := zsqrtd_ten_unit_even_pow s
  have hn : a.norm = -10 := by
    rw [ha_eq, Zsqrtd.norm_mul, zn, one_mul, Zsqrtd.norm_def]
    decide
  obtain ⟨qx, hqx⟩ : ∃ qx, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re = 20 * qx + 1 :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re / 20, by omega⟩
  obtain ⟨qy, hqy⟩ : ∃ qy, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im = 2 * qy :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im / 2, by omega⟩
  have hr : a.re % 20 = 0 := by
    rw [ha_eq, Zsqrtd.re_mul, hqx, hqy]
    dsimp
    omega
  have hi : a.im % 10 = 9 := by
    rw [ha_eq, Zsqrtd.im_mul, hqx, hqy]
    dsimp
    omega
  exact ⟨hn, hr, hi⟩

private lemma ten_even_pow_props (s : ℕ) :
    let a : ℤ√10 := (⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩
    a.norm = 10 ∧ a.re % 20 = 10 ∧ a.im % 10 = 3 := by
  intro a
  obtain ⟨zn, zr, zi⟩ := zsqrtd_ten_unit_even_pow s
  have hn : a.norm = 10 := by
    dsimp [a]
    rw [Zsqrtd.norm_mul, zn, one_mul, Zsqrtd.norm_def]
    decide
  obtain ⟨qx, hqx⟩ : ∃ qx, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re = 20 * qx + 1 :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).re / 20, by omega⟩
  obtain ⟨qy, hqy⟩ : ∃ qy, ((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im = 2 * qy :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s)).im / 2, by omega⟩
  have hr : a.re % 20 = 10 := by
    change (((⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩).re) % 20 = 10
    rw [Zsqrtd.re_mul, hqx, hqy]
    dsimp
    omega
  have hi : a.im % 10 = 3 := by
    change (((⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩).im) % 10 = 3
    rw [Zsqrtd.im_mul, hqx, hqy]
    dsimp
    omega
  exact ⟨hn, hr, hi⟩

private lemma infinite_quadruple_ten_of_odd_pow {n c α : ℤ√10}
    (h3n : 3 * n = (c + α) * (c - α)) (hcre : c.re % 2 = 0) (hcim : c.im % 2 = 1)
    (hmod : ∀ qa : ℤ, ((c.re / 2 - 10 * qa) ^ 2 - n.re) % 10 = 0) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite := by
  have hA_inf : (Set.range (fun s : ℕ ↦ (⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩)).Infinite := by
    have hfun : (fun s : ℕ ↦ (⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩) =
        (fun s : ℕ ↦ (⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨60, 19⟩) := by
      funext s; rw [pow_succ, mul_assoc]; rfl
    rw [hfun]
    exact infinite_genPell_ten_even_pow (by decide) (by decide)
  refine infinite_quadruple_ten_of_mod_ten (-10) (Or.inr rfl) h3n hcre hcim hA_inf ?_
  rintro a ⟨s, rfl⟩
  dsimp only
  obtain ⟨an, ar, ai⟩ := ten_odd_pow_props s
  refine ⟨an, by omega, by omega, by omega, ?_⟩
  obtain ⟨qa, hqa⟩ : ∃ qa, (((⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩).re) = 20 * qa :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩).re / 20, by omega⟩
  have hdiv : (c.re - ((⟨19, 6⟩ : ℤ√10) ^ (2 * s + 1) * ⟨0, 1⟩).re) / 2 =
      c.re / 2 - 10 * qa := by omega
  rw [hdiv]
  exact hmod qa

private lemma infinite_quadruple_ten_of_even_pow {n c α : ℤ√10}
    (h3n : 3 * n = (c + α) * (c - α)) (hcre : c.re % 2 = 0) (hcim : c.im % 2 = 1)
    (hmod : ∀ qa : ℤ, ((c.re / 2 - 5 - 10 * qa) ^ 2 - n.re) % 10 = 0) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite := by
  refine infinite_quadruple_ten_of_mod_ten 10 (Or.inl rfl) h3n hcre hcim
    (infinite_genPell_ten_even_pow (x₀ := 10) (y₀ := 3) (by decide) (by decide)) ?_
  rintro a ⟨s, rfl⟩
  dsimp only
  obtain ⟨an, ar, ai⟩ := ten_even_pow_props s
  refine ⟨an, by omega, by omega, by omega, ?_⟩
  obtain ⟨qa, hqa⟩ : ∃ qa, (((⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩).re) = 20 * qa + 10 :=
    ⟨((⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩).re / 20, by omega⟩
  have hdiv : (c.re - ((⟨19, 6⟩ : ℤ√10) ^ (2 * s) * ⟨10, 3⟩).re) / 2 =
      c.re / 2 - 5 - 10 * qa := by omega
  rw [hdiv]
  exact hmod qa

/-- Infinitely many $D(4(12m + 5, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 2 \text{ or } 3 \pmod{5}$. -/
theorem example3_part1 {m k : ℤ} (hm : m % 5 = 2 ∨ m % 5 = 3) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple (4 * ⟨12 * m + 5, 6 * k + 3⟩) 4}.Infinite := by
  let n : ℤ√10 := 4 * ⟨12 * m + 5, 6 * k + 3⟩
  let c : ℤ√10 := ⟨60 * k + 36 * m + 36, 18 * k + 12 * m + 17⟩
  let α : ℤ√10 := ⟨-60 * k - 36 * m - 54, -18 * k - 12 * m - 11⟩
  refine infinite_quadruple_ten_of_odd_pow (n := n) (c := c) (α := α)
    (by apply Zsqrtd.ext <;> dsimp [n, c, α] <;> ring)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega) fun qa ↦ ?_
  have hc2 : c.re / 2 - 10 * qa = 30 * k + 18 * m + 18 - 10 * qa := by dsimp only [c]; omega
  obtain ⟨q5, hq5⟩ := Int.dvd_of_emod_eq_zero (mod_five_sq_add_one hm)
  have hmod10 : (30 * k + 18 * m + 18 - 10 * qa) ^ 2 - n.re =
      10 * (90 * k ^ 2 + 108 * k * m + 108 * k - 60 * k * qa + 32 * m ^ 2 + 60 * m -
        36 * m * qa + 30 - 36 * qa + 10 * qa ^ 2 + 2 * q5) := by
    have hnre : n.re = 48 * m + 20 := by dsimp [n]; simp; ring
    rw [hnre]; linear_combination 4 * hq5
  rw [hc2, hmod10, Int.mul_emod_right]

/-- Infinitely many $D(4(12m + 11, 6k + 3))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 0 \text{ or } 4 \pmod{5}$. -/
theorem example3_part2 {m k : ℤ} (hm : m % 5 = 0 ∨ m % 5 = 4) :
    {S : Finset (ℤ√10) | S.IsRingDiophantineTuple (4 * ⟨12 * m + 11, 6 * k + 3⟩) 4}.Infinite := by
  let n : ℤ√10 := 4 * ⟨12 * m + 11, 6 * k + 3⟩
  let c : ℤ√10 := ⟨60 * k + 36 * m + 54, 18 * k + 12 * m + 23⟩
  let α : ℤ√10 := ⟨-60 * k - 36 * m - 72, -18 * k - 12 * m - 17⟩
  refine infinite_quadruple_ten_of_even_pow (n := n) (c := c) (α := α)
    (by apply Zsqrtd.ext <;> dsimp [n, c, α] <;> ring)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega) fun qa ↦ ?_
  have hc2 : c.re / 2 - 5 - 10 * qa = 30 * k + 18 * m + 22 - 10 * qa := by dsimp only [c]; omega
  obtain ⟨q5, hq5⟩ := Int.dvd_of_emod_eq_zero (mod_five_mul_succ hm)
  have hmod10 : (30 * k + 18 * m + 22 - 10 * qa) ^ 2 - n.re =
      10 * (90 * k ^ 2 + 108 * k * m + 132 * k - 60 * k * qa + 32 * m ^ 2 + 74 * m -
        36 * m * qa + 44 - 44 * qa + 10 * qa ^ 2 + 2 * q5) := by
    have hnre : n.re = 48 * m + 44 := by dsimp [n]; simp; ring
    rw [hnre]; linear_combination 4 * hq5
  rw [hc2, hmod10, Int.mul_emod_right]

/-- Infinitely many $D((4(12m + 9) + 2, 4(6k + 3)))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$
whenever $m \equiv 1 \text{ or } 2 \pmod{5}$. -/
theorem example4_part1 {m k : ℤ} (hm : m % 5 = 1 ∨ m % 5 = 2) :
    {S : Finset (ℤ√10) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ 4}.Infinite := by
  let n : ℤ√10 := ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩
  let c : ℤ√10 := ⟨-60 * k + 48 * m + 10, 24 * k - 12 * m + 3⟩
  let α : ℤ√10 := ⟨60 * k - 48 * m - 6, -24 * k + 12 * m - 2⟩
  refine infinite_quadruple_ten_of_even_pow (n := n) (c := c) (α := α)
    (by apply Zsqrtd.ext <;> dsimp [n, c, α] <;> ring)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega) fun qa ↦ ?_
  have hc2 : c.re / 2 - 5 - 10 * qa = -30 * k + 24 * m - 10 * qa := by dsimp only [c]; omega
  obtain ⟨q5, hq5⟩ := Int.dvd_of_emod_eq_zero (mod_five_sub_one_two hm)
  have hmod10 : (-30 * k + 24 * m - 10 * qa) ^ 2 - n.re =
      10 * (90 * k ^ 2 - 144 * k * m + 60 * k * qa + 57 * m ^ 2 - 48 * m * qa - 3 * m -
        5 + 10 * qa ^ 2 + 3 * q5) := by
    have hnre : n.re = 48 * m + 38 := by dsimp [n]; ring
    rw [hnre]; linear_combination 6 * hq5
  rw [hc2, hmod10, Int.mul_emod_right]

/-- Infinitely many $D((4(12m) + 2, 4(6k)))$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ whenever
$m \equiv 3 \text{ or } 4 \pmod{5}$. -/
theorem example4_part2 {m k : ℤ} (hm : m % 5 = 3 ∨ m % 5 = 4) :
    {S : Finset (ℤ√10) |
      S.IsRingDiophantineTuple ⟨4 * (12 * m) + 2, 4 * (6 * k)⟩ 4}.Infinite := by
  let n : ℤ√10 := ⟨4 * (12 * m) + 2, 4 * (6 * k)⟩
  let c : ℤ√10 := ⟨60 * k - 24 * m, -12 * k + 12 * m + 1⟩
  let α : ℤ√10 := ⟨-60 * k + 24 * m + 2, 12 * k - 12 * m⟩
  refine infinite_quadruple_ten_of_odd_pow (n := n) (c := c) (α := α)
    (by apply Zsqrtd.ext <;> dsimp [n, c, α] <;> ring)
    (by dsimp only [c]; omega) (by dsimp only [c]; omega) fun qa ↦ ?_
  have hc2 : c.re / 2 - 10 * qa = 30 * k - 12 * m - 10 * qa := by dsimp only [c]; omega
  obtain ⟨q5, hq5⟩ := Int.dvd_of_emod_eq_zero (mod_five_sub_three_four hm)
  have hmod10 : (30 * k - 12 * m - 10 * qa) ^ 2 - n.re =
      10 * (90 * k ^ 2 - 72 * k * m - 60 * k * qa + 14 * m ^ 2 - 2 * m + 24 * m * qa +
        10 * qa ^ 2 - 5 + 2 * q5) := by
    have hnre : n.re = 48 * m + 2 := by dsimp [n]; ring
    rw [hnre]; linear_combination 4 * hq5
  rw [hc2, hmod10, Int.mul_emod_right]

/-- For the even exponent $t = 2$, the element $a = (19 + 6\sqrt{10})^2 \sqrt{10} \in
\mathbb{Z}[\sqrt{10}]$ has norm $-10$ but is not of the form $(20\alpha, 10\beta - 1)$. -/
theorem sec5_example3_even_pow_counterexample :
    let a : ℤ√10 := (⟨19, 6⟩ : ℤ√10) ^ 2 * ⟨0, 1⟩
    a.norm = -10 ∧ ¬ ∃ α β : ℤ, a = ⟨20 * α, 10 * β - 1⟩ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    decide
  · rintro ⟨α, β, h⟩
    have him := congrArg Zsqrtd.im h
    have ha : a.im = 721 := by decide
    rw [ha] at him
    dsimp only at him
    omega

/-- For the odd exponent $t = 1$, the element $a = (19 + 6\sqrt{10})(10 + 3\sqrt{10}) \in
\mathbb{Z}[\sqrt{10}]$ has norm $10$ but is not of the form $(20\alpha + 10, 10\beta + 3)$. -/
theorem sec5_example4_odd_pow_counterexample :
    let a : ℤ√10 := (⟨19, 6⟩ : ℤ√10) ^ 1 * ⟨10, 3⟩
    a.norm = 10 ∧ ¬ ∃ α β : ℤ, a = ⟨20 * α + 10, 10 * β + 3⟩ := by
  intro a
  refine ⟨?_, ?_⟩
  · rw [Zsqrtd.norm_def]
    decide
  · rintro ⟨α, β, h⟩
    have him := congrArg Zsqrtd.im h
    have ha : a.im = 117 := by decide
    rw [ha] at him
    dsimp only at him
    omega

/-! ### Exceptional sets, counterexamples, and classification in $\mathbb{Z}[\sqrt{10}]$ -/

/-- First exceptional set of $n \in \mathbb{Z}[\sqrt{10}]$ of the form $4(12m + 5, 6k + 3)$ not
covered by the existence theorems. -/
@[expose] def exceptionalS1 : Set (ℤ√10) :=
  {n : ℤ√10 | ∃ m k : ℤ, n = 4 * ⟨12 * m + 5, 6 * k + 3⟩ ∧
    ((m % 5 = 0 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
      m % 5 = 1 ∨ m % 5 = 4)}

/-- Definitional equality for `exceptionalS1`. -/
theorem exceptionalS1_def :
    exceptionalS1 = {n : ℤ√10 | ∃ m k : ℤ, n = 4 * ⟨12 * m + 5, 6 * k + 3⟩ ∧
      ((m % 5 = 0 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 1 ∨ m % 5 = 4)} :=
  rfl

/-- Membership characterization of `exceptionalS1`. -/
@[simp]
theorem mem_exceptionalS1_iff {n : ℤ√10} :
    n ∈ exceptionalS1 ↔ ∃ m k : ℤ, n = 4 * ⟨12 * m + 5, 6 * k + 3⟩ ∧
      ((m % 5 = 0 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 1 ∨ m % 5 = 4) :=
  Iff.rfl

/-- Second exceptional set of $n \in \mathbb{Z}[\sqrt{10}]$ of the form $4(12m + 11, 6k + 3)$
not covered by the existence theorems. -/
@[expose] def exceptionalS2 : Set (ℤ√10) :=
  {n : ℤ√10 | ∃ m k : ℤ, n = 4 * ⟨12 * m + 11, 6 * k + 3⟩ ∧
    ((m % 5 = 2 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
      m % 5 = 1 ∨ m % 5 = 3)}

/-- Definitional equality for `exceptionalS2`. -/
theorem exceptionalS2_def :
    exceptionalS2 = {n : ℤ√10 | ∃ m k : ℤ, n = 4 * ⟨12 * m + 11, 6 * k + 3⟩ ∧
      ((m % 5 = 2 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 1 ∨ m % 5 = 3)} :=
  rfl

/-- Membership characterization of `exceptionalS2`. -/
@[simp]
theorem mem_exceptionalS2_iff {n : ℤ√10} :
    n ∈ exceptionalS2 ↔ ∃ m k : ℤ, n = 4 * ⟨12 * m + 11, 6 * k + 3⟩ ∧
      ((m % 5 = 2 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 1 ∨ m % 5 = 3) :=
  Iff.rfl

/-- Third exceptional set of $n \in \mathbb{Z}[\sqrt{10}]$ of the form
$(4(12m + 9) + 2, 4(6k + 3))$ not covered by the existence theorems. -/
@[expose] def exceptionalS3 : Set (ℤ√10) :=
  {n : ℤ√10 | ∃ m k : ℤ, n = ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ ∧
    ((m % 5 = 4 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
      m % 5 = 0 ∨ m % 5 = 3)}

/-- Definitional equality for `exceptionalS3`. -/
theorem exceptionalS3_def :
    exceptionalS3 = {n : ℤ√10 | ∃ m k : ℤ, n = ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ ∧
      ((m % 5 = 4 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 3)} :=
  rfl

/-- Membership characterization of `exceptionalS3`. -/
@[simp]
theorem mem_exceptionalS3_iff {n : ℤ√10} :
    n ∈ exceptionalS3 ↔ ∃ m k : ℤ, n = ⟨4 * (12 * m + 9) + 2, 4 * (6 * k + 3)⟩ ∧
      ((m % 5 = 4 ∧ (k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 3) :=
  Iff.rfl

/-- Fourth exceptional set of $n \in \mathbb{Z}[\sqrt{10}]$ of the sharp form $(48m + 2, 24k)$
not covered by the existence theorems. -/
@[expose] def exceptionalS4 : Set (ℤ√10) :=
  {n : ℤ√10 | ∃ m k : ℤ, n = ⟨48 * m + 2, 24 * k⟩ ∧
    ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
      m % 5 = 0 ∨ m % 5 = 2)}

/-- Definitional equality for `exceptionalS4`. -/
theorem exceptionalS4_def :
    exceptionalS4 = {n : ℤ√10 | ∃ m k : ℤ, n = ⟨48 * m + 2, 24 * k⟩ ∧
      ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 2)} :=
  rfl

/-- Membership characterization of `exceptionalS4`. -/
@[simp]
theorem mem_exceptionalS4_iff {n : ℤ√10} :
    n ∈ exceptionalS4 ↔ ∃ m k : ℤ, n = ⟨48 * m + 2, 24 * k⟩ ∧
      ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 2) :=
  Iff.rfl

/-- The union of the four exceptional sets in $\mathbb{Z}[\sqrt{10}]$ where the existence of
infinitely many $D(n)$-quadruples remains open. -/
@[expose] def exceptionalSetTen : Set (ℤ√10) :=
  exceptionalS1 ∪ exceptionalS2 ∪ exceptionalS3 ∪ exceptionalS4

/-- Definitional equality for `exceptionalSetTen`. -/
theorem exceptionalSetTen_def :
    exceptionalSetTen = exceptionalS1 ∪ exceptionalS2 ∪ exceptionalS3 ∪ exceptionalS4 :=
  rfl

/-- Membership characterization of `exceptionalSetTen`. -/
@[simp]
theorem mem_exceptionalSetTen_iff {n : ℤ√10} :
    n ∈ exceptionalSetTen ↔
      n ∈ exceptionalS1 ∨ n ∈ exceptionalS2 ∨ n ∈ exceptionalS3 ∨ n ∈ exceptionalS4 := by
  simp only [exceptionalSetTen, Set.mem_union, or_assoc]

/-- The printed version of the fourth exceptional set with $(48m + 2, 36k)$ in place of
$(48m + 2, 24k)$. -/
@[expose] def exceptionalS4Printed : Set (ℤ√10) :=
  {n : ℤ√10 | ∃ m k : ℤ, n = ⟨48 * m + 2, 36 * k⟩ ∧
    ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
      m % 5 = 0 ∨ m % 5 = 2)}

/-- Definitional equality for `exceptionalS4Printed`. -/
theorem exceptionalS4Printed_def :
    exceptionalS4Printed = {n : ℤ√10 | ∃ m k : ℤ, n = ⟨48 * m + 2, 36 * k⟩ ∧
      ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 2)} :=
  rfl

/-- Membership characterization of `exceptionalS4Printed`. -/
@[simp]
theorem mem_exceptionalS4Printed_iff {n : ℤ√10} :
    n ∈ exceptionalS4Printed ↔ ∃ m k : ℤ, n = ⟨48 * m + 2, 36 * k⟩ ∧
      ((m % 5 = 1 ∧ (k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4)) ∨
        m % 5 = 0 ∨ m % 5 = 2) :=
  Iff.rfl

/-- The element $n_0 = 2 + 24\sqrt{10} \in \mathbb{Z}[\sqrt{10}]$ lies in the candidate set
and the sharp fourth exceptional set, is omitted from the union of the first three exceptional
sets with the printed fourth exceptional set, and is not covered by any of the existence
theorems. -/
theorem erratum_sec5_two_twentyFour_uncovered :
    let n₀ : ℤ√10 := ⟨2, 24⟩
    n₀ ∈ candidateSet 10 ∧
      n₀ ∉ exceptionalS1 ∪ exceptionalS2 ∪ exceptionalS3 ∪ exceptionalS4Printed ∧
      n₀ ∈ exceptionalS4 ∧
      (¬ ∃ m k : ℤ, n₀ = ⟨4 * m + 1, 4 * k⟩ ∨ n₀ = ⟨4 * m + 1, 4 * k + 2⟩ ∨
        n₀ = ⟨4 * m + 3, 4 * k⟩ ∨ n₀ = ⟨4 * m + 3, 4 * k + 2⟩ ∨
        n₀ = ⟨4 * m + 2, 4 * k + 2⟩) ∧
      (∀ m k : ℤ, n₀ = ⟨4 * m, 4 * k⟩ → m % 6 = 5 ∧ k % 6 = 3) ∧
      (∀ m k : ℤ, n₀ = ⟨4 * m + 2, 4 * k⟩ →
        (m % 12 = 9 ∧ k % 6 = 3) ∨ (m % 12 = 0 ∧ k % 6 = 0)) ∧
      (∀ m k : ℤ, n₀ = ⟨4 * (12 * m) + 2, 4 * (6 * k)⟩ →
        ¬ (m % 5 = 1 ∧ k % 5 = 0) ∧ m % 5 ≠ 3 ∧ m % 5 ≠ 4) := by
  intro n₀
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_candidateSet_iff]
    refine ⟨0, 6, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    ext <;> norm_num
  · rintro (((⟨m, k, h, _⟩ | ⟨m, k, h, _⟩) | ⟨m, k, h, _⟩) | ⟨m, k, h, _⟩)
    · have hre := congrArg Zsqrtd.re h
      simp [n₀, Zsqrtd.re_mul] at hre
      omega
    · have hre := congrArg Zsqrtd.re h
      simp [n₀, Zsqrtd.re_mul] at hre
      omega
    · have hre := congrArg Zsqrtd.re h
      dsimp [n₀] at hre
      omega
    · have him := congrArg Zsqrtd.im h
      dsimp [n₀] at him
      omega
  · rw [mem_exceptionalS4_iff]
    exact ⟨0, 1, by ext <;> norm_num, Or.inr (Or.inl rfl)⟩
  · rintro ⟨m, k, h | h | h | h | h⟩
    · have hre := congrArg Zsqrtd.re h; dsimp [n₀] at hre; omega
    · have hre := congrArg Zsqrtd.re h; dsimp [n₀] at hre; omega
    · have hre := congrArg Zsqrtd.re h; dsimp [n₀] at hre; omega
    · have hre := congrArg Zsqrtd.re h; dsimp [n₀] at hre; omega
    · have him := congrArg Zsqrtd.im h; dsimp [n₀] at him; omega
  · intro m k h
    have hre := congrArg Zsqrtd.re h
    dsimp [n₀] at hre
    omega
  · intro m k h
    have hre := congrArg Zsqrtd.re h
    have him := congrArg Zsqrtd.im h
    dsimp [n₀] at hre him
    right
    omega
  · intro m k h
    have hre := congrArg Zsqrtd.re h
    dsimp [n₀] at hre
    have hm0 : m = 0 := by omega
    subst hm0
    omega

/-- Complete $\mathbb{Z}[\sqrt{10}]$ classification outside the exceptional set: no
$D(n)$-quadruple exists for $n$ in the obstructed set, and infinitely many $D(n)$-quadruples
exist in $\mathbb{Z}[\sqrt{10}]$ for every $n$ in the candidate set outside the exceptional
set. -/
theorem classification_ten_complete :
    ∀ n : ℤ√10,
      (n ∈ obstructedSet 10 → ¬ ∃ S : Finset (ℤ√10), S.IsRingDiophantineTuple n 4) ∧
      (n ∈ candidateSet 10 \ exceptionalSetTen →
        {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite) := by
  intro n
  refine ⟨fun hn ↦ not_exists_quadruple_of_mem_obstructedSet (by decide) hn, ?_⟩
  rintro ⟨hnT, hnE⟩
  rw [mem_candidateSet_iff] at hnT
  rw [mem_exceptionalSetTen_iff] at hnE
  rcases hnT with ⟨m, k, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
  · by_cases hmk : m % 6 = 5 ∧ k % 6 = 3
    · rcases hmk with ⟨hm6, hk6⟩
      let M : ℤ := m / 6
      let k' : ℤ := k / 6
      have hm_eq : m = 6 * M + 5 := by dsimp [M]; omega
      have hk_eq : k = 6 * k' + 3 := by dsimp [k']; omega
      rcases (by omega : M % 2 = 0 ∨ M % 2 = 1) with hM0 | hM1
      · let m₀ : ℤ := M / 2
        have heq : (⟨4 * m, 4 * k⟩ : ℤ√10) = 4 * ⟨12 * m₀ + 5, 6 * k' + 3⟩ := by
          ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, m₀] <;> omega
        rw [heq]
        by_cases h1 : m₀ % 5 = 0 ∧ k' % 5 = 2
        · exact example1_part1 h1.1 h1.2
        · by_cases h3 : m₀ % 5 = 2 ∨ m₀ % 5 = 3
          · exact example3_part1 h3
          · exfalso
            apply hnE
            left
            rw [mem_exceptionalS1_iff]
            exact ⟨m₀, k', heq, by omega⟩
      · let m₀ : ℤ := M / 2
        have heq : (⟨4 * m, 4 * k⟩ : ℤ√10) = 4 * ⟨12 * m₀ + 11, 6 * k' + 3⟩ := by
          ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul, m₀] <;> omega
        rw [heq]
        by_cases h1 : m₀ % 5 = 2 ∧ k' % 5 = 2
        · exact example1_part2 h1.1 h1.2
        · by_cases h3 : m₀ % 5 = 0 ∨ m₀ % 5 = 4
          · exact example3_part2 h3
          · exfalso
            apply hnE
            right; left
            rw [mem_exceptionalS2_iff]
            exact ⟨m₀, k', heq, by omega⟩
    · exact theorem1_2 (by decide) pellNegOneSolvable_ten pellSixSolvable_ten hmk
  · exact theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten ⟨m, k, Or.inl rfl⟩
  · exact theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
      ⟨m, k, Or.inr (Or.inl rfl)⟩
  · by_cases hmk : ¬ (m % 12 = 9 ∧ k % 6 = 3) ∧ ¬ (m % 12 = 0 ∧ k % 6 = 0)
    · exact theorem1_3 (by decide) pellNegOneSolvable_ten pellSixSolvable_ten hmk
    · rcases not_and_or.mp hmk with h93 | h00
      · have h93' : m % 12 = 9 ∧ k % 6 = 3 := not_not.mp h93
        let m₀ : ℤ := m / 12
        let k₀ : ℤ := k / 6
        have heq : (⟨4 * m + 2, 4 * k⟩ : ℤ√10) =
            ⟨4 * (12 * m₀ + 9) + 2, 4 * (6 * k₀ + 3)⟩ := by
          ext <;> dsimp [m₀, k₀] <;> omega
        rw [heq]
        by_cases h2 : m₀ % 5 = 4 ∧ k₀ % 5 = 2
        · exact example2_part1 h2.1 h2.2
        · by_cases h4 : m₀ % 5 = 1 ∨ m₀ % 5 = 2
          · exact example4_part1 h4
          · exfalso
            apply hnE
            right; right; left
            rw [mem_exceptionalS3_iff]
            exact ⟨m₀, k₀, heq, by omega⟩
      · have h00' : m % 12 = 0 ∧ k % 6 = 0 := not_not.mp h00
        let m₀ : ℤ := m / 12
        let k₀ : ℤ := k / 6
        have heq : (⟨4 * m + 2, 4 * k⟩ : ℤ√10) = ⟨4 * (12 * m₀) + 2, 4 * (6 * k₀)⟩ := by
          ext <;> dsimp [m₀, k₀] <;> omega
        rw [heq]
        by_cases h2 : m₀ % 5 = 1 ∧ k₀ % 5 = 0
        · exact example2_part2 h2.1 h2.2
        · by_cases h4 : m₀ % 5 = 3 ∨ m₀ % 5 = 4
          · exact example4_part2 h4
          · exfalso
            apply hnE
            right; right; right
            rw [mem_exceptionalS4_iff]
            refine ⟨m₀, k₀, ?_, by omega⟩
            ext <;> dsimp [m₀, k₀] <;> omega
  · exact theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
      ⟨m, k, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  · exact theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
      ⟨m, k, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact theoremA (by decide) pellNegOneSolvable_ten pellSixSolvable_ten
      ⟨m, k, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩

/-- Open question: whether infinitely many $D(n)$-quadruples exist in $\mathbb{Z}[\sqrt{10}]$ for
every $n$ in the exceptional set. -/
@[expose] def question5_1 : Prop :=
  ∀ n ∈ exceptionalSetTen, {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite

/-- Definitional equality for `question5_1`. -/
theorem question5_1_def :
    question5_1 =
      (∀ n ∈ exceptionalSetTen, {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite) :=
  rfl

/-- Unfolding characterization of `question5_1`. -/
@[simp]
theorem question5_1_iff :
    question5_1 ↔
      ∀ n ∈ exceptionalSetTen, {S : Finset (ℤ√10) | S.IsRingDiophantineTuple n 4}.Infinite :=
  Iff.rfl

end Papers.arxiv_2302_04145
