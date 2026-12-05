module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Combinatorial
   Approach to Frobenius Numbers of Some Special Sequences (Complete Version)",
   arXiv:2303.07149v1, https://arxiv.org/abs/2303.07149v1, DOI:
   https://doi.org/10.1016/j.aam.2024.102719. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07149.ShortThreeVar
public import Papers.arxiv_2303_07149.ArithmeticProgression

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2303.07149v1`

This module formalizes counterexamples on genuine numerical semigroups (`AddSubmonoid.closure ...`)
satisfying all standing (`gcd = 1`, `a_i ≥ 2`) and explicit local hypotheses of the source
statements in Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius Numbers of Some
Special Sequences* (`arXiv:2303.07149v1`), contrasting un-repaired source claims with exact
semigroup invariants.

## Main declarations

- `Papers.arxiv_2303_07149.erratum_one_two_j_counterexample`: `closure {7, 15, 16, 20}`
  (`a = 7, j = 6, k = 2, t = 5, h = 2, d = 1`) for the `k + 1 - ⌈t / 2⌉ ≥ 0` bound.
- `Papers.arxiv_2303_07149.erratum_initialGaps_counterexample`: `closure {2, 5, 6, 7}`
  (`a = 2, h = 1, d = 1, K = 2, k = 5`) for the omitted `K < a` hypothesis in Section 4.
- `Papers.arxiv_2303_07149.erratum_initialGaps_aperyPoly_missing_one`: `closure {5, 16, 19, 22}`
  (`a = 5, h = 2, d = 3, K = 1, k = 4, q = 1, r₁ = 2`) for the missing `1 +` in the Appendix
  initial-gaps Apéry polynomial formula.
- `Papers.arxiv_2303_07149.erratum_aperyPoly_sylvesterSum_denom`: `closure {3, 5}` (`a = 3`)
  for the `(a^2 - 1) / 2` versus `(a^2 - 1) / 12` denominator in Section 5.2.
- `Papers.arxiv_2303_07149.erratum_weightedPowerSum_missing_lambda_pow`: `closure {3, 5}`
  (`μ = 1, λ = -1`) for the missing `λ^k` factor in Section 5.2.

## Source correspondence

Source file: `main.tex` (`arXiv:2303.07149v1`).
- Section 3.2 (`\label{012j}`, lines 447–476), Section 5.2 (lines 1331–1371), and Appendix
  (`\label{aha12jdd}`, lines 1482–1516):
  `Papers.arxiv_2303_07149.erratum_one_two_j_counterexample`.
- Section 4 initial-gaps theorem (lines 875–919):
  `Papers.arxiv_2303_07149.erratum_initialGaps_counterexample`.
- Appendix initial-gaps prop. (lines 1539–1551):
  `Papers.arxiv_2303_07149.erratum_initialGaps_aperyPoly_missing_one`.
- Section 5.2 `f''(1)` formula (lines 1199–1206):
  `Papers.arxiv_2303_07149.erratum_aperyPoly_sylvesterSum_denom`.
- Section 5.2 (`\label{gnsssmula}`, lines 1220–1245):
  `Papers.arxiv_2303_07149.erratum_weightedPowerSum_missing_lambda_pow`.

## Formalization notes

1. For `(a, ha + d, ha + 2d, ha + jd)`, `k + 1 - ⌈t / 2⌉ ≥ 0` does not ensure monotonicity of
   `N_{dr}(m)` in `m`; the sharp condition is `h * k + d - h * ⌈t / 2⌉ ≥ 0` with `a.Coprime d`. At
   `(7, 6, 2, 5, 2, 1)`, `a > j` and `k + 1 - ⌈t / 2⌉ = 0 ≥ 0`, yet `N_5 = 40 ≠ 47`,
   `g = 33 ≠ 40`, `n = 19 ≠ 20`, `s = 246 ≠ 286`, and the Appendix rational formula disagrees.
2. Section 4 omits `K < a` (`{2, 5, 6, 7}` has `g = 3, n = 2` vs. `4, 3`), and the Appendix
   initial-gaps proposition omits `1 +` (off by `1` on `{5, 16, 19, 22}`).
3. Section 5.2's `f''(1)` formula writes `(a^2 - 1) / 2` instead of `(a^2 - 1) / 12` (`52 / 3 ≠ 14`
   on `{3, 5}`).
4. Section 5.2 omits `λ^k` in `∑ k, S(μ, k) * λ^k * g^{(k)}(λ)` (`2 ≠ -2` on
   `{3, 5}` at `μ = 1, λ = -1`).
-/

public section

namespace Papers.arxiv_2303_07149

open AddSubmonoid
open scoped Polynomial

section ErratumOneTwoJ

private lemma set_seven_fifteen_sixteen_twenty_eq :
    ({7, 15, 16, 20} : Set ℕ) =
      insert 7 (Set.range (fun i : Fin 3 ↦ 2 * 7 + 1 * ![1, 2, 6] i)) := by
  ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩, Or.inr ⟨2, by decide⟩]
  · rintro (rfl | ⟨i, rfl⟩)
    · exact Or.inl rfl
    · fin_cases i <;> decide

private lemma setGcd_seven_fifteen_sixteen_twenty :
    Nat.setGcd (insert 7 (Set.range (fun i : Fin 3 ↦ 2 * 7 + 1 * ![1, 2, 6] i))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set g := Nat.setGcd (insert 7 (Set.range (fun i : Fin 3 ↦ 2 * 7 + 1 * ![1, 2, 6] i)))
  have h7 : g ∣ 7 := Nat.setGcd_dvd_of_mem (Set.mem_insert 7 _)
  have h15 : g ∣ 2 * 7 + 1 * ![1, 2, 6] 0 :=
    Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 7 ⟨0, rfl⟩)
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h7 2)).mpr (by simpa using h15)

private lemma isNumericalSemigroup_seven_fifteen_sixteen_twenty :
    (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).IsNumericalSemigroup := by
  rw [set_seven_fifteen_sixteen_twenty_eq, isNumericalSemigroup_closure_iff]
  exact setGcd_seven_fifteen_sixteen_twenty

private lemma aperyMin_S₁_aux {r w m₀ : ℕ} (hr : r < 7)
    (hm₀ : ((m₀ * 7 + r) / 6 + ((m₀ * 7 + r) % 6 + 1) / 2) * 14 + (m₀ * 7 + r) = w)
    (hmin : ∀ m : Fin 4,
      w ≤ ((m.1 * 7 + r) / 6 + ((m.1 * 7 + r) % 6 + 1) / 2) * 14 + (m.1 * 7 + r))
    (hw : w ≤ 84) :
    (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 r = w := by
  have hb_mem : ∀ M : ℕ, M ∈ AddSubmonoid.closure (Set.range (![1, 2, 6] : Fin 3 → ℕ)) :=
    fun M ↦ mem_closure_range_iff.mpr ⟨![M, 0, 0], by simp [Fin.sum_univ_three]⟩
  have hleast := isLeast_aperyMin_closure_insert_shift (a := 7) (d := 1) (h := 2) (r := r)
    (b := ![1, 2, 6]) (by decide) (by decide) hr setGcd_seven_fifteen_sixteen_twenty
  rw [one_mul, ← set_seven_fifteen_sixteen_twenty_eq] at hleast
  refine hleast.unique ⟨⟨m₀, hb_mem _, ?_⟩, ?_⟩
  · rw [optRepCount_one_two_j (by decide : 2 ≤ 6), mul_one, show 2 * 7 = 14 by decide, hm₀]
  · rintro v ⟨m, _, rfl⟩
    rw [optRepCount_one_two_j (by decide : 2 ≤ 6), mul_one, show 2 * 7 = 14 by decide]
    rcases lt_or_ge m 4 with hm4 | hm4
    · exact hmin ⟨m, hm4⟩
    · have hdiv : 4 ≤ (m * 7 + r) / 6 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      have hmul : 56 ≤ ((m * 7 + r) / 6 + ((m * 7 + r) % 6 + 1) / 2) * 14 :=
        Nat.mul_le_mul_right 14 (by omega : 4 ≤ (m * 7 + r) / 6 + ((m * 7 + r) % 6 + 1) / 2)
      omega

private lemma aperyMin_seven_fifteen_sixteen_twenty_vals :
    (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 0 = 0 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 1 = 15 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 2 = 16 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 3 = 31 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 4 = 32 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 5 = 40 ∧
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 6 = 20 := by
  refine ⟨aperyMin_zero_right _ 7, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact aperyMin_S₁_aux (m₀ := 0) (by decide) (by decide) (by decide) (by decide)
  · exact aperyMin_S₁_aux (m₀ := 0) (by decide) (by decide) (by decide) (by decide)
  · exact aperyMin_S₁_aux (m₀ := 0) (by decide) (by decide) (by decide) (by decide)
  · exact aperyMin_S₁_aux (m₀ := 0) (by decide) (by decide) (by decide) (by decide)
  · exact aperyMin_S₁_aux (m₀ := 1) (by decide) (by decide) (by decide) (by decide)
  · exact aperyMin_S₁_aux (m₀ := 0) (by decide) (by decide) (by decide) (by decide)

private lemma ratFunc_one_sub_X_pow_ne_zero (n : ℕ) (hn : 0 < n) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ n) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ n : ℚ[X]) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun P : ℚ[X] ↦ P.coeff 0) h0
    simp [hn.ne] at hev
  rw [← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

/-- Counterexample on `closure {7, 15, 16, 20}` (`a = 7, j = 6, k = 2, t = 5, h = 2, d = 1`)
showing that `k + 1 - ⌈t / 2⌉ ≥ 0` (even with `a > j`, `a.Coprime d`, and `d ≤ h`) is
insufficient for the un-repaired `(a, ha + d, ha + 2d, ha + jd)` formulas: all stated source
hypotheses hold, `closure {7, 15, 16, 20}` is a numerical semigroup, and yet `aperyMin 7 5 = 40`
(vs. `47`), `numericalFrobenius = 33` (vs. `40`), `numericalGenus = 19` (vs. `20`),
`gapPowerSum 1 = 246` (vs. `286`), and `aperyPolynomial ℚ 7` does not equal the un-repaired
rational function. -/
theorem erratum_one_two_j_counterexample :
    (2 * 7 + 1 = 15 ∧ 2 * 7 + 2 * 1 = 16 ∧ 2 * 7 + 6 * 1 = 20 ∧
      (7 : ℕ).Coprime 1 ∧ 6 < 7 ∧
      (0 : ℤ) ≤ (2 : ℤ) + 1 - (((5 + 1) / 2 : ℕ) : ℤ) ∧
      (0 : ℤ) ≤ (2 : ℤ) + 1 - ⌈(5 : ℚ) / 2⌉ ∧
      (2 : ℤ) * 2 + 1 - 2 * (((5 + 1) / 2 : ℕ) : ℤ) < 0) ∧
    (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).IsNumericalSemigroup ∧
    ((AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyMin 7 5 = 40 ∧
      (5 / 6 + (5 % 6 + 1) / 2) * (2 * 7) + 5 * 1 = 47) ∧
    ((AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).numericalFrobenius = 33 ∧
      max
        ((2 : ℤ) * 7 * (⌊((7 - 1 : ℚ) / 6)⌋ +
            ⌈((7 - 1 : ℚ) / 2 - (6 : ℚ) / 2 * (⌊((7 - 1 : ℚ) / 6)⌋ : ℚ))⌉) +
          ((7 : ℤ) - 1) * 1 - 7)
        ((2 : ℤ) * 7 * (⌊((7 - 1 : ℚ) / 6)⌋ + ⌈((6 - 1 : ℚ) / 2)⌉ - 1) +
          ((6 : ℤ) * ⌊((7 - 1 : ℚ) / 6)⌋ - 1) * 1 - 7) = 40) ∧
    ((AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).numericalGenus = 19 ∧
      ((7 : ℚ) - 1) * ((1 : ℚ) - 1) / 2 +
        (2 : ℚ) * ((2 : ℚ) - 1) / 2 * (6 * 2 - 2 * 5) +
        (2 : ℚ) * 6 ^ 2 * (2 - 1) / 4 +
        (2 : ℚ) * (6 - 5 - 1) * (6 - 5 + 1) / 4 = 20) ∧
    ((AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).gapPowerSum 1 = 246 ∧
      (fun a j k t h d : ℚ ↦ (1 / (24 * a)) *
        (a^2*h^2*j^3*k + 3*a^2*h^2*j^2*k^2 + 4*a^2*h^2*j*k^3 + 3*a*d*h*j^3*k^2 +
         8*a*d*h*j^2*k^3 + 4*d^2*j^3*k^3 - 3*j^2*a^2*h^2*k - 3*a^2*h^2*j^2*t -
         6*a^2*h^2*j*k^2 - 12*a^2*h^2*j*k*t + 3*a^2*h^2*j*t^2 - 12*a^2*h^2*k^2*t +
         6*a^2*h^2*k*t^2 - a^2*h^2*t^3 + a*d*h*j^3*k - 6*a*d*h*j^2*k^2 -
         12*a*d*h*j^2*k*t - 24*a*d*h*j*k^2*t + 6*a*d*h*j*k*t^2 - 12*d^2*j^2*k^2*t +
         12*a^2*h^2*j*t + 24*a^2*h^2*k*t - 6*a^2*h^2*t^2 - 3*a^2*h*j^2*k -
         6*a^2*h*j*k^2 - 5*a*d*h*j^2*k + 24*a*d*h*j*k*t + 6*a*d*h*j*t^2 +
         12*a*d*h*k*t^2 - 4*a*d*h*t^3 - 6*a*d*j^2*k^2 - 6*d^2*j^2*k^2 +
         12*d^2*j*k*t^2 + 6*a^2*h*j*k + 6*a^2*h*j*t + 12*a^2*h*k*t - 3*a^2*h*t^2 +
         6*a*d*h*j*t + 12*a*d*h*k*t - 15*a*d*h*t^2 + 12*a*d*j*k*t + 12*d^2*j*k*t -
         4*d^2*t^3 - 12*a^2*h*t + 6*a*d*j*k - 6*a*d*t^2 + 2*d^2*j*k - 6*d^2*t^2 +
         2*a^3 - 6*a*d*t - 2*d^2*t - 2*a +
         (4*j*a^2*h^2*k - 6*a*d*h*j*k^2 - 3*a^2*h^2*j - 6*a^2*h^2*k -
          11*a^2*h^2*t + 2*a*d*h*j*k + 6*a^2*h^2 - 8*a*d*h*t + 3*a^2*h +
          3*a*d*h))) 7 6 2 5 2 1 = 286) ∧
    algebraMap ℚ[X] (RatFunc ℚ)
        ((AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyPolynomial ℚ 7) ≠
      (fun a j k t h d : ℕ ↦
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((h * a + j * d) * k)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (h * a + j * d)) +
          (1 - (RatFunc.X : RatFunc ℚ) ^ ((h * a + j * d) * (k - 1))) *
              ((RatFunc.X : RatFunc ℚ) ^ (h * a + d) *
                  (1 - (RatFunc.X : RatFunc ℚ) ^ ((h * a + 2 * d) * j / 2)) +
                (RatFunc.X : RatFunc ℚ) ^ (h * a + 2 * d) *
                  (1 - (RatFunc.X : RatFunc ℚ) ^ ((h * a + 2 * d) * (j - 2) / 2))) /
            ((1 - (RatFunc.X : RatFunc ℚ) ^ (h * a + 2 * d)) *
              (1 - (RatFunc.X : RatFunc ℚ) ^ (h * a + j * d))) +
          (1 - (RatFunc.X : RatFunc ℚ) ^ ((h * a + 2 * d) * (j - t - 1) / 2)) *
              ((RatFunc.X : RatFunc ℚ) ^ (k * h * a + ((k - 1) * j + 1) * d) +
                (RatFunc.X : RatFunc ℚ) ^ (k * h * a + ((k - 1) * j + 2) * d)) /
            (1 - (RatFunc.X : RatFunc ℚ) ^ (h * a + 2 * d))) 7 6 2 5 2 1 := by
  have hS := isNumericalSemigroup_seven_fifteen_sixteen_twenty
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ) := subset_closure (by simp)
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6⟩ := aperyMin_seven_fifteen_sixteen_twenty_vals
  have hceil5 : ⌈(5 : ℚ) / 2⌉ = 3 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfloor6 : ⌊((7 - 1 : ℚ) / 6)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hceil0 : ⌈((7 - 1 : ℚ) / 2 - (6 : ℚ) / 2 * (1 : ℚ))⌉ = 0 :=
    Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hceil6 : ⌈((6 - 1 : ℚ) / 2)⌉ = 3 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfrob : (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).numericalFrobenius = 33 := by
    rw [numericalFrobenius_eq_sup_aperyMin hS h7 (by decide),
      show Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} by decide]
    simp only [Finset.sup_insert, Finset.sup_singleton, hw0, hw1, hw2, hw3, hw4, hw5, hw6]
    norm_num
  have hfrob_bad :
      max
        ((2 : ℤ) * 7 * (⌊((7 - 1 : ℚ) / 6)⌋ +
            ⌈((7 - 1 : ℚ) / 2 - (6 : ℚ) / 2 * (⌊((7 - 1 : ℚ) / 6)⌋ : ℚ))⌉) +
          ((7 : ℤ) - 1) * 1 - 7)
        ((2 : ℤ) * 7 * (⌊((7 - 1 : ℚ) / 6)⌋ + ⌈((6 - 1 : ℚ) / 2)⌉ - 1) +
          ((6 : ℤ) * ⌊((7 - 1 : ℚ) / 6)⌋ - 1) * 1 - 7) = 40 := by
    rw [hfloor6, Int.cast_one, hceil0, hceil6]; norm_num
  have hgen : (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).numericalGenus = 19 := by
    have hq := numericalGenus_eq_sum_aperyMin hS h7 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hq
    norm_num at hq; exact Nat.cast_injective hq
  have hgp1 : (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).gapPowerSum 1 = 246 := by
    have hq := gapPowerSum_one_eq_sum_aperyMin hS h7 (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6] at hq
    norm_num at hq; exact Nat.cast_injective hq
  have hap :
      (AddSubmonoid.closure ({7, 15, 16, 20} : Set ℕ)).aperyPolynomial ℚ 7 =
        1 + Polynomial.X ^ 15 + Polynomial.X ^ 16 + Polynomial.X ^ 20 +
          Polynomial.X ^ 31 + Polynomial.X ^ 32 + Polynomial.X ^ 40 := by
    rw [aperyPolynomial_eq_sum_range ℚ hS h7 (by decide)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hw0, hw1, hw2, hw3, hw4, hw5, hw6, pow_zero]; ring
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by rw [hceil5]; norm_num, by decide⟩,
    hS, ⟨hw5, by decide⟩, ⟨hfrob, hfrob_bad⟩, ⟨hgen, by norm_num⟩, ⟨hgp1, by norm_num⟩, ?_⟩
  intro heq; rw [hap] at heq; dsimp only at heq; norm_num at heq
  have h16 := ratFunc_one_sub_X_pow_ne_zero 16 (by decide)
  have h20 := ratFunc_one_sub_X_pow_ne_zero 20 (by decide)
  have hdiv1 : (1 - (RatFunc.X : RatFunc ℚ) ^ 40) / (1 - RatFunc.X ^ 20) *
      ((1 - RatFunc.X ^ 16) * (1 - RatFunc.X ^ 20)) =
      (1 - RatFunc.X ^ 40) * (1 - RatFunc.X ^ 16) := by field_simp [h20]
  have hdiv2 : (1 - (RatFunc.X : RatFunc ℚ) ^ 20) *
        (RatFunc.X ^ 15 * (1 - RatFunc.X ^ 48) + RatFunc.X ^ 16 * (1 - RatFunc.X ^ 32)) /
      ((1 - RatFunc.X ^ 16) * (1 - RatFunc.X ^ 20)) *
      ((1 - RatFunc.X ^ 16) * (1 - RatFunc.X ^ 20)) =
      (1 - RatFunc.X ^ 20) *
        (RatFunc.X ^ 15 * (1 - RatFunc.X ^ 48) + RatFunc.X ^ 16 * (1 - RatFunc.X ^ 32)) := by
    field_simp [h16, h20]
  have hpoly :
      algebraMap ℚ[X] (RatFunc ℚ)
          ((1 + Polynomial.X ^ 15 + Polynomial.X ^ 16 + Polynomial.X ^ 20 +
              Polynomial.X ^ 31 + Polynomial.X ^ 32 + Polynomial.X ^ 40) *
            ((1 - Polynomial.X ^ 16) * (1 - Polynomial.X ^ 20))) =
        algebraMap ℚ[X] (RatFunc ℚ)
          ((1 - Polynomial.X ^ 40) * (1 - Polynomial.X ^ 16) +
            (1 - Polynomial.X ^ 20) *
              (Polynomial.X ^ 15 * (1 - Polynomial.X ^ 48) +
                Polynomial.X ^ 16 * (1 - Polynomial.X ^ 32))) := by
    simp only [map_add, map_sub, map_mul, map_one, map_pow, RatFunc.algebraMap_X]
    rw [heq, add_mul, hdiv1, hdiv2]
  have hev := congrArg (Polynomial.eval (2 : ℚ))
    (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hpoly)
  norm_num at hev

end ErratumOneTwoJ

section ErratumInitialGaps

private lemma mem_closure_two_five_six_seven_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ _ _ => omega
  · rintro (rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · induction n using Nat.strong_induction_on with
      | ind m ih =>
        rcases le_or_gt m 7 with hm7 | hm7
        · interval_cases m
          · exact show 2 + 2 ∈ AddSubmonoid.closure _ from
              add_mem (subset_closure (by simp)) (subset_closure (by simp))
          · exact subset_closure (by simp)
          · exact subset_closure (by simp)
          · exact subset_closure (by simp)
        · exact Nat.sub_add_cancel (by omega : 2 ≤ m) ▸
            add_mem (ih (m - 2) (by omega) (by omega)) (subset_closure (by simp))

/-- Counterexample on `closure {2, 5, 6, 7}` (`a = 2, h = 1, d = 1, K = 2, k = 5`) showing that
the initial-gaps condition `K ≤ (k - 1) / 2` without `K < a` is insufficient: all stated local
hypotheses hold (`a.Coprime d`, `2 ≤ a`, `2 * K ≤ k - 1`, `a + K = 0 * k + 4`, `K + 1 ≤ r₁`),
yet `numericalFrobenius = 3` (vs. `4`) and `numericalGenus = 2` (vs. `3`). -/
theorem erratum_initialGaps_counterexample :
    (1 * 2 + (2 + 1) * 1 = 5 ∧ 1 * 2 + (2 + 2) * 1 = 6 ∧ 1 * 2 + 5 * 1 = 7 ∧
      (2 : ℕ).Coprime 1 ∧ 2 * 2 ≤ 5 - 1 ∧ 2 + 2 = 0 * 5 + 4 ∧ 2 + 1 ≤ 4 ∧ ¬ 2 < 2) ∧
    (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).IsNumericalSemigroup ∧
    ((AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 ∧
      (1 : ℤ) * 2 * ⌈((2 : ℚ) + 2) / 5⌉ + 1 * ((2 : ℤ) + 2) - 2 = 4) ∧
    ((AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGenus = 2 ∧
      (1 : ℚ) * (((0 : ℚ) + 1) * ((0 : ℚ) * 5 / 2 + 4 - 1) - 2) +
        ((2 : ℚ) - 1) * (1 - 1) / 2 + 2 * 1 = 3) := by
  have hS : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨4, fun n hn ↦ (mem_closure_two_five_six_seven_iff n).mpr (Or.inr (Or.inr hn))⟩
  have hfrob : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalFrobenius = 3 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, numericalFrobenius_eq_natCast_iff]
    exact ⟨by rw [mem_closure_two_five_six_seven_iff]; omega,
      fun k hk ↦ by rw [mem_closure_two_five_six_seven_iff]; omega⟩
  have hceil : ⌈((2 : ℚ) + 2) / 5⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hgen : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGenus = 2 := by
    have hg : (AddSubmonoid.closure ({2, 5, 6, 7} : Set ℕ)).numericalGaps = {1, 3} := by
      ext n; rw [mem_numericalGaps, mem_closure_two_five_six_seven_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [numericalGenus_def, hg, Set.ncard_pair (by decide)]
  exact ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    hS, ⟨hfrob, by rw [hceil]; norm_num⟩, ⟨hgen, by norm_num⟩⟩

/-- Counterexample on `closure {5, 16, 19, 22}` (`a = 5, h = 2, d = 3, K = 1, k = 4, q = 1, r₁ = 2`)
showing the missing `1 +` in the initial-gaps rational-function formula for `f(x)`: the difference
between `aperyPolynomial ℚ 5` (in `RatFunc ℚ`) and the un-repaired expression without `1 +`
equals `1 ≠ 0`. -/
theorem erratum_initialGaps_aperyPoly_missing_one :
    (2 * 5 + 3 * (1 + 1) = 16 ∧ 2 * 5 + 3 * (1 + 2) = 19 ∧ 2 * 5 + 3 * 4 = 22 ∧
      (5 : ℕ).Coprime 3 ∧ 2 * 1 ≤ 4 - 1 ∧ 1 < 5 ∧ 5 + 1 = 1 * 4 + 2 ∧ 2 < 4) ∧
    (AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).IsNumericalSemigroup ∧
    (fun rhs : RatFunc ℚ ↦
      algebraMap ℚ[X] (RatFunc ℚ)
          ((AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).aperyPolynomial ℚ 5) -
          rhs = 1 ∧
        algebraMap ℚ[X] (RatFunc ℚ)
          ((AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).aperyPolynomial ℚ 5) ≠
          rhs)
      ((RatFunc.X : RatFunc ℚ) ^ (2 * 5 + 3 * (1 + 1)) *
          (1 - RatFunc.X ^ (3 * (4 - 1))) / (1 - RatFunc.X ^ 3) +
        RatFunc.X ^ (2 * 2 * 5 + 3 * (4 + 1)) *
            (1 - RatFunc.X ^ ((2 * 5 + 3 * 4) * (1 - 1))) *
            (1 - RatFunc.X ^ (3 * 4)) /
          ((1 - RatFunc.X ^ (2 * 5 + 3 * 4)) * (1 - RatFunc.X ^ 3)) +
        RatFunc.X ^ ((1 + 1) * 2 * 5 + 3 * (1 * 4 + 1)) *
            (1 - RatFunc.X ^ (3 * 2)) / (1 - RatFunc.X ^ 3) -
        if (2 : ℕ) ≤ 1 then RatFunc.X ^ (1 * 2 * 5 + 3 * 5)
        else RatFunc.X ^ ((1 + 1) * 2 * 5 + 3 * 5)) := by
  have hset : ({5, 16, 19, 22} : Set ℕ) =
      insert 5 (Set.range (fun i : Fin (4 - 1) ↦ 2 * 5 + 3 * (1 + 1 + i.1))) := by
    ext n; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]; constructor
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inl rfl, Or.inr ⟨0, by decide⟩, Or.inr ⟨1, by decide⟩, Or.inr ⟨2, by decide⟩]
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i <;> decide
  have hS : (AddSubmonoid.closure ({5, 16, 19, 22} : Set ℕ)).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_closure_iff]
    exact Nat.dvd_one.mp ((by decide : (5 : ℕ).Coprime 16).gcd_eq_one ▸ Nat.dvd_gcd
      (Nat.setGcd_dvd_of_mem (Set.mem_insert (5 : ℕ) ({16, 19, 22} : Set ℕ)))
      (Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem 5 (Set.mem_insert (16 : ℕ) _))))
  have hap := aperyPolynomial_initialGaps_of_one_le ℚ (a := 5) (h := 2) (d := 3) (K := 1) (k := 4)
    (q := 1) (r₁ := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  rw [← hset] at hap
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    hS, ?_⟩
  dsimp only; refine ⟨by rw [hap]; ring, fun heq ↦ zero_ne_one (α := RatFunc ℚ) ?_⟩
  rw [heq] at hap; linear_combination hap

end ErratumInitialGaps

section ErratumThreeFive

private lemma isNumericalSemigroup_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)

private lemma numericalGaps_three_five :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps = {1, 2, 4, 7} := by
  ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 7
  · simp only [mem_numericalGaps, mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨2, 0, rfl⟩
  · have hmem := hf.2 n (by omega)
    simp only [mem_numericalGaps, hmem, not_true, Set.mem_insert_iff, Set.mem_singleton_iff,
      false_iff]
    omega

private lemma toFinset_numericalGaps_three_five :
    isNumericalSemigroup_three_five.finite_numericalGaps.toFinset = {1, 2, 4, 7} := by
  ext n; simp [numericalGaps_three_five]

private lemma aperyPolynomial_three_five_eq :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3 =
      1 + Polynomial.X ^ 5 + Polynomial.X ^ 10 := by
  have hS := isNumericalSemigroup_three_five
  have h3 : 3 ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  have hap1 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyMin 3 1 = 10 := by
    refine (aperyMin_eq_iff hS (by decide) 1 10).mpr ⟨⟨?_, by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
    · simpa [smul_eq_mul] using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2
    · by_contra! hlt
      have hmem : s ∈ (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps := by
        rw [numericalGaps_three_five]
        have hs0 : s ≠ 0 := fun h0 ↦ by subst h0; simp [Nat.ModEq] at hmod
        have hs3 : s % 3 = 1 := hmod
        rcases show s = 1 ∨ s = 4 ∨ s = 7 by omega with rfl | rfl | rfl <;> simp
      rw [mem_numericalGaps] at hmem; exact hmem hs
  have hap2 : (AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyMin 3 2 = 5 := by
    refine (aperyMin_eq_iff hS (by decide) 2 5).mpr
      ⟨⟨subset_closure (by simp), by decide⟩, fun s ⟨hs, hmod⟩ ↦ ?_⟩
    by_contra! hlt
    have hmem : s ∈ (AddSubmonoid.closure ({3, 5} : Set ℕ)).numericalGaps := by
      rw [numericalGaps_three_five]
      have hs3 : s % 3 = 2 := hmod
      have h2 : s = 2 := by omega
      subst h2; simp
    rw [mem_numericalGaps] at hmem; exact hmem hs
  rw [aperyPolynomial_eq_sum_range ℚ hS h3 (by decide)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    aperyMin_zero_right, hap1, hap2, pow_zero]; ring

/-- Counterexample on `closure {3, 5}` (`a = 3`) showing the denominator discrepancy in the
`f''(1)` Apéry-polynomial Sylvester-sum formula: `gapPowerSum 1 = 14`, whereas using `(a^2 - 1) / 2`
yields `52 / 3 ≠ 14` and using `(a^2 - 1) / 12` yields `14`. -/
theorem erratum_aperyPoly_sylvesterSum_denom :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup ∧
    3 ∈ AddSubmonoid.closure ({3, 5} : Set ℕ) ∧
    ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 : ℚ) = 14 ∧
    ((Polynomial.derivative^[2]
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) /
        (2 * 3) -
      (3 - 1 : ℚ) / (2 * 3) *
        ((Polynomial.derivative
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) +
      ((3 : ℚ) ^ 2 - 1) / 2 = 52 / 3 ∧
    ((Polynomial.derivative^[2]
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) /
        (2 * 3) -
      (3 - 1 : ℚ) / (2 * 3) *
        ((Polynomial.derivative
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) +
      ((3 : ℚ) ^ 2 - 1) / 2 ≠
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 : ℚ) ∧
    ((Polynomial.derivative^[2]
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) /
        (2 * 3) -
      (3 - 1 : ℚ) / (2 * 3) *
        ((Polynomial.derivative
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1) +
      ((3 : ℚ) ^ 2 - 1) / 12 = 14 := by
  have hS := isNumericalSemigroup_three_five
  have hgp1 : ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPowerSum 1 : ℚ) = 14 := by
    rw [gapPowerSum_eq_sum hS, toFinset_numericalGaps_three_five]; norm_num [Finset.sum_insert]
  have hd1 :
      (Polynomial.derivative
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1 = 15 := by
    rw [aperyPolynomial_three_five_eq]
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_X_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]; norm_num
  have hd2 :
      (Polynomial.derivative^[2]
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).aperyPolynomial ℚ 3)).eval 1 = 110 := by
    rw [aperyPolynomial_three_five_eq, Function.iterate_succ_apply', Function.iterate_one]
    simp only [Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]; norm_num
  refine ⟨hS, subset_closure (by simp), hgp1, ?_, ?_, ?_⟩ <;> rw [hd1, hd2] <;> norm_num [hgp1]

/-- Counterexample on `closure {3, 5}` with `μ = 1` and `λ = -1` showing the missing `λ^k` factor
in the weighted Sylvester power-sum formula in terms of `g^{(k)}(λ)`:
`gapWeightedPowerSum 1 (-1) = -2`, whereas omitting `(-1)^k` yields `2 ≠ -2` and inserting `(-1)^k`
yields `-2`. -/
theorem erratum_weightedPowerSum_missing_lambda_pow :
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).IsNumericalSemigroup ∧ (-1 : ℚ) ≠ 0 ∧ (-1 : ℚ) ≠ 1 ∧
    (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -2 ∧
    ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) *
      ((Polynomial.derivative^[k])
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ)).eval (-1) = 2 ∧
    ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) *
        ((Polynomial.derivative^[k])
          ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ)).eval (-1) ≠
      (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) ∧
    ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) * (-1 : ℚ) ^ k *
      ((Polynomial.derivative^[k])
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ)).eval (-1) = -2 := by
  have hS := isNumericalSemigroup_three_five
  have hwg : (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -2 := by
    rw [gapWeightedPowerSum_eq_sum hS, toFinset_numericalGaps_three_five]
    norm_num [Finset.sum_insert]
  have hgp : (AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ =
      Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 4 + Polynomial.X ^ 7 := by
    rw [gapPolynomial_of_isNumericalSemigroup ℚ hS, toFinset_numericalGaps_three_five,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, pow_one]; ring
  have hderiv :
      (Polynomial.derivative
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ)).eval (-1) = 2 := by
    rw [hgp]
    simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_X_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]; norm_num
  have hbad : ∑ k ∈ Finset.range 2, (Nat.stirlingSecond 1 k : ℚ) *
      ((Polynomial.derivative^[k])
        ((AddSubmonoid.closure ({3, 5} : Set ℕ)).gapPolynomial ℚ)).eval (-1) = 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, show Nat.stirlingSecond 1 0 = 0 by decide,
      show Nat.stirlingSecond 1 1 = 1 by decide, Function.iterate_one, hderiv]; norm_num
  refine ⟨hS, by norm_num, by norm_num, hwg, hbad, by rw [hbad, hwg]; norm_num,
    by rw [← gapWeightedPowerSum_eq_sum_stirlingSecond, hwg]⟩

end ErratumThreeFive

end Papers.arxiv_2303_07149
