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

public import Papers.arxiv_2303_07149.Reduction

/-!
# Two-Variable Reduction Formulas for Three-Generator Numerical Semigroups

This module formalizes Sections 3.1 and 3.4, Corollary `\label{333}` (with Hujter's special case),
and Appendix Propositions 1 and 3 of Feihu Liu and Guoce Xin, *A Combinatorial Approach to Frobenius
Numbers of Some Special Sequences* (`arXiv:2303.07149v1`), reducing three-generator numerical
semigroups to two-variable nonnegative and signed representation optimization problems.

Specifically, it develops:
- exact evaluation and greedy minimizer for `optRepCount ![1, j] M` (`1 ≤ j`);
- the Apéry minima, three-case Frobenius number, genus, Sylvester sum, and `RatFunc` Apéry
  polynomial identity for `closure ({a, h * a + d, h * a + j * d} : Set ℕ)`;
- Roberts's two-case Frobenius theorem for `closure ({a, a + 1, a + j} : Set ℕ)` and the
  multiplicative corollary `closure ({s * a, s * a + 1, s * a + a} : Set ℕ)` (including Hujter's
  `closure ({a ^ 2, a ^ 2 + 1, a ^ 2 + a} : Set ℕ)` case), deduced from the shifted theorem;
- exact evaluation and minimizers for `optIntRepCount ![-1, 1] M` (`M : ℤ`);
- the piecewise Apéry minimum, `max`-form Frobenius number with `Int.ceil`, genus, Sylvester sum,
  arbitrary-order Bernoulli gap power sum `gapPowerSum μ`, and `RatFunc` Apéry polynomial identity
  for `closure ({a, h * a - d, h * a + d} : Set ℕ)`;
- concrete positive witnesses on `closure {5, 6, 8}`, `closure {7, 8, 10}`, and `closure {4, 3, 5}`.

## Main declarations

- `Papers.arxiv_2303_07149.optRepCount_one_j`,
  `Papers.arxiv_2303_07149.optRepCount_one_j_eq_sub`,
  `Papers.arxiv_2303_07149.optRepCount_one_j_minimizer`: two-variable nonnegative optimization
  `O_{(1, j)}(M)`.
- `Papers.arxiv_2303_07149.aperyMin_closure_shifted_one_j`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_one_j_eq_add`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_zero`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_one`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_two_le`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_shifted_one_j`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_shifted_one_j`,
  `Papers.arxiv_2303_07149.aperyPolynomial_closure_shifted_one_j`: invariants and `RatFunc` Apéry
  polynomial for `closure ({a, h * a + d, h * a + j * d} : Set ℕ)`.
- `Papers.arxiv_2303_07149.numericalFrobenius_closure_add_one_add_of_dvd`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_add_one_add_of_not_dvd`: Roberts's Frobenius
  formulas for `closure ({a, a + 1, a + j} : Set ℕ)`.
- `Papers.arxiv_2303_07149.numericalFrobenius_closure_mul_add_one_add`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_sq_add_one_add`:
  `closure {s * a, s * a + 1, s * a + a}` and Hujter's `closure {a ^ 2, a ^ 2 + 1, a ^ 2 + a}`
  Frobenius formulas.
- `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one`,
  `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one_minimizer_nonneg`,
  `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one_minimizer_nonpos`: signed two-variable
  optimization `O_{(-1, 1)}(M)`.
- `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one_of_le`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one_of_lt`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.gapPowerSum_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.aperyPolynomial_closure_shifted_neg_one_one`: invariants, Bernoulli
  power sums, and `RatFunc` Apéry polynomial for `closure ({a, h * a - d, h * a + d} : Set ℕ)`.
- `Papers.arxiv_2303_07149.shifted_one_j_witness`,
  `Papers.arxiv_2303_07149.roberts_hujter_witness`,
  `Papers.arxiv_2303_07149.aperyPolynomial_shifted_witness`,
  `Papers.arxiv_2303_07149.shifted_neg_one_one_witness`: concrete verification witnesses.

## Source correspondence

Source file: `main.tex` (Section 3.1, lines 283–442; Section 3.4,
lines 702–797; Appendix Propositions 1 and 3, lines 1474–1480 and 1518–1525).

- Section 3.1 greedy lemma (lines 290–294): `Papers.arxiv_2303_07149.optRepCount_one_j`,
  `Papers.arxiv_2303_07149.optRepCount_one_j_eq_sub`,
  `Papers.arxiv_2303_07149.optRepCount_one_j_minimizer`.
- `\label{111}` (Roberts's Theorem, lines 297–308):
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_add_one_add_of_dvd`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_add_one_add_of_not_dvd`.
- `\label{222}` (lines 316–336): `Papers.arxiv_2303_07149.aperyMin_closure_shifted_one_j`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_one_j_eq_add`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_zero`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_one`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_one_j_two_le`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_shifted_one_j`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_shifted_one_j`.
- `\label{333}` and Hujter special case (lines 433–437):
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_mul_add_one_add`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_sq_add_one_add`.
- Section 3.4 optimization and `\label{wehaha}` (lines 704–797):
  `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one`,
  `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one_minimizer_nonneg`,
  `Papers.arxiv_2303_07149.optIntRepCount_neg_one_one_minimizer_nonpos`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one_of_le`,
  `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one_of_lt`,
  `Papers.arxiv_2303_07149.numericalFrobenius_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.numericalGenus_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.gapPowerSum_one_closure_shifted_neg_one_one`,
  `Papers.arxiv_2303_07149.gapPowerSum_closure_shifted_neg_one_one`.
- Appendix Proposition 1 (lines 1474–1480):
  `Papers.arxiv_2303_07149.aperyPolynomial_closure_shifted_one_j`.
- Appendix Proposition 3 (lines 1518–1525):
  `Papers.arxiv_2303_07149.aperyPolynomial_closure_shifted_neg_one_one`.

Note on generality: `optRepCount_one_j` holds for all `1 ≤ j` (generalizing `2 < j`); the
`aperyMin`, `numericalGenus`, `gapPowerSum 1`, `t = 0, 1` Frobenius formulas, and Appendix
Proposition 1 for `(a, h * a + d, h * a + j * d)` drop the unused `d ≤ h` hypothesis and hold
with minimal positivity bounds (`0 < a`, `1 < a`, `1 ≤ j`, or `2 ≤ j`); Roberts's `j ∣ a + 1`
case holds without the redundant lower bound `(a : ℤ) ≥ j ^ 2 - 5 * j + 3`; and the Section 3.4
and Appendix Proposition 3 formulas hold under `a.Coprime d` and `d < h * a` (generalizing `1 ≤ d`,
`1 ≤ h`, and `d + 1 < h * a`) and for all `μ : ℕ` (generalizing `1 ≤ μ`).

## Formalization notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2303_07149

open AddSubmonoid

section OneJOptimization

private lemma mul_sub_one_add {j : ℕ} (hj : 1 ≤ j) (y : ℕ) : j * y = (j - 1) * y + y := by
  nth_rw 1 [← Nat.sub_add_cancel hj]; rw [add_mul, one_mul]

/-- Minimum total coordinate sum `O_{(1, j)}(M) = M % j + M / j` for `1 ≤ j`. -/
theorem optRepCount_one_j {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    optRepCount ![1, j] M = M % j + M / j := by
  let x₀ : Fin 2 → ℕ := ![M % j, M / j]
  have hx₀ : ∑ i, ![1, j] i * x₀ i = M := by
    simp only [x₀, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul]
    exact Nat.mod_add_div M j
  have hM : M ∈ AddSubmonoid.closure (Set.range ![1, j]) := mem_closure_range_iff.mpr ⟨x₀, hx₀⟩
  refine (optRepCount_eq_iff hM _).mpr ⟨⟨x₀, hx₀, by simp [x₀, Fin.sum_univ_two]⟩, ?_⟩
  rintro c ⟨x, hx_sum, rfl⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul] at hx_sum ⊢
  have hx1 : x 1 ≤ M / j := (Nat.le_div_iff_mul_le hj).mpr (by rw [mul_comm]; omega)
  have hmul : (j - 1) * x 1 ≤ (j - 1) * (M / j) := Nat.mul_le_mul_left _ hx1
  have hmod := Nat.div_add_mod M j
  have hjx1 := mul_sub_one_add hj (x 1)
  have hjdiv := mul_sub_one_add hj (M / j)
  omega

/-- Difference form of `Papers.arxiv_2303_07149.optRepCount_one_j`:
`optRepCount ![1, j] M = M - (j - 1) * (M / j)` for `1 ≤ j`. -/
theorem optRepCount_one_j_eq_sub {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    optRepCount ![1, j] M = M - (j - 1) * (M / j) := by
  rw [optRepCount_one_j hj M]
  have hmod := Nat.div_add_mod M j; have hjdiv := mul_sub_one_add hj (M / j)
  exact (Nat.sub_eq_of_eq_add (by linarith)).symm

/-- The greedy tuple `![M % j, M / j]` achieves `optRepCount ![1, j] M` for `1 ≤ j`. -/
theorem optRepCount_one_j_minimizer {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    ∑ i, ![1, j] i * ![M % j, M / j] i = M ∧
      ∑ i, ![M % j, M / j] i = optRepCount ![1, j] M := by
  rw [optRepCount_one_j hj M]
  refine ⟨?_, by simp [Fin.sum_univ_two]⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul]
  exact Nat.mod_add_div M j

end OneJOptimization

section ThreeVarArith

private lemma insert_range_pair {α : Type*} (a b c : α) :
    insert a (Set.range ![b, c]) = ({a, b, c} : Set α) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  tauto

private lemma closure_three_arith_eq_insert_range (a h d j : ℕ) :
    AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) =
      AddSubmonoid.closure (insert a (Set.range (fun i : Fin 2 ↦ h * a + d * ![1, j] i))) := by
  congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
    mul_comm d j]
  tauto

private lemma setGcd_insert_range_shifted_one_j {a h d j : ℕ} (had : a.Coprime d) :
    Nat.setGcd (insert a (Set.range (fun i : Fin 2 ↦ h * a + d * ![1, j] i))) = 1 := by
  refine Nat.dvd_one.mp ?_
  set g := Nat.setGcd (insert a (Set.range (fun i : Fin 2 ↦ h * a + d * ![1, j] i)))
  have ha : g ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have h1 : g ∣ h * a + d * 1 := Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a ⟨0, rfl⟩)
  have hd : g ∣ d := by
    simpa only [mul_one] using (Nat.dvd_add_right (dvd_mul_of_dvd_right ha h)).mp h1
  exact had.gcd_eq_one ▸ Nat.dvd_gcd ha hd

private lemma isNumericalSemigroup_closure_three_arith {a h d j : ℕ} (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).IsNumericalSemigroup := by
  rw [closure_three_arith_eq_insert_range, isNumericalSemigroup_closure_iff]
  exact setGcd_insert_range_shifted_one_j had

private lemma div_mul_add_eq {j : ℕ} (hj : 0 < j) (q r : ℕ) (hr : r < j) :
    (q * j + r) / j = q := by
  rw [mul_comm q j, Nat.mul_add_div hj, Nat.div_eq_of_lt hr, add_zero]

private lemma mod_mul_add_eq {j : ℕ} (q r : ℕ) (hr : r < j) : (q * j + r) % j = r := by
  rw [mul_comm q j, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private lemma div_add_le_div_add_of_le_mul {X a j k : ℕ} (hj : 0 < j) (hak : a ≤ k * j) :
    (X + a) / j ≤ X / j + k := by
  have hX : X < (X / j + 1) * j := by
    have h1 := Nat.div_add_mod X j; have h2 := Nat.mod_lt X hj
    rw [add_mul, one_mul, mul_comm (X / j) j]; omega
  have hlt : X + a < j * (X / j + k + 1) := by
    calc X + a < (X / j + 1) * j + k * j := Nat.add_lt_add_of_lt_of_le hX hak
      _ = j * (X / j + k + 1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- Shifted Apéry minimum formula `(r / j) * (h * a + j * d) + (r % j) * (h * a + d)` for
`closure ({a, h * a + d, h * a + j * d} : Set ℕ)` under `0 < a`, `1 ≤ j`, `a + t = k * j`,
`a.Coprime d`, `0 ≤ (h : ℤ) * k + d - h * t`, and `r < a`. -/
theorem aperyMin_closure_shifted_one_j_eq_add {a h d j k t r : ℕ}
    (ha : 0 < a) (hj : 1 ≤ j) (hat : a + t = k * j) (had : a.Coprime d)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * t) (hr : r < a) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r) =
      (r / j) * (h * a + j * d) + (r % j) * (h * a + d) := by
  rw [closure_three_arith_eq_insert_range]
  have hgcd := setGcd_insert_range_shifted_one_j (h := h) (j := j) had
  have hr_mem : r ∈ AddSubmonoid.closure (Set.range ![1, j]) :=
    mem_closure_range_iff.mpr ⟨![r, 0], by simp [Fin.sum_univ_two]⟩
  have hmono : Monotone
      (fun m : ℕ ↦ optRepCount ![1, j] (m * a + r) * (h * a) + (m * a + r) * d) := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    rw [optRepCount_one_j hj, optRepCount_one_j hj]
    set X := m * a + r
    rw [show (m + 1) * a + r = X + a by ring]
    have hdiv_le : (X + a) / j ≤ X / j + k := div_add_le_div_add_of_le_mul hj (by omega)
    have hmod_X := Nat.div_add_mod X j; have hmod_Xa := Nat.div_add_mod (X + a) j
    zify [hj] at hdiv_le hmod_X hmod_Xa ⊢
    have hm1 : ((X + a) % j : ℤ) = X + a - j * ((X + a) / j) := by linarith
    have hm0 : (X % j : ℤ) = X - j * (X / j) := by linarith
    have hstep_le : (((X + a) / j : ℤ) - (X / j : ℤ)) * (j - 1) * (h * a) ≤
        k * (j - 1) * (h * a) := by
      have hnonneg : (0 : ℤ) ≤ ((j : ℤ) - 1) * (h * a) := by
        have hj1 : (0 : ℤ) ≤ (j : ℤ) - 1 := by omega
        positivity
      nlinarith
    have hat_z : (a : ℤ) = k * j - t := by omega
    have hbound : (0 : ℤ) ≤ (a : ℤ) * (h * a + d) - k * (j - 1) * (h * a) := by
      have hid : (a : ℤ) * (h * a + d) - k * (j - 1) * (h * a) =
          a * ((h : ℤ) * k + d - h * t) := by rw [hat_z]; ring
      rw [hid]
      exact mul_nonneg (Nat.cast_nonneg a) hcond
    linarith [show ((X + a) % j + (X + a) / j : ℤ) * (h * a) + (X + a) * d -
      ((X % j + X / j : ℤ) * (h * a) + X * d) =
      (a : ℤ) * (h * a + d) - (((X + a) / j : ℤ) - (X / j : ℤ)) * (j - 1) * (h * a) by
        rw [hm1, hm0]; ring]
  rw [aperyMin_shift_eq_base_of_monotone ha had hr hgcd hr_mem hmono, optRepCount_one_j hj r]
  have hmod_r := Nat.div_add_mod r j
  calc (r % j + r / j) * (h * a) + r * d
      = (r % j + r / j) * (h * a) + (j * (r / j) + r % j) * d := by rw [hmod_r]
    _ = (r / j) * (h * a + j * d) + (r % j) * (h * a + d) := by ring

/-- Shifted Apéry minimum formula `r * (h * a + d) - (r / j) * (j - 1) * (h * a)` for
`closure ({a, h * a + d, h * a + j * d} : Set ℕ)` under `0 < a`, `1 ≤ j`, `a + t = k * j`,
`a.Coprime d`, `0 ≤ (h : ℤ) * k + d - h * t`, and `r < a`. -/
theorem aperyMin_closure_shifted_one_j {a h d j k t r : ℕ}
    (ha : 0 < a) (hj : 1 ≤ j) (hat : a + t = k * j) (had : a.Coprime d)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * t) (hr : r < a) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r) =
      r * (h * a + d) - (r / j) * (j - 1) * (h * a) := by
  rw [aperyMin_closure_shifted_one_j_eq_add ha hj hat had hcond hr]
  have hmod_r := Nat.div_add_mod r j
  have hj1 := mul_sub_one_add hj (r / j)
  have hmul : (r / j) * (j - 1) * (h * a) +
      ((r / j) * (h * a + j * d) + (r % j) * (h * a + d)) = r * (h * a + d) := by
    calc (r / j) * (j - 1) * (h * a) + ((r / j) * (h * a + j * d) + (r % j) * (h * a + d))
        = ((j - 1) * (r / j) + r / j + r % j) * (h * a) + (j * (r / j) + r % j) * d := by ring
      _ = r * (h * a + d) := by rw [← hj1, hmod_r]; ring
  omega

private lemma sum_range_id_rat (n : ℕ) :
    ∑ x ∈ Finset.range n, (x : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_rat (n : ℕ) :
    ∑ x ∈ Finset.range n, (x : ℚ) ^ 2 = (n : ℚ) * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_Ico_id_rat {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ Finset.Ico 1 n, (x : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  have h0 := sum_range_id_rat n
  rwa [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.cast_zero, zero_add] at h0

private lemma sum_Ico_sq_rat {n : ℕ} (hn : 0 < n) :
    ∑ x ∈ Finset.Ico 1 n, (x : ℚ) ^ 2 = (n : ℚ) * (n - 1) * (2 * n - 1) / 6 := by
  have h0 := sum_range_sq_rat n
  rwa [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.cast_zero,
    zero_pow (by decide), zero_add] at h0

private lemma sum_block_range_mul (j k : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ r ∈ Finset.range (k * j), f (r / j) (r % j) =
      ∑ q ∈ Finset.range k, ∑ x ∈ Finset.range j, f q x := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [div_mul_add_eq hj k x (Finset.mem_range.mp hx),
        mod_mul_add_eq k x (Finset.mem_range.mp hx)]

private lemma sum_div_range_mul (j k : ℕ) :
    ∑ r ∈ Finset.range (k * j), ((r / j : ℕ) : ℚ) = (j : ℚ) * (k * (k - 1) / 2) := by
  rw [sum_block_range_mul j k (fun q _ ↦ (q : ℚ))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_id_rat]

private lemma sum_div_sq_range_mul (j k : ℕ) :
    ∑ r ∈ Finset.range (k * j), ((r / j : ℕ) : ℚ) ^ 2 =
      (j : ℚ) * (k * (k - 1) * (2 * k - 1) / 6) := by
  rw [sum_block_range_mul j k (fun q _ ↦ (q : ℚ) ^ 2)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_sq_rat]

private lemma sum_mul_div_range_mul (j k : ℕ) :
    ∑ r ∈ Finset.range (k * j), (r : ℚ) * ((r / j : ℕ) : ℚ) =
      (j : ℚ) ^ 2 * (k * (k - 1) * (2 * k - 1) / 6) +
        (j : ℚ) * (j - 1) / 2 * (k * (k - 1) / 2) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hcongr : ∑ r ∈ Finset.range (k * j), (r : ℚ) * ((r / j : ℕ) : ℚ) =
        ∑ r ∈ Finset.range (k * j), ((r / j : ℕ) * (j : ℚ) + (r % j : ℕ)) * (r / j : ℕ) :=
      Finset.sum_congr rfl fun r _ ↦ by
        have h := Nat.div_add_mod r j
        have hq : ((r : ℕ) : ℚ) = (r / j : ℕ) * j + (r % j : ℕ) := by
          exact_mod_cast (by linarith : r = (r / j) * j + r % j)
        rw [hq]
    rw [hcongr, sum_block_range_mul j k (fun q x ↦ ((q : ℚ) * j + x) * q)]
    have hinner : ∀ q : ℕ, ∑ x ∈ Finset.range j, ((q : ℚ) * j + (x : ℚ)) * q =
        (j : ℚ) ^ 2 * (q : ℚ) ^ 2 + ((j : ℚ) * (j - 1) / 2) * q := fun q ↦ by
      have hterm : ∑ x ∈ Finset.range j, ((q : ℚ) * j + (x : ℚ)) * q =
          ∑ x ∈ Finset.range j, ((q : ℚ) ^ 2 * j + (x : ℚ) * q) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, sum_range_id_rat]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_sq_rat, sum_range_id_rat]

private lemma sum_Ico_div_const {a j k t : ℕ} (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (g : ℕ → ℚ) :
    ∑ r ∈ Finset.Ico a (k * j), g (r / j) = (t : ℚ) * g (k - 1) := by
  have hj : 0 < j := Nat.zero_lt_of_lt ht
  have hk1 : (k - 1) * j + j = k * j := by
    nth_rw 2 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]
  have hcongr : ∑ r ∈ Finset.Ico a (k * j), g (r / j) =
      ∑ _ ∈ Finset.Ico a (k * j), g (k - 1) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Ico] at hr
    have h1 : k - 1 ≤ r / j := (Nat.le_div_iff_mul_le hj).mpr (by omega)
    have h2 : r / j < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr.2)
    rw [show r / j = k - 1 by omega]
  rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show k * j - a = t by omega]

private lemma sum_range_add_Ico_eq {a n : ℕ} (han : a ≤ n) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.range a, f r + ∑ r ∈ Finset.Ico a n, f r = ∑ r ∈ Finset.range n, f r := by
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  exact Finset.sum_Ico_consecutive f (Nat.zero_le a) han

private lemma sum_div_range_sub {a j k t : ℕ} (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j) :
    ∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ) =
      ((a : ℚ) - t) / 2 * (((a : ℚ) + t) / j - 1) := by
  have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt ht).ne'
  have hsplit := sum_range_add_Ico_eq (by omega : a ≤ k * j) (fun r ↦ ((r / j : ℕ) : ℚ))
  rw [sum_Ico_div_const hk ht hat (fun q ↦ (q : ℚ)), sum_div_range_mul] at hsplit
  have hka : (a : ℚ) + t = k * j := by exact_mod_cast hat
  have hsub : (a : ℚ) = k * j - t := by linarith
  have hk_rat : ((a : ℚ) + t) / j = k := by rw [hka]; field_simp [hj0]
  push_cast [hk] at hsplit; rw [hk_rat, hsub]; linarith

private lemma sum_div_sq_range_sub {a j k t : ℕ} (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j) :
    ∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ) ^ 2 =
      ((k : ℚ) - 1) / 3 * (j * k ^ 2 - j * k / 2 - 3 * t * k + 3 * t) := by
  have hsplit := sum_range_add_Ico_eq (by omega : a ≤ k * j) (fun r ↦ ((r / j : ℕ) : ℚ) ^ 2)
  rw [sum_Ico_div_const hk ht hat (fun q ↦ (q : ℚ) ^ 2), sum_div_sq_range_mul] at hsplit
  push_cast [hk] at hsplit; linarith

private lemma sum_mul_div_range_sub {a j k t : ℕ} (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j) :
    ∑ r ∈ Finset.range a, (r : ℚ) * ((r / j : ℕ) : ℚ) =
      ((k : ℚ) - 1) / 6 * (2 * j ^ 2 * (k ^ 2 + k / 4) - 2 * k * j * (3 * t + 3 / 4) +
        3 * t * (t + 1)) := by
  have hsplit := sum_range_add_Ico_eq (by omega : a ≤ k * j) (fun r ↦ (r : ℚ) * ((r / j : ℕ) : ℚ))
  have hj : 0 < j := Nat.zero_lt_of_lt ht
  have hk1 : (k - 1) * j + j = k * j := by
    nth_rw 2 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]
  have htail : ∑ r ∈ Finset.Ico a (k * j), (r : ℚ) * ((r / j : ℕ) : ℚ) =
      ((k : ℚ) - 1) * (t * (k * j - t) + t * (t - 1) / 2) := by
    have hcongr : ∑ r ∈ Finset.Ico a (k * j), (r : ℚ) * ((r / j : ℕ) : ℚ) =
        ∑ r ∈ Finset.Ico a (k * j), (r : ℚ) * ((k - 1 : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have h1 : k - 1 ≤ r / j := (Nat.le_div_iff_mul_le hj).mpr (by omega)
      have h2 : r / j < k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr.2)
      rw [show r / j = k - 1 by omega]
    rw [hcongr, ← Finset.sum_mul, mul_comm _ ((k - 1 : ℕ) : ℚ)]
    have hsum_ico : ∑ r ∈ Finset.Ico a (k * j), (r : ℚ) =
        ∑ i ∈ Finset.range t, ((a + i : ℕ) : ℚ) := by
      refine Finset.sum_bij (fun r _ ↦ r - a) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
      · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨a + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [Nat.add_sub_cancel' hr.1]
    rw [hsum_ico]
    simp_rw [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sum_range_id_rat]
    have hat_q : (a : ℚ) = k * j - t := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hat; push_cast at h; linarith
    rw [hat_q]; push_cast [hk]; rfl
  rw [htail, sum_mul_div_range_mul] at hsplit; linarith

/-- Frobenius number of `closure ({a, h * a + d, h * a + j * d} : Set ℕ)` when `j ∣ a`
(`a = k * j` with `1 ≤ k`, `1 ≤ j`, and `a.Coprime d`). -/
theorem numericalFrobenius_closure_shifted_one_j_zero {a h d j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (ha : a = k * j) (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).numericalFrobenius =
      ((h : ℤ) * a ^ 2) / j + ((j : ℤ) - 2) * h * a + ((a : ℤ) - 1) * d - a := by
  have ha_pos : 0 < a := by rw [ha]; exact Nat.mul_pos hk hj
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha_mem ha_pos, ← sup_aperyMin_mul _ ha_pos had]
  have hcond : (0 : ℤ) ≤ (h : ℤ) * k + d - h * 0 := by
    simp only [mul_zero, sub_zero]; positivity
  have hat : a + 0 = k * j := by omega
  have hsup : (Finset.range a).sup
      (fun r ↦ (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r)) =
      (k - 1) * (h * a + j * d) + (j - 1) * (h * a + d) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj hat had hcond hr]
      have hdiv : r / j ≤ k - 1 := by
        have hlt : r / j < k := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← ha]; exact hr)
        omega
      have hmod : r % j ≤ j - 1 := by have hlt := Nat.mod_lt r hj; omega
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hdiv) (Nat.mul_le_mul_right _ hmod)
    · have hle := Finset.le_sup (f := fun r ↦
        (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r))
        (Finset.mem_range.mpr (by omega : a - 1 < a))
      rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj hat had hcond (by omega)] at hle
      have ha1 : a - 1 = (k - 1) * j + (j - 1) := by
        rw [ha]; nth_rw 1 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]; omega
      rwa [ha1, div_mul_add_eq hj (k - 1) (j - 1) (by omega),
        mod_mul_add_eq (k - 1) (j - 1) (by omega)] at hle
  rw [hsup]
  have ha_z : (a : ℤ) = k * j := by exact_mod_cast ha
  have hdiv_exact : ((h : ℤ) * a ^ 2) / j = h * k * a := by
    have hj0 : (j : ℤ) ≠ 0 := by omega
    rw [show (h : ℤ) * a ^ 2 = (h * k * a) * j by rw [sq]; nth_rw 1 [ha_z]; ring,
      Int.mul_ediv_cancel _ hj0]
  rw [hdiv_exact]; zify [hk, hj]; rw [ha_z]; ring

/-- Frobenius number of `closure ({a, h * a + d, h * a + j * d} : Set ℕ)` when `j ∣ a + 1`
(`a + 1 = k * j` with `0 < a`, `2 ≤ j`, and `a.Coprime d`). -/
theorem numericalFrobenius_closure_shifted_one_j_one {a h d j k : ℕ}
    (ha : 0 < a) (hj : 2 ≤ j) (hak : a + 1 = k * j) (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).numericalFrobenius =
      ((h : ℤ) * a * (a + 1)) / j + ((j : ℤ) - 3) * h * a + ((a : ℤ) - 1) * d - a := by
  have hj1 : 1 ≤ j := by omega
  have hk : 1 ≤ k := by by_contra! hk0; rw [show k = 0 by omega, zero_mul] at hak; omega
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha_mem ha, ← sup_aperyMin_mul _ ha had]
  have hcond : (0 : ℤ) ≤ (h : ℤ) * k + d - h * 1 := by
    have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hk1 : (k - 1) * j + j = k * j := by
    nth_rw 2 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]
  have hsup : (Finset.range a).sup
      (fun r ↦ (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r)) =
      (k - 1) * (h * a + j * d) + (j - 2) * (h * a + d) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [aperyMin_closure_shifted_one_j_eq_add ha hj1 hak had hcond hr]
      have hdiv_lt : r / j < k := Nat.div_lt_of_lt_mul (by rw [← mul_comm k j]; omega)
      have hdiv_le1 : r / j ≤ k - 1 := Nat.le_of_lt_succ (by omega : r / j < (k - 1) + 1)
      rcases Nat.lt_or_eq_of_le hdiv_le1 with hlt | heq
      · have h0_lt : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        have hk2 : 2 ≤ k := by omega
        have hmod : r % j ≤ j - 1 := by have hlt_m := Nat.mod_lt r hj1; omega
        have hdiv_le2 : r / j ≤ k - 2 := by
          have := Nat.lt_of_lt_of_le hlt (le_refl (k - 1)); omega
        have h1 := Nat.add_le_add (Nat.mul_le_mul_right (h * a + j * d) hdiv_le2)
          (Nat.mul_le_mul_right (h * a + d) hmod)
        have hd_nonneg : (0 : ℤ) ≤ ((j : ℤ) - 1) * d := by
          have : (1 : ℤ) ≤ j := by omega
          positivity
        have h1_z : ((r / j : ℕ) : ℤ) * (h * a + j * d) + ((r % j : ℕ) : ℤ) * (h * a + d) ≤
            ((k : ℤ) - 2) * (h * a + j * d) + ((j : ℤ) - 1) * (h * a + d) := by
          zify [hk2, hj1] at h1; exact h1
        rw [← Int.ofNat_le]
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub hj,
          Nat.cast_ofNat, Nat.cast_one]
        linarith
      · have hmod_eq := Nat.div_add_mod r j
        have hjk_eq : j * (k - 1) = (k - 1) * j := mul_comm _ _
        rw [heq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [heq] at hmod_eq; omega)) _
    · have hle := Finset.le_sup (f := fun r ↦
        (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r))
        (Finset.mem_range.mpr (by omega : a - 1 < a))
      rw [aperyMin_closure_shifted_one_j_eq_add ha hj1 hak had hcond (by omega)] at hle
      have ha1 : a - 1 = (k - 1) * j + (j - 2) := by omega
      rwa [ha1, div_mul_add_eq hj1 (k - 1) (j - 2) (by omega),
        mod_mul_add_eq (k - 1) (j - 2) (by omega)] at hle
  rw [hsup]
  have hak_z : (a : ℤ) + 1 = k * j := by exact_mod_cast hak
  have hdiv_exact : ((h : ℤ) * a * (a + 1)) / j = h * a * k := by
    have hj0 : (j : ℤ) ≠ 0 := by omega
    rw [show (h : ℤ) * a * (a + 1) = (h * a * k) * j by rw [hak_z]; ring,
      Int.mul_ediv_cancel _ hj0]
  rw [hdiv_exact]; zify [hk, hj]; rw [show (a : ℤ) = k * j - 1 by linarith]; ring

/-- Frobenius number of `closure ({a, h * a + d, h * a + j * d} : Set ℕ)` when `2 ≤ t < j`,
`a + t = k * j`, `1 ≤ k`, `a.Coprime d`, `d ≤ h`, and `0 ≤ (h : ℤ) * k + d - h * t`. -/
theorem numericalFrobenius_closure_shifted_one_j_two_le {a h d j k t : ℕ}
    (hk : 1 ≤ k) (ht_ge : 2 ≤ t) (ht_lt : t < j) (hat : a + t = k * j)
    (had : a.Coprime d) (hdh : d ≤ h) (hcond : 0 ≤ (h : ℤ) * k + d - h * t) :
    (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).numericalFrobenius =
      ((a / j : ℕ) : ℤ) * ((h : ℤ) * a + j * d) + ((j : ℤ) - 2) * h * a - d - a := by
  have hj1 : 1 ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  have ha_pos : 0 < a := by have hkj : j ≤ k * j := Nat.le_mul_of_pos_left j hk; omega
  have hk1 : (k - 1) * j + j = k * j := by
    nth_rw 2 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]
  have ha_div : a / j = k - 1 := by
    rw [show a = (k - 1) * j + (j - t) by omega, div_mul_add_eq hj1 (k - 1) (j - t) (by omega)]
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha_mem ha_pos, ← sup_aperyMin_mul _ ha_pos had]
  let M : ℕ := (k - 1) * (h * a + j * d) + (j - 2) * (h * a) - d
  have hM_le : d ≤ (k - 1) * (h * a + j * d) + (j - 2) * (h * a) := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · rcases Nat.eq_zero_or_pos h with rfl | _
      · omega
      · have hprod : h ≤ h * ((j - 2) * a) :=
          Nat.le_mul_of_pos_right h (Nat.mul_pos (by omega) ha_pos)
        rw [show h * ((j - 2) * a) = (j - 2) * (h * a) by ring] at hprod
        exact le_trans hdh (le_trans hprod (Nat.le_add_left _ _))
    · have hjd : j * d ≤ (k - 1) * (h * a + j * d) :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
      exact le_trans (Nat.le_mul_of_pos_left d (by omega)) (le_trans hjd (Nat.le_add_right _ _))
  have hM_z : (M : ℤ) =
      ((k : ℤ) - 2) * ((h : ℤ) * a + j * d) + ((j : ℤ) - 1) * (h * a + d) := by
    dsimp only [M]; zify [hM_le, hk, hj1, hj2]; ring
  have hdiff_le : ((j : ℤ) - t) * d ≤ (t - 1) * h * a := by
    have hjt : (j : ℤ) - t ≤ a := by
      have hk_z : (1 : ℤ) ≤ k := by exact_mod_cast hk
      have : (j : ℤ) ≤ k * j := by nlinarith
      omega
    have hdh_z : (d : ℤ) ≤ h := by exact_mod_cast hdh
    have h1 : ((j : ℤ) - t) * d ≤ a * h := by nlinarith
    have h2 : (a : ℤ) * h ≤ (t - 1) * h * a := by
      nlinarith [show (0 : ℤ) ≤ (a : ℤ) * h by positivity]
    exact h1.trans h2
  have hsup_le : (Finset.range a).sup
      (fun r ↦ (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r)) ≤
      M := by
    refine Finset.sup_le fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj1 hat had hcond hr]
    have hdiv_lt : r / j < k := Nat.div_lt_of_lt_mul (by rw [← mul_comm k j]; omega)
    have hdiv_le1 : r / j ≤ k - 1 := Nat.le_of_lt_succ (by omega : r / j < (k - 1) + 1)
    rcases Nat.lt_or_eq_of_le hdiv_le1 with hlt | heq
    · have h0_lt : 0 < k - 1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      have hk2 : 2 ≤ k := by omega
      have hmod : r % j ≤ j - 1 := by have hlt_m := Nat.mod_lt r hj1; omega
      have hdiv_le2 : r / j ≤ k - 2 := by
        have := Nat.lt_of_lt_of_le hlt (le_refl (k - 1)); omega
      have h1 := Nat.add_le_add (Nat.mul_le_mul_right (h * a + j * d) hdiv_le2)
        (Nat.mul_le_mul_right (h * a + d) hmod)
      rw [← Int.ofNat_le, hM_z]; zify [hk2, hj1] at h1; exact h1
    · have hmod_eq := Nat.div_add_mod r j
      have hjk_eq : j * (k - 1) = (k - 1) * j := mul_comm _ _
      have hmod_le : r % j ≤ j - t - 1 := by rw [heq] at hmod_eq; omega
      have h1 : (r / j) * (h * a + j * d) + (r % j) * (h * a + d) ≤
          (k - 1) * (h * a + j * d) + (j - t - 1) * (h * a + d) := by
        rw [heq]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hmod_le) _
      rw [Nat.sub_sub] at h1
      have h1_z : ((r / j : ℕ) : ℤ) * (h * a + j * d) + ((r % j : ℕ) : ℤ) * (h * a + d) ≤
          ((k : ℤ) - 1) * (h * a + j * d) + ((j : ℤ) - (t + 1)) * (h * a + d) := by
        zify [hk, show t + 1 ≤ j by omega] at h1; exact h1
      rw [← Int.ofNat_le, hM_z]; simp only [Nat.cast_add, Nat.cast_mul]; linarith
  have hsup_ge : M ≤ (Finset.range a).sup
      (fun r ↦ (AddSubmonoid.closure ({a, h * a + d, h * a +
        j * d} : Set ℕ)).aperyMin a (d * r)) := by
    rcases Nat.eq_or_lt_of_le hk with hk1_eq | hk2
    · subst hk1_eq
      have hle := Finset.le_sup (f := fun r ↦
        (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r))
        (Finset.mem_range.mpr (by omega : a - 1 < a))
      rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj1 hat had hcond (by omega),
        Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), zero_mul, zero_add] at hle
      have ha_jt : (a : ℤ) = j - t := by omega
      have hge_cond : (t - 1) * (h : ℤ) * a ≤ (j - t) * d := by
        have h1 : ((t : ℤ) - 1) * h ≤ d := by simp only [Nat.cast_one, mul_one] at hcond; linarith
        calc ((t : ℤ) - 1) * h * a ≤ d * a := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg a)
          _ = ((j : ℤ) - t) * d := by rw [ha_jt]; ring
      have heq_t : (((a - 1) * (h * a + d) : ℕ) : ℤ) = (M : ℤ) := by
        have hdiff0 : ((j : ℤ) - t) * d = (t - 1) * h * a := le_antisymm hdiff_le hge_cond
        rw [hM_z]; zify [ha_pos]; rw [ha_jt] at hdiff0 ⊢; linear_combination hdiff0
      rw [← Int.ofNat_le, ← heq_t]; exact Int.ofNat_le.mpr hle
    · have hk2' : 2 ≤ k := hk2
      let r₀ := (k - 2) * j + (j - 1)
      have hr₀_lt : r₀ < a := by
        have hk2_j : (k - 2) * j + j = (k - 1) * j := by
          nth_rw 1 [show k - 1 = (k - 2) + 1 by omega]; rw [add_mul, one_mul]
        omega
      have hle := Finset.le_sup (f := fun r ↦
        (AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r))
        (Finset.mem_range.mpr hr₀_lt)
      rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj1 hat had hcond hr₀_lt,
        div_mul_add_eq hj1 (k - 2) (j - 1) (by omega),
        mod_mul_add_eq (k - 2) (j - 1) (by omega)] at hle
      rw [← Int.ofNat_le, hM_z]
      have hle_z := Int.ofNat_le.mpr hle
      zify [hk2', hj1] at hle_z; exact hle_z
  rw [le_antisymm hsup_le hsup_ge, ha_div]
  dsimp only [M]; zify [hM_le, hk, hj1, hj2]; ring

private lemma aperyMin_shifted_one_j_rat {a h d j k t r : ℕ}
    (ha : 0 < a) (hj : 1 ≤ j) (hat : a + t = k * j) (had : a.Coprime d)
    (hcond : 0 ≤ (h : ℤ) * k + d - h * t) (hr : r < a) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) =
      (r : ℚ) * (h * a + d) - ((r / j : ℕ) : ℚ) * (j - 1) * (h * a) := by
  rw [aperyMin_closure_shifted_one_j ha hj hat had hcond hr]
  have hle : (r / j) * (j - 1) * (h * a) ≤ r * (h * a + d) := by
    have h1 : (r / j) * (j - 1) ≤ r := by
      have h2 := Nat.div_add_mod r j
      have h3 : (r / j) * (j - 1) ≤ j * (r / j) := by
        rw [mul_comm (r / j) (j - 1)]; exact Nat.mul_le_mul_right _ (Nat.sub_le j 1)
      omega
    exact Nat.le_trans (Nat.mul_le_mul_right (h * a) h1) (Nat.mul_le_mul_left r (by omega))
  push_cast [hle, hj]; rfl

private lemma sum_aperyMin_shifted_one_j_eq {a h d j k t : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (had : a.Coprime d) (hcond : 0 ≤ (h : ℤ) * k + d - h * t) :
    ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) =
      (a : ℚ) * (h * a + d) * (a - 1) / 2 -
        (h : ℚ) * a * (j - 1) * (a - t) / 2 * (((a : ℚ) + t) / j - 1) := by
  have hj1 : 1 ≤ j := by omega
  have hcongr : ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) =
      ∑ r ∈ Finset.range a, ((r : ℚ) * (h * a + d) - ((r / j : ℕ) : ℚ) * (j - 1) * (h * a)) :=
    Finset.sum_congr rfl fun r hr ↦
      aperyMin_shifted_one_j_rat ha hj1 hat had hcond (Finset.mem_range.mp hr)
  rw [hcongr, Finset.sum_sub_distrib,
    show ∑ r ∈ Finset.range a, (r : ℚ) * ((h : ℚ) * a + d) =
      (∑ r ∈ Finset.range a, (r : ℚ)) * ((h : ℚ) * a + d) by rw [Finset.sum_mul],
    show ∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ) * (j - 1) * (h * a) =
      (∑ r ∈ Finset.range a, ((r / j : ℕ) : ℚ)) * ((j - 1) * (h * a)) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring,
    sum_range_id_rat, sum_div_range_sub hk ht hat]
  ring

/-- Sylvester number (genus) of `closure ({a, h * a + d, h * a + j * d} : Set ℕ)` under `0 < a`,
`1 ≤ k`, `t < j`, `a + t = k * j`, `a.Coprime d`, and `0 ≤ (h : ℤ) * k + d - h * t`. -/
theorem numericalGenus_closure_shifted_one_j {a h d j k t : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (had : a.Coprime d) (hcond : 0 ≤ (h : ℤ) * k + d - h * t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).numericalGenus : ℚ) =
      ((a : ℚ) - 1) * (h * a + d - 1) / 2 -
        (h : ℚ) * (j - 1) * (a - t) / 2 * (((a : ℚ) + t) / j - 1) := by
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalGenus_eq_sum_aperyMin hS ha_mem ha, ← sum_aperyMin_mul _ ha had,
    sum_aperyMin_shifted_one_j_eq ha hk ht hat had hcond]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp [ha0]; ring

/-- Sylvester sum (`gapPowerSum 1`) of `closure ({a, h * a + d, h * a + j * d} : Set ℕ)` under
`0 < a`, `1 ≤ k`, `t < j`, `a + t = k * j`, `a.Coprime d`, and
`0 ≤ (h : ℤ) * k + d - h * t`. -/
theorem gapPowerSum_one_closure_shifted_one_j {a h d j k t : ℕ}
    (ha : 0 < a) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (had : a.Coprime d) (hcond : 0 ≤ (h : ℤ) * k + d - h * t) :
    ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((h : ℚ) * a + d) ^ 2 * (2 * a ^ 2 - 3 * a + 1) / 12 +
        (h : ℚ) ^ 2 * a * (j - 1) ^ 2 * (k - 1) / 6 *
          (j * k ^ 2 - j * k / 2 - 3 * t * k + 3 * t) -
        (h : ℚ) * (h * a + d) * (j - 1) * (k - 1) / 6 *
          (2 * j ^ 2 * (k ^ 2 + k / 4) - 2 * k * j * (3 * t + 3 / 4) + 3 * t * (t + 1)) -
        (a : ℚ) * (h * a + d) * (a - 1) / 4 +
        (h : ℚ) * a * (j - 1) * (a - t) / 4 * (((a : ℚ) + t) / j - 1) +
        ((a : ℚ) ^ 2 - 1) / 12 := by
  have hj1 : 1 ≤ j := by omega
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [gapPowerSum_one_eq_sum_aperyMin hS ha_mem ha,
    ← sum_aperyMin_mul _ ha had (fun x ↦ (x : ℚ) ^ 2),
    ← sum_aperyMin_mul _ ha had (fun x ↦ (x : ℚ)),
    sum_aperyMin_shifted_one_j_eq ha hk ht hat had hcond]
  have hcongr : ∑ r ∈ Finset.range a,
        ((AddSubmonoid.closure ({a, h * a + d, h * a +
          j * d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ 2 =
      ∑ r ∈ Finset.range a,
        ((r : ℚ) ^ 2 * (h * a + d) ^ 2 +
          ((r / j : ℕ) : ℚ) ^ 2 * ((j : ℚ) - 1) ^ 2 * (h * a) ^ 2 -
          2 * (h * a) * (h * a + d) * (j - 1) * ((r : ℚ) * ((r / j : ℕ) : ℚ))) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [aperyMin_shifted_one_j_rat ha hj1 hat had hcond (Finset.mem_range.mp hr)]; ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_range_sq_rat,
    sum_div_sq_range_sub hk ht hat, sum_mul_div_range_sub hk ht hat]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp [ha0]; ring

private lemma one_sub_ratFunc_X_pow_ne_zero (K : Type*) [Field K] {m : ℕ} (hm : 0 < m) :
    (1 - RatFunc.X ^ m : RatFunc K) ≠ 0 := by
  have hpoly : (1 - Polynomial.X ^ m : K[X]) ≠ 0 := by
    intro h0; have hev := congrArg (fun P : K[X] ↦ P.coeff 0) h0; simp [hm.ne] at hev
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero hpoly

private lemma sum_range_ratFunc_X_pow (K : Type*) [Field K] {m : ℕ} (hm : 0 < m) (n : ℕ) :
    ∑ i ∈ Finset.range n, (RatFunc.X ^ m : RatFunc K) ^ i =
      (1 - RatFunc.X ^ (m * n)) / (1 - RatFunc.X ^ m) := by
  have hne := one_sub_ratFunc_X_pow_ne_zero K hm
  have hg := mul_geom_sum (RatFunc.X ^ m : RatFunc K) n
  rw [← pow_mul] at hg
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; linear_combination -hg)

/-- Rational-function formula in `RatFunc K` for the Apéry polynomial `S.aperyPolynomial K a`
of `S = closure ({a, h * a + d, h * a + j * d} : Set ℕ)` over any field `K` under `1 < a`,
`1 ≤ k`, `t < j`, `a + t = k * j`, `a.Coprime d`, and `0 ≤ (h : ℤ) * k + d - h * t`. -/
theorem aperyPolynomial_closure_shifted_one_j {K : Type*} [Field K] {a h d j k t : ℕ}
    (ha : 1 < a) (hk : 1 ≤ k) (ht : t < j) (hat : a + t = k * j)
    (had : a.Coprime d) (hcond : 0 ≤ (h : ℤ) * k + d - h * t) :
    algebraMap K[X] (RatFunc K)
        ((AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ)).aperyPolynomial K a) =
      ((1 - RatFunc.X ^ (j * (h * a + d))) / (1 - RatFunc.X ^ (h * a + d))) *
          ((1 - RatFunc.X ^ ((h * a + j * d) * (k - 1))) / (1 - RatFunc.X ^ (h * a + j * d))) +
        RatFunc.X ^ ((k - 1) * (h * a + j * d)) *
          (1 - RatFunc.X ^ ((h * a + d) * (j - t))) / (1 - RatFunc.X ^ (h * a + d)) := by
  have ha_pos : 0 < a := by omega
  have hj_pos : 0 < j := Nat.zero_lt_of_lt ht
  have hd_pos : 0 < d := by
    by_contra! hd0; rw [show d = 0 by omega, Nat.coprime_zero_right] at had; omega
  have hS := isNumericalSemigroup_closure_three_arith (h := h) (j := j) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a + d, h * a + j * d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [aperyPolynomial_eq_sum_range K hS ha_mem ha_pos, ← sum_aperyMin_mul _ ha_pos had, map_sum]
  have hsplit_a : a = (k - 1) * j + (j - t) := by
    have hk1 : (k - 1) * j + j = k * j := by
      nth_rw 2 [← Nat.sub_add_cancel hk]; rw [add_mul, one_mul]
    omega
  rw [show ∑ r ∈ Finset.range a, algebraMap K[X] (RatFunc K) _ =
      ∑ r ∈ Finset.range ((k - 1) * j),
        (RatFunc.X : RatFunc K) ^ ((r / j) * (h * a + j * d) + (r % j) * (h * a + d)) +
      ∑ r ∈ Finset.Ico ((k - 1) * j) a,
        (RatFunc.X : RatFunc K) ^ ((r / j) * (h * a + j * d) + (r % j) * (h * a + d)) from by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le ((k - 1) * j)) (by omega : (k - 1) * j ≤ a),
      Nat.Ico_zero_eq_range]
    refine congrArg₂ (· + ·) ?_ ?_ <;> refine Finset.sum_congr rfl fun r hr ↦ ?_
    · rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj_pos hat had hcond
        (by rw [Finset.mem_range] at hr; omega), map_pow, RatFunc.algebraMap_X]
    · rw [aperyMin_closure_shifted_one_j_eq_add ha_pos hj_pos hat had hcond
        (Finset.mem_Ico.mp hr).2, map_pow, RatFunc.algebraMap_X]]
  have hmain :
      ∑ r ∈ Finset.range ((k - 1) * j),
          (RatFunc.X : RatFunc K) ^ ((r / j) * (h * a + j * d) + (r % j) * (h * a + d)) =
        (∑ r₁ ∈ Finset.range j, (RatFunc.X ^ (h * a + d) : RatFunc K) ^ r₁) *
          ∑ s ∈ Finset.range (k - 1), (RatFunc.X ^ (h * a + j * d) : RatFunc K) ^ s := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← pow_mul, mul_comm (h * a + d), mul_comm (h * a + j * d), ← pow_add,
      ← Finset.sum_product']
    refine Finset.sum_bij (fun r _ ↦ (r % j, r / j)) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_range] at hr
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hj_pos),
        Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr))⟩
    · intro r₁ _ r₂ _ heq
      have h1 : r₁ % j = r₂ % j := congrArg Prod.fst heq
      have h2 : r₁ / j = r₂ / j := congrArg Prod.snd heq
      rw [← Nat.div_add_mod r₁ j, ← Nat.div_add_mod r₂ j, h1, h2]
    · rintro ⟨r₁, s⟩ hsr
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsr
      refine ⟨s * j + r₁, Finset.mem_range.mpr ?_,
        Prod.ext (mod_mul_add_eq s r₁ hsr.1) (div_mul_add_eq hj_pos s r₁ hsr.1)⟩
      have h2 : (s + 1) * j ≤ (k - 1) * j := Nat.mul_le_mul_right j hsr.2
      rw [add_mul, one_mul] at h2; omega
    · intro r _; congr 1; ring
  have htail :
      ∑ r ∈ Finset.Ico ((k - 1) * j) a,
          (RatFunc.X : RatFunc K) ^ ((r / j) * (h * a + j * d) + (r % j) * (h * a + d)) =
        (RatFunc.X : RatFunc K) ^ ((k - 1) * (h * a + j * d)) *
          ∑ r₁ ∈ Finset.range (j - t), (RatFunc.X ^ (h * a + d) : RatFunc K) ^ r₁ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - (k - 1) * j) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro r₁ hr₁; rw [Finset.mem_range] at hr₁
      exact ⟨(k - 1) * j + r₁, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Ico] at hr
      have hr_eq : r = (k - 1) * j + (r - (k - 1) * j) := (Nat.add_sub_cancel' hr.1).symm
      conv_lhs =>
        rw [hr_eq, div_mul_add_eq hj_pos (k - 1) _ (by omega),
          mod_mul_add_eq (k - 1) _ (by omega), pow_add]
      rw [← pow_mul, mul_comm (h * a + d)]
  have hpos1 : 0 < h * a + d := by positivity
  have hpos2 : 0 < h * a + j * d := by positivity
  rw [hmain, htail, sum_range_ratFunc_X_pow K hpos1 j, sum_range_ratFunc_X_pow K hpos2 (k - 1),
    sum_range_ratFunc_X_pow K hpos1 (j - t), mul_comm j (h * a + d)]
  ring

end ThreeVarArith

section RobertsAndCorollaries

/-- Roberts's Frobenius theorem, Case 1 (`j ∣ a + 1`): for `2 < a`, `2 < j`, and `j ∣ a + 1`,
`(closure ({a, a + 1, a + j} : Set ℕ)).numericalFrobenius = a * (a + 1) / j + (j - 3) * a - 1`.
This holds without requiring `(a : ℤ) ≥ j ^ 2 - 5 * j + 3`. -/
theorem numericalFrobenius_closure_add_one_add_of_dvd {a j : ℕ}
    (ha : 2 < a) (hj : 2 < j) (hdvd : j ∣ a + 1) :
    (AddSubmonoid.closure ({a, a + 1, a + j} : Set ℕ)).numericalFrobenius =
      ((a : ℤ) * (a + 1)) / j + ((j : ℤ) - 3) * a - 1 := by
  obtain ⟨k, hk⟩ := hdvd
  have h := numericalFrobenius_closure_shifted_one_j_one (a := a) (h := 1) (d := 1) (j := j)
    (k := k) (by omega) (by omega) (by linarith) (Nat.coprime_one_right a)
  simp only [one_mul, mul_one, Nat.cast_one] at h
  rw [h]; ring

/-- Roberts's Frobenius theorem, Case 2 (`¬ j ∣ a + 1`): for `2 < a`, `2 < j`, `¬ j ∣ a + 1`,
and `(a : ℤ) ≥ j ^ 2 - 4 * j + 2`,
`numericalFrobenius = ⌊(a + 1) / j⌋ * (a + j) + (j - 3) * a - 1` for `{a, a + 1, a + j}`. -/
theorem numericalFrobenius_closure_add_one_add_of_not_dvd {a j : ℕ}
    (ha : 2 < a) (hj : 2 < j) (hndvd : ¬ j ∣ a + 1) (ha_ge : (a : ℤ) ≥ j ^ 2 - 4 * j + 2) :
    (AddSubmonoid.closure ({a, a + 1, a + j} : Set ℕ)).numericalFrobenius =
      (((a + 1) / j : ℕ) : ℤ) * ((a : ℤ) + j) + ((j : ℤ) - 3) * a - 1 := by
  have hj0 : 0 < j := by omega
  by_cases hja : j ∣ a
  · obtain ⟨k, hk⟩ := hja
    rw [mul_comm] at hk
    have hk_pos : 1 ≤ k := by by_contra! hk0; rw [show k = 0 by omega, zero_mul] at hk; omega
    have h := numericalFrobenius_closure_shifted_one_j_zero (a := a) (h := 1) (d := 1)
      (j := j) (k := k) (by omega) hk_pos hk (Nat.coprime_one_right a)
    have hdiv_add : (a + 1) / j = k := by rw [hk, div_mul_add_eq hj0 k 1 (by omega)]
    have ha_z : (a : ℤ) = k * j := by exact_mod_cast hk
    have hdiv_sq : ((a : ℤ) ^ 2) / j = k * a := by
      have hj_z : (j : ℤ) ≠ 0 := by omega
      rw [show ((a : ℤ) ^ 2) = (k * a) * j by rw [sq]; nth_rw 1 [ha_z]; ring,
        Int.mul_ediv_cancel _ hj_z]
    simp only [one_mul, mul_one, Nat.cast_one] at h ⊢
    rw [h, hdiv_add, hdiv_sq, ha_z]; ring
  · let t := j - a % j
    let k := a / j + 1
    have hmod_pos : 0 < a % j := Nat.pos_of_ne_zero fun h0 ↦ hja (Nat.dvd_of_mod_eq_zero h0)
    have hmod_lt : a % j < j := Nat.mod_lt a hj0
    have ht_lt : t < j := by dsimp only [t]; omega
    have ht_ge : 2 ≤ t := by
      dsimp only [t]; by_contra! ht1
      apply hndvd; refine ⟨a / j + 1, ?_⟩
      have hdiv := Nat.div_add_mod a j
      rw [show a % j = j - 1 by omega] at hdiv
      rw [mul_add, mul_one]; omega
    have hat : a + t = k * j := by
      dsimp only [t, k]; have hdiv := Nat.div_add_mod a j
      rw [add_mul, one_mul, mul_comm (a / j) j]; omega
    have hcond : 0 ≤ (1 : ℤ) * k + 1 - 1 * t := by
      have hkj_ge : ((t : ℤ) - 1) * j ≤ k * j := by
        have hat_z : (a : ℤ) + t = k * j := by exact_mod_cast hat
        rcases Nat.lt_or_eq_of_le (show t ≤ j - 1 by omega) with ht_le2 | ht_eq
        · have hj1 : (0 : ℤ) ≤ j - 1 := by omega
          have hgap : (0 : ℤ) ≤ ((j : ℤ) - 2 - t) * (j - 1) := mul_nonneg (by omega) hj1
          linarith
        · have ht_z : (t : ℤ) = j - 1 := by
            have h := congrArg (Nat.cast : ℕ → ℤ) ht_eq; zify [hj0] at h; exact h
          have hgt : ((j : ℤ) - 3) * j < (k : ℤ) * j := by nlinarith
          have hk_gt : (j : ℤ) - 3 < k := by
            by_contra! hle
            have : (k : ℤ) * j ≤ ((j : ℤ) - 3) * j := mul_le_mul_of_nonneg_right hle (by omega)
            omega
          rw [ht_z]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hj_pos : (0 : ℤ) < j := by omega
      have hle_kt : (t : ℤ) - 1 ≤ k := by
        by_contra! hlt
        have : (k : ℤ) * j < ((t : ℤ) - 1) * j := mul_lt_mul_of_pos_right hlt hj_pos
        omega
      linarith
    have h := numericalFrobenius_closure_shifted_one_j_two_le (a := a) (h := 1) (d := 1)
      (j := j) (k := k) (t := t) (by dsimp only [k]; omega) ht_ge ht_lt hat
      (Nat.coprime_one_right a) le_rfl hcond
    have hdiv_eq : (a + 1) / j = a / j := by
      have ha1 : a + 1 = (a / j) * j + (a % j + 1) := by
        have hdiv := Nat.div_add_mod a j; rw [mul_comm (a / j) j]; omega
      rw [ha1, div_mul_add_eq hj0 (a / j) (a % j + 1) (by dsimp only [t] at ht_ge; omega)]
    simp only [one_mul, mul_one, Nat.cast_one] at h ⊢
    rw [h, hdiv_eq]; ring

/-- Frobenius number of `closure ({s * a, s * a + 1, s * a + a} : Set ℕ)` for `2 < a` and
`1 ≤ s`. -/
theorem numericalFrobenius_closure_mul_add_one_add {a s : ℕ} (ha : 2 < a) (hs : 1 ≤ s) :
    (AddSubmonoid.closure ({s * a, s * a + 1, s * a + a} : Set ℕ)).numericalFrobenius =
      (a : ℤ) * s * ((a : ℤ) + s - 2) - 1 := by
  have h := numericalFrobenius_closure_shifted_one_j_zero (a := s * a) (h := 1) (d := 1)
    (j := a) (k := s) (by omega) hs rfl (Nat.coprime_one_right (s * a))
  have hdiv_exact : (((s * a : ℕ) : ℤ) ^ 2) / a = s ^ 2 * a := by
    have ha0 : (a : ℤ) ≠ 0 := by omega
    rw [show (((s * a : ℕ) : ℤ) ^ 2) = (s ^ 2 * a) * a by push_cast; ring,
      Int.mul_ediv_cancel _ ha0]
  simp only [one_mul, mul_one, Nat.cast_one] at h ⊢
  rw [h, hdiv_exact]; push_cast; ring

/-- Hujter's Frobenius formula for `closure ({a ^ 2, a ^ 2 + 1, a ^ 2 + a} : Set ℕ)` (`2 < a`). -/
theorem numericalFrobenius_closure_sq_add_one_add {a : ℕ} (ha : 2 < a) :
    (AddSubmonoid.closure ({a ^ 2, a ^ 2 + 1, a ^ 2 + a} : Set ℕ)).numericalFrobenius =
      2 * (a : ℤ) ^ 3 - 2 * a ^ 2 - 1 := by
  have h := numericalFrobenius_closure_mul_add_one_add ha (by omega : 1 ≤ a)
  rw [← sq a] at h; rw [h]; ring

end RobertsAndCorollaries

section NegOneOneOptimization

/-- Signed minimum total coordinate sum `O_{(-1, 1)}(M) = M.natAbs` for any `M : ℤ`. -/
theorem optIntRepCount_neg_one_one (M : ℤ) :
    optIntRepCount ![-1, 1] M = M.natAbs := by
  let x₀ : Fin 2 → ℕ := if 0 ≤ M then ![0, M.natAbs] else ![M.natAbs, 0]
  have hx₀ : ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x₀ i : ℤ) = M := by
    simp only [x₀]
    split_ifs with hM
    · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_zero, mul_zero, zero_add, one_mul]
      exact Int.natAbs_of_nonneg hM
    · simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Nat.cast_zero, mul_zero, add_zero]
      have hnat : (M.natAbs : ℤ) = -M := Int.ofNat_natAbs_of_nonpos (by omega)
      linarith
  have hx₀_sum : ∑ i, x₀ i = M.natAbs := by
    simp only [x₀]; split_ifs <;> simp [Fin.sum_univ_two]
  refine (optIntRepCount_eq_iff ⟨x₀, hx₀⟩ M.natAbs).mpr ⟨⟨x₀, hx₀, hx₀_sum⟩, ?_⟩
  rintro c ⟨x, hx_sum, rfl⟩
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hx_sum ⊢
  refine Int.ofNat_le.mp ?_
  rcases le_total 0 M with hM | hM
  · rw [Int.natAbs_of_nonneg hM]; omega
  · rw [Int.ofNat_natAbs_of_nonpos hM]; omega

/-- For `0 ≤ M`, `![0, M.natAbs]` achieves `optIntRepCount ![-1, 1] M`. -/
theorem optIntRepCount_neg_one_one_minimizer_nonneg {M : ℤ} (hM : 0 ≤ M) :
    ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (![0, M.natAbs] i : ℤ) = M ∧
      ∑ i, ![0, M.natAbs] i = optIntRepCount ![-1, 1] M := by
  rw [optIntRepCount_neg_one_one]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_zero, mul_zero, zero_add, one_mul, and_true]
  exact Int.natAbs_of_nonneg hM

/-- For `M ≤ 0`, `![M.natAbs, 0]` achieves `optIntRepCount ![-1, 1] M`. -/
theorem optIntRepCount_neg_one_one_minimizer_nonpos {M : ℤ} (hM : M ≤ 0) :
    ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (![M.natAbs, 0] i : ℤ) = M ∧
      ∑ i, ![M.natAbs, 0] i = optIntRepCount ![-1, 1] M := by
  rw [optIntRepCount_neg_one_one]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.cast_zero, mul_zero, add_zero, and_true]
  have hnat : (M.natAbs : ℤ) = -M := Int.ofNat_natAbs_of_nonpos hM
  linarith

end NegOneOneOptimization

section ThreeVarSymmetric

private lemma setGcd_insert_range_neg_one_one {a h d : ℕ} (had : a.Coprime d) :
    Nat.setGcd (insert a (Set.range ![h * a - d, h * a + d])) = 1 := by
  refine Nat.dvd_one.mp ?_
  set g := Nat.setGcd (insert a (Set.range ![h * a - d, h * a + d]))
  have ha : g ∣ a := Nat.setGcd_dvd_of_mem (Set.mem_insert a _)
  have h1 : g ∣ h * a + d := Nat.setGcd_dvd_of_mem (Set.mem_insert_of_mem a ⟨1, rfl⟩)
  have hd : g ∣ d := (Nat.dvd_add_right (dvd_mul_of_dvd_right ha h)).mp h1
  exact had.gcd_eq_one ▸ Nat.dvd_gcd ha hd

private lemma isNumericalSemigroup_closure_three_sym {a h d : ℕ} (had : a.Coprime d) :
    (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).IsNumericalSemigroup := by
  rw [← insert_range_pair, isNumericalSemigroup_closure_iff]
  exact setGcd_insert_range_neg_one_one had

private lemma ha_pos_of_lt_mul {a h d : ℕ} (hgt : d < h * a) : 0 < a :=
  Nat.pos_of_ne_zero fun ha0 ↦ by simp [ha0] at hgt

private lemma hh_pos_of_lt_mul {a h d : ℕ} (hgt : d < h * a) : 0 < h :=
  Nat.pos_of_ne_zero fun hh0 ↦ by simp [hh0] at hgt

private lemma s_lt_a_of_lt_mul {a h d : ℕ} (hgt : d < h * a) : (h * a - d) / (2 * h) < a := by
  have hh := hh_pos_of_lt_mul hgt
  have ha := ha_pos_of_lt_mul hgt
  have hsub : h * a - d ≤ h * a := Nat.sub_le _ _
  have hlt : h * a - d < 2 * h * a := by nlinarith
  exact Nat.div_lt_of_lt_mul (by linarith)

/-- Piecewise Apéry minimum formula for `closure ({a, h * a - d, h * a + d} : Set ℕ)` under
`a.Coprime d`, `d < h * a`, and `r < a`. -/
theorem aperyMin_closure_shifted_neg_one_one {a h d r : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hr : r < a) :
    (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) =
      if r ≤ (h * a - d) / (2 * h) then (h * a + d) * r
      else (h * a - d) * (a - r) := by
  have ha := ha_pos_of_lt_mul hgt
  have hh := hh_pos_of_lt_mul hgt
  rw [← insert_range_pair]
  have hgcd := setGcd_insert_range_neg_one_one (h := h) had
  have hg : ∀ i : Fin 2, ((![h * a - d, h * a + d] i : ℕ) : ℤ) =
      (h : ℤ) * a + d * (![-1, 1] i) := by
    intro i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; zify [le_of_lt hgt]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; ring
  have hm0 : ∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = (0 : ℤ) * a + r :=
    ⟨![0, r], by simp [Fin.sum_univ_two]⟩
  have hm1 : ∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) = (-1 : ℤ) * a + r := by
    refine ⟨![a - r, 0], ?_⟩
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Nat.cast_zero, mul_zero, add_zero]
    zify [le_of_lt hr]; ring
  have ht0 : (((h * a + d) * r : ℕ) : ℤ) =
      (optIntRepCount ![-1, 1] ((0 : ℤ) * a + r) : ℤ) * ((h : ℤ) * a) + ((0 : ℤ) * a + r) * d := by
    rw [zero_mul, zero_add, optIntRepCount_neg_one_one, Int.natAbs_natCast]; push_cast; ring
  have ht1 : (((h * a - d) * (a - r) : ℕ) : ℤ) =
      (optIntRepCount ![-1, 1] ((-1 : ℤ) * a + r) : ℤ) * ((h : ℤ) * a) +
        ((-1 : ℤ) * a + r) * d := by
    rw [optIntRepCount_neg_one_one, Int.ofNat_natAbs_of_nonpos (by omega)]
    zify [le_of_lt hgt, le_of_lt hr]; ring
  have hnonneg : ∀ m : ℤ, 0 ≤ m → (∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) =
      m * a + r) → (((h * a + d) * r : ℕ) : ℤ) ≤
        (optIntRepCount ![-1, 1] (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d := by
    intro m hm _
    have hm_nonneg : 0 ≤ m * a + r := by nlinarith
    rw [optIntRepCount_neg_one_one, Int.natAbs_of_nonneg hm_nonneg]
    have hmul := mul_le_mul_of_nonneg_right (show (r : ℤ) ≤ m * a + r by nlinarith)
      (by positivity : (0 : ℤ) ≤ (h : ℤ) * a + d)
    push_cast; linarith
  have hneg : ∀ m : ℤ, m < 0 → (∃ x : Fin 2 → ℕ, ∑ i, (![-1, 1] : Fin 2 → ℤ) i * (x i : ℤ) =
      m * a + r) → (((h * a - d) * (a - r) : ℕ) : ℤ) ≤
        (optIntRepCount ![-1, 1] (m * a + r) : ℤ) * ((h : ℤ) * a) + (m * a + r) * d := by
    intro m hm _
    have hm_neg : m * a + r ≤ 0 := by nlinarith
    rw [optIntRepCount_neg_one_one, Int.ofNat_natAbs_of_nonpos hm_neg]
    have hsub_nonneg : (0 : ℤ) ≤ (h : ℤ) * a - d := by
      have hgt_z : (d : ℤ) < (h : ℤ) * a := by exact_mod_cast hgt
      linarith
    have hmul := mul_le_mul_of_nonneg_right (show (a : ℤ) - r ≤ -(m * a + r) by nlinarith)
      hsub_nonneg
    zify [le_of_lt hgt, le_of_lt hr]; linarith
  rw [aperyMin_intShift_eq_min ha had hg hgcd hm0 hm1 ht0 ht1 hnonneg hneg]
  have hcmp : (h * a + d) * r ≤ (h * a - d) * (a - r) ↔ r ≤ (h * a - d) / (2 * h) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * h)]
    zify [le_of_lt hgt, le_of_lt hr]
    constructor
    · intro hle
      have ha_pos_z : (0 : ℤ) < a := by exact_mod_cast ha
      by_contra! hgt_r
      have h1 : (h * a - d) * (a : ℤ) < (r * (2 * h)) * a := mul_lt_mul_of_pos_right hgt_r ha_pos_z
      linarith
    · intro hle; nlinarith
  split_ifs with hle
  · exact min_eq_left (hcmp.mpr hle)
  · exact min_eq_right (le_of_not_ge (hcmp.not.mpr hle))

/-- First branch of `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one`
(`r ≤ (h * a - d) / (2 * h)`). -/
theorem aperyMin_closure_shifted_neg_one_one_of_le {a h d r : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hr : r < a) (hle : r ≤ (h * a - d) / (2 * h)) :
    (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) =
      (h * a + d) * r := by
  simp [aperyMin_closure_shifted_neg_one_one had hgt hr, hle]

/-- Second branch of `Papers.arxiv_2303_07149.aperyMin_closure_shifted_neg_one_one`
(`(h * a - d) / (2 * h) < r < a`). -/
theorem aperyMin_closure_shifted_neg_one_one_of_lt {a h d r : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hr : r < a) (hlt : (h * a - d) / (2 * h) < r) :
    (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) =
      (h * a - d) * (a - r) := by
  simp [aperyMin_closure_shifted_neg_one_one had hgt hr, not_le_of_gt hlt]

/-- Frobenius number of `closure ({a, h * a - d, h * a + d} : Set ℕ)` under `a.Coprime d` and
`d < h * a`. -/
theorem numericalFrobenius_closure_shifted_neg_one_one {a h d : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) :
    (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).numericalFrobenius =
      max ((((h * a - d) / (2 * h) : ℕ) : ℤ) * (h * a + d) - a)
        (((a : ℤ) - Int.ceil (((h : ℚ) * a - d) / (2 * h))) * ((h : ℤ) * a - d) - a) := by
  have ha := ha_pos_of_lt_mul hgt
  have hh := hh_pos_of_lt_mul hgt
  have hs_lt : (h * a - d) / (2 * h) < a := s_lt_a_of_lt_mul hgt
  let s := (h * a - d) / (2 * h)
  let c := Int.ceil (((h : ℚ) * a - d) / (2 * h))
  have hS := isNumericalSemigroup_closure_three_sym (h := h) had
  have ha_mem : a ∈ AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ) :=
    subset_closure (Set.mem_insert a _)
  rw [numericalFrobenius_eq_sup_aperyMin hS ha_mem ha, ← sup_aperyMin_mul _ ha had]
  have hq_eq : ((h : ℚ) * a - d) / (2 * h) = ((h * a - d : ℕ) : ℚ) / (2 * h) := by
    push_cast [le_of_lt hgt]; rfl
  have h2h0 : (0 : ℚ) < 2 * h := by positivity
  have hc_bounds : (s : ℤ) ≤ c ∧ c ≤ a := by
    have hs_le_q : (s : ℚ) ≤ ((h : ℚ) * a - d) / (2 * h) := by
      rw [hq_eq, le_div_iff₀ h2h0]; exact_mod_cast Nat.div_mul_le_self (h * a - d) (2 * h)
    have hq_lt_a : ((h : ℚ) * a - d) / (2 * h) ≤ a := by
      rw [div_le_iff₀ h2h0]
      have : (0 : ℚ) ≤ h * a := by positivity
      have : (0 : ℚ) ≤ d := by positivity
      linarith
    exact ⟨Int.cast_le.mp (hs_le_q.trans (Int.le_ceil _)),
      Int.ceil_le.mpr (by exact_mod_cast hq_lt_a)⟩
  have hsub_pos : (0 : ℤ) ≤ (h : ℤ) * a - d := by
    have hgt_z : (d : ℤ) < (h : ℤ) * a := by exact_mod_cast hgt
    linarith
  let M_z := max ((s : ℤ) * (h * a + d)) (((a : ℤ) - c) * ((h : ℤ) * a - d))
  have hsup_eq : (((Finset.range a).sup
      (fun r ↦ (AddSubmonoid.closure ({a, h * a - d, h * a +
        d} : Set ℕ)).aperyMin a (d * r)) : ℕ) : ℤ) =
      M_z := by
    refine le_antisymm ?_ (max_le ?_ ?_)
    · have hM_eq : (M_z.toNat : ℤ) = M_z := Int.toNat_of_nonneg (le_max_of_le_left (by positivity))
      rw [← hM_eq]
      refine Int.ofNat_le.mpr (Finset.sup_le fun r hr ↦ Int.ofNat_le.mp ?_)
      rw [Finset.mem_range] at hr
      rw [hM_eq, aperyMin_closure_shifted_neg_one_one had hgt hr]
      split_ifs with hr_le
      · refine le_max_of_le_left ?_
        have hrs : (r : ℤ) ≤ s := by exact_mod_cast hr_le
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
        nlinarith [show (0 : ℤ) ≤ (h : ℤ) * a + d by positivity]
      · have hc_le_r : c ≤ r := by
          have hq_lt_r : ((h : ℚ) * a - d) / (2 * h) ≤ r := by
            rw [hq_eq, div_le_iff₀ h2h0]
            have hmul : h * a - d ≤ r * (2 * h) := by
              by_contra! hlt
              exact hr_le ((Nat.le_div_iff_mul_le (by omega)).mpr (by linarith))
            exact_mod_cast hmul
          exact Int.ceil_le.mpr (by exact_mod_cast hq_lt_r)
        refine le_max_of_le_right ?_; zify [le_of_lt hgt, le_of_lt hr]
        have hmul := mul_le_mul_of_nonneg_right (by omega : (a : ℤ) - r ≤ a - c) hsub_pos
        linarith
    · have hle := Int.ofNat_le.mpr (Finset.le_sup (f := fun r ↦
        (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r))
        (Finset.mem_range.mpr hs_lt))
      rw [aperyMin_closure_shifted_neg_one_one_of_le had hgt hs_lt le_rfl] at hle
      have hle_z : (s : ℤ) * (h * a + d) ≤ (((Finset.range a).sup
          (fun r ↦ (AddSubmonoid.closure ({a, h * a - d, h * a +
            d} : Set ℕ)).aperyMin a (d * r)) : ℕ) :
          ℤ) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at hle
        rw [mul_comm (s : ℤ)]
        exact hle
      exact hle_z
    · by_cases hca : c = a
      · rw [hca, sub_self, zero_mul]; exact Nat.cast_nonneg _
      · have hc_lt : c < a := lt_of_le_of_ne hc_bounds.2 hca
        let r₁ := c.toNat
        have hr₁_eq : (r₁ : ℤ) = c :=
          Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg s) hc_bounds.1)
        have hr₁_lt : r₁ < a := by omega
        have hle := Int.ofNat_le.mpr (Finset.le_sup (f := fun r ↦
          (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r))
          (Finset.mem_range.mpr hr₁_lt))
        rw [aperyMin_closure_shifted_neg_one_one had hgt hr₁_lt] at hle
        split_ifs at hle with hr₁_le
        · have hr₁_eq_s : r₁ = s := by have hsc : (s : ℤ) ≤ r₁ := hr₁_eq ▸ hc_bounds.1; omega
          have hq_le : ((h : ℚ) * a - d) / (2 * h) ≤ s := by
            have hc_le : ((h : ℚ) * a - d) / (2 * h) ≤ c := Int.le_ceil _
            rwa [← hr₁_eq, hr₁_eq_s] at hc_le
          rw [hq_eq, div_le_iff₀ h2h0] at hq_le
          have hle_nat : h * a - d ≤ 2 * h * s := by
            rw [mul_comm (2 * h) s]; exact_mod_cast hq_le
          have hdiv_nat := Nat.div_add_mod (h * a - d) (2 * h)
          change 2 * h * s + (h * a - d) % (2 * h) = h * a - d at hdiv_nat
          have hmul_z : (h : ℤ) * a - d = 2 * h * s := by
            have := congrArg (Nat.cast : ℕ → ℤ) (show h * a - d = 2 * h * s by omega)
            zify [le_of_lt hgt] at this; exact this
          rw [show ((a : ℤ) - c) * ((h : ℤ) * a - d) = (s : ℤ) * (h * a + d) by
            rw [← hr₁_eq, hr₁_eq_s]; linear_combination (a : ℤ) * hmul_z]
          push_cast at hle; rw [hr₁_eq_s] at hle; linarith
        · rw [← hr₁_eq]; zify [le_of_lt hgt, le_of_lt hr₁_lt] at hle; linarith
  rw [hsup_eq, max_sub_sub_right]

private lemma sum_Ico_aperyMin_mul_pow_neg_one_one {a h d s p : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.Ico 1 a,
        ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ p =
      ((h : ℚ) * a + d) ^ p * ∑ r ∈ Finset.range (s + 1), (r : ℚ) ^ p +
        ((h : ℚ) * a - d) ^ p * ∑ r ∈ Finset.Ico 1 (a - s), (r : ℚ) ^ p := by
  have hs_lt : s < a := hs ▸ s_lt_a_of_lt_mul hgt
  rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ s + 1) (by omega : s + 1 ≤ a)]
  have hleft :
      ∑ r ∈ Finset.Ico 1 (s + 1),
          ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ p =
        ((h : ℚ) * a + d) ^ p * ∑ r ∈ Finset.range (s + 1), (r : ℚ) ^ p := by
    have hcongr : ∑ r ∈ Finset.Ico 1 (s + 1),
          ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ p =
        ∑ r ∈ Finset.Ico 1 (s + 1), ((h : ℚ) * a + d) ^ p * (r : ℚ) ^ p :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        rw [aperyMin_closure_shifted_neg_one_one_of_le had hgt (by omega) (by omega)]
        push_cast; rw [mul_pow]
    rw [hcongr, ← Finset.mul_sum, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < s + 1), Nat.cast_zero,
      zero_pow (by omega), zero_add]
  have hright :
      ∑ r ∈ Finset.Ico (s + 1) a,
          ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ p =
        ((h : ℚ) * a - d) ^ p * ∑ r ∈ Finset.Ico 1 (a - s), (r : ℚ) ^ p := by
    have hcongr : ∑ r ∈ Finset.Ico (s + 1) a,
          ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a (d * r) : ℚ) ^ p =
        ∑ r ∈ Finset.Ico (s + 1) a, ((h : ℚ) * a - d) ^ p * ((a - r : ℕ) : ℚ) ^ p :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_Ico] at hr
        rw [aperyMin_closure_shifted_neg_one_one_of_lt had hgt hr.2 (by omega)]
        push_cast [le_of_lt hgt]; rw [mul_pow]
    rw [hcongr, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun r _ ↦ a - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro j hj
      rw [Finset.mem_Ico] at hj
      exact ⟨a - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hleft, hright]

private lemma sum_Ico_aperyMin_pow_neg_one_one {a h d s p : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) (hp : 1 ≤ p) :
    ∑ r ∈ Finset.Ico 1 a,
        ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyMin a r : ℚ) ^ p =
      ((h : ℚ) * a + d) ^ p * ∑ r ∈ Finset.range (s + 1), (r : ℚ) ^ p +
        ((h : ℚ) * a - d) ^ p * ∑ r ∈ Finset.Ico 1 (a - s), (r : ℚ) ^ p := by
  have ha := ha_pos_of_lt_mul hgt
  have hfull := sum_aperyMin_mul (AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)) ha had
    (fun x ↦ (x : ℚ) ^ p)
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot ha,
    Finset.sum_eq_sum_Ico_succ_bot ha] at hfull
  simp only [mul_zero, aperyMin_zero_right, Nat.cast_zero, zero_pow (by omega : p ≠ 0),
    zero_add] at hfull
  rw [← hfull, sum_Ico_aperyMin_mul_pow_neg_one_one had hgt hs hp]

/-- Sylvester number (genus) of `closure ({a, h * a - d, h * a + d} : Set ℕ)` under `a.Coprime d`
and `d < h * a`, with `s = (h * a - d) / (2 * h)`. -/
theorem numericalGenus_closure_shifted_neg_one_one {a h d s : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) :
    ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).numericalGenus : ℚ) =
      ((h : ℚ) * a + d) / (2 * a) * s * (s + 1) +
        ((h : ℚ) * a - d) / (2 * a) * (a - s) * (a - s - 1) - ((a : ℚ) - 1) / 2 := by
  have ha := ha_pos_of_lt_mul hgt
  have hs_lt : s < a := hs ▸ s_lt_a_of_lt_mul hgt
  have hsum1 := sum_Ico_aperyMin_pow_neg_one_one had hgt hs (p := 1) le_rfl
  simp only [pow_one] at hsum1
  rw [numericalGenus_eq_sum_Ico_aperyMin (isNumericalSemigroup_closure_three_sym had)
    (subset_closure (Set.mem_insert a _)) ha, hsum1,
    sum_range_id_rat (s + 1), sum_Ico_id_rat (by omega : 0 < a - s)]
  push_cast [le_of_lt hs_lt]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp [ha0]; ring

/-- Sylvester sum (`gapPowerSum 1`) of `closure ({a, h * a - d, h * a + d} : Set ℕ)` under
`a.Coprime d` and `d < h * a`, with `s = (h * a - d) / (2 * h)`. -/
theorem gapPowerSum_one_closure_shifted_neg_one_one {a h d s : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) :
    ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).gapPowerSum 1 : ℚ) =
      (((h : ℚ) * a + d) ^ 2 * (2 * s + 1) / (12 * a) - ((h : ℚ) * a + d) / 4) * s * (s + 1) +
        (((h : ℚ) * a - d) ^ 2 * (2 * a - 2 * s - 1) / (12 * a) - ((h : ℚ) * a - d) / 4) *
          (a - s) * (a - s - 1) + ((a : ℚ) ^ 2 - 1) / 12 := by
  have ha := ha_pos_of_lt_mul hgt
  have hs_lt : s < a := hs ▸ s_lt_a_of_lt_mul hgt
  have hsum1 := sum_Ico_aperyMin_pow_neg_one_one had hgt hs (p := 1) le_rfl
  simp only [pow_one] at hsum1
  have hsum2 := sum_Ico_aperyMin_pow_neg_one_one had hgt hs (p := 2) (by decide)
  rw [gapPowerSum_one_eq_sum_Ico_aperyMin (isNumericalSemigroup_closure_three_sym had)
    (subset_closure (Set.mem_insert a _)) ha, hsum1, hsum2,
    sum_range_id_rat (s + 1), sum_range_sq_rat (s + 1),
    sum_Ico_id_rat (by omega : 0 < a - s), sum_Ico_sq_rat (by omega : 0 < a - s)]
  push_cast [le_of_lt hs_lt]
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  field_simp [ha0]; ring

/-- Arbitrary-order Sylvester power sum (`gapPowerSum μ`, for all `μ : ℕ`) of
`closure ({a, h * a - d, h * a + d} : Set ℕ)` under `a.Coprime d` and `d < h * a`, with
`s = (h * a - d) / (2 * h)`. -/
theorem gapPowerSum_closure_shifted_neg_one_one {a h d s : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) (μ : ℕ) :
    ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).gapPowerSum μ : ℚ) =
      ((μ + 1 : ℚ)⁻¹) * ∑ κ ∈ Finset.range (μ + 1),
        (((μ + 1).choose κ : ℚ) * bernoulli κ * (a : ℚ) ^ ((κ : ℤ) - 1) *
          (((h : ℚ) * a + d) ^ (μ + 1 - κ) * ∑ r ∈ Finset.range (s + 1), (r : ℚ) ^ (μ + 1 - κ) +
            ((h : ℚ) * a - d) ^ (μ + 1 - κ) *
              ∑ r ∈ Finset.Ico 1 (a - s), (r : ℚ) ^ (μ + 1 - κ))) +
        bernoulli (μ + 1) / (μ + 1 : ℚ) * ((a : ℚ) ^ (μ + 1) - 1) := by
  have ha := ha_pos_of_lt_mul hgt
  rw [gapPowerSum_eq_sum_bernoulli_aperyMin (isNumericalSemigroup_closure_three_sym had)
    (subset_closure (Set.mem_insert a _)) ha μ]
  congr 2
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  have hp : 1 ≤ μ + 1 - κ := by have hlt := Finset.mem_range.mp hκ; omega
  rw [sum_Ico_aperyMin_pow_neg_one_one had hgt hs hp]

/-- Rational-function formula in `RatFunc K` for the Apéry polynomial `S.aperyPolynomial K a`
of `S = closure ({a, h * a - d, h * a + d} : Set ℕ)` over any field `K` under `a.Coprime d`
and `d < h * a`, with `s = (h * a - d) / (2 * h)`. -/
theorem aperyPolynomial_closure_shifted_neg_one_one {K : Type*} [Field K] {a h d s : ℕ}
    (had : a.Coprime d) (hgt : d < h * a) (hs : s = (h * a - d) / (2 * h)) :
    algebraMap K[X] (RatFunc K)
        ((AddSubmonoid.closure ({a, h * a - d, h * a + d} : Set ℕ)).aperyPolynomial K a) =
      (1 - RatFunc.X ^ ((h * a + d) * (s + 1))) / (1 - RatFunc.X ^ (h * a + d)) +
        RatFunc.X ^ (h * a - d) * (1 - RatFunc.X ^ ((h * a - d) * (a - s - 1))) /
          (1 - RatFunc.X ^ (h * a - d)) := by
  have ha := ha_pos_of_lt_mul hgt
  have hs_lt : s < a := hs ▸ s_lt_a_of_lt_mul hgt
  rw [aperyPolynomial_eq_sum_range K (isNumericalSemigroup_closure_three_sym had)
    (subset_closure (Set.mem_insert a _)) ha, ← sum_aperyMin_mul _ ha had, map_sum]
  rw [← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (s + 1)) (by omega : s + 1 ≤ a),
    Nat.Ico_zero_eq_range]
  have hleft :
      ∑ r ∈ Finset.range (s + 1), algebraMap K[X] (RatFunc K)
          (Polynomial.X ^ ((AddSubmonoid.closure ({a, h * a - d, h * a +
            d} : Set ℕ)).aperyMin a (d * r))) =
        ∑ r ∈ Finset.range (s + 1), (RatFunc.X ^ (h * a + d) : RatFunc K) ^ r :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      rw [aperyMin_closure_shifted_neg_one_one_of_le had hgt (by omega) (by omega), map_pow,
        RatFunc.algebraMap_X, ← pow_mul]
  have hright :
      ∑ r ∈ Finset.Ico (s + 1) a, algebraMap K[X] (RatFunc K)
          (Polynomial.X ^ ((AddSubmonoid.closure ({a, h * a - d, h * a +
            d} : Set ℕ)).aperyMin a (d * r))) =
        RatFunc.X ^ (h * a - d) *
          ∑ j ∈ Finset.range (a - s - 1), (RatFunc.X ^ (h * a - d) : RatFunc K) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ a - r - 1) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
    · intro r₁ hr₁ r₂ hr₂ heq; rw [Finset.mem_Ico] at hr₁ hr₂; omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨a - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      rw [Finset.mem_Ico] at hr
      rw [aperyMin_closure_shifted_neg_one_one_of_lt had hgt hr.2 (by omega), map_pow,
        RatFunc.algebraMap_X, ← pow_mul, ← pow_add]
      congr 1; nth_rw 1 [show a - r = (a - r - 1) + 1 by omega]; ring
  have hpos1 : 0 < h * a + d := Nat.lt_of_le_of_lt (Nat.zero_le _) (by omega : d < h * a + d)
  rw [hleft, hright, sum_range_ratFunc_X_pow K hpos1 (s + 1),
    sum_range_ratFunc_X_pow K (Nat.sub_pos_of_lt hgt) (a - s - 1)]
  ring

end ThreeVarSymmetric

section Witnesses

/-- Positive witness on `closure ({5, 6, 8} : Set ℕ)` (`a = 5, h = 1, d = 1, j = 3, k = 2, t = 1`)
and `optRepCount_one_j`: greedy minimum `optRepCount ![1, 3] 4 = 2`, Apéry minimum
`aperyMin 5 4 = 14`, `numericalFrobenius = 9`, `numericalGenus = 6`, and `gapPowerSum 1 = 26`. -/
theorem shifted_one_j_witness :
    optRepCount ![1, 3] 4 = 2 ∧
      (AddSubmonoid.closure ({5, 6, 8} : Set ℕ)).aperyMin 5 4 = 14 ∧
      (AddSubmonoid.closure ({5, 6, 8} : Set ℕ)).numericalFrobenius = 9 ∧
      (AddSubmonoid.closure ({5, 6, 8} : Set ℕ)).numericalGenus = 6 ∧
      (AddSubmonoid.closure ({5, 6, 8} : Set ℕ)).gapPowerSum 1 = 26 := by
  refine ⟨by rw [optRepCount_one_j (by decide)], ?_, ?_, ?_, ?_⟩
  · simpa using aperyMin_closure_shifted_one_j (a := 5) (h := 1) (d := 1) (j := 3) (k := 2)
      (t := 1) (r := 4) (by decide) (by decide) rfl (by decide) (by decide) (by decide)
  · have h := numericalFrobenius_closure_add_one_add_of_dvd (a := 5) (j := 3) (by decide)
      (by decide) (by decide)
    norm_num at h; exact h
  · have h := numericalGenus_closure_shifted_one_j (a := 5) (h := 1) (d := 1) (j := 3) (k := 2)
      (t := 1) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    norm_num at h; exact Nat.cast_injective h
  · have h := gapPowerSum_one_closure_shifted_one_j (a := 5) (h := 1) (d := 1) (j := 3) (k := 2)
      (t := 1) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    norm_num at h; exact Nat.cast_injective h

/-- Positive witness for the `2 ≤ t` (`¬ j ∣ a + 1`) case on `closure ({7, 8, 10} : Set ℕ)`
(`a = 7, j = 3`) and Hujter's formula on `closure ({9, 10, 12} : Set ℕ)` (`a = 3`). -/
theorem roberts_hujter_witness :
    (AddSubmonoid.closure ({7, 8, 10} : Set ℕ)).numericalFrobenius = 19 ∧
      (AddSubmonoid.closure ({9, 10, 12} : Set ℕ)).numericalFrobenius = 35 := by
  refine ⟨?_, ?_⟩
  · have h := numericalFrobenius_closure_add_one_add_of_not_dvd (a := 7) (j := 3) (by decide)
      (by decide) (by decide) (by decide)
    norm_num at h; exact h
  · have h := numericalFrobenius_closure_sq_add_one_add (a := 3) (by decide)
    norm_num at h; exact h

/-- Positive witness on `closure ({6, 7, 9} : Set ℕ)` (`a = 3, s = 2`) and `RatFunc ℚ`
Apéry polynomial identities on `closure {5, 6, 8}` and `closure {4, 3, 5}`. -/
theorem aperyPolynomial_shifted_witness :
    (AddSubmonoid.closure ({6, 7, 9} : Set ℕ)).numericalFrobenius = 17 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({5, 6, 8} : Set ℕ)).aperyPolynomial ℚ 5) =
        1 + RatFunc.X ^ 6 + RatFunc.X ^ 8 + RatFunc.X ^ 12 + RatFunc.X ^ 14 ∧
      algebraMap ℚ[X] (RatFunc ℚ) ((AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).aperyPolynomial ℚ 4) =
        1 + RatFunc.X ^ 3 + RatFunc.X ^ 5 + RatFunc.X ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := numericalFrobenius_closure_mul_add_one_add (a := 3) (s := 2) (by decide) (by decide)
    norm_num at h; exact h
  · have h := aperyPolynomial_closure_shifted_one_j (K := ℚ) (a := 5) (h := 1) (d := 1) (j := 3)
      (k := 2) (t := 1) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    norm_num at h; rw [h]
    field_simp [one_sub_ratFunc_X_pow_ne_zero ℚ (by decide : 0 < 6),
      one_sub_ratFunc_X_pow_ne_zero ℚ (by decide : 0 < 8)]
    ring
  · have h := aperyPolynomial_closure_shifted_neg_one_one (K := ℚ) (a := 4) (h := 1) (d := 1)
      (s := 1) (by decide) (by decide) rfl
    norm_num at h; rw [h]
    field_simp [one_sub_ratFunc_X_pow_ne_zero ℚ (by decide : 0 < 5),
      one_sub_ratFunc_X_pow_ne_zero ℚ (by decide : 0 < 3)]
    ring

/-- Positive witness on `closure ({4, 3, 5} : Set ℕ)` (`a = 4, h = 1, d = 1, s = 1`): signed
minimum `optIntRepCount ![-1, 1] (-3) = 3`, Apéry minima `aperyMin 4 2 = 6` and
`aperyMin 4 3 = 3`, `numericalFrobenius = 2`, `numericalGenus = 2`, `gapPowerSum 1 = 3`, and
`gapPowerSum 2 = 5`. -/
theorem shifted_neg_one_one_witness :
    optIntRepCount ![-1, 1] (-3) = 3 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).aperyMin 4 2 = 6 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).aperyMin 4 3 = 3 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).numericalFrobenius = 2 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).numericalGenus = 2 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).gapPowerSum 1 = 3 ∧
      (AddSubmonoid.closure ({4, 3, 5} : Set ℕ)).gapPowerSum 2 = 5 := by
  refine ⟨optIntRepCount_neg_one_one (-3), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using aperyMin_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1) (r := 2)
      (by decide) (by decide) (by decide)
  · simpa using aperyMin_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1) (r := 3)
      (by decide) (by decide) (by decide)
  · have h := numericalFrobenius_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1)
      (by decide) (by decide)
    norm_num [show Int.ceil (((1 : ℚ) * 4 - 1) / (2 * 1)) = 2 by
      rw [Int.ceil_eq_iff]; norm_num] at h
    exact h
  · have h := numericalGenus_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1) (s := 1)
      (by decide) (by decide) rfl
    norm_num at h; exact Nat.cast_injective h
  · have h := gapPowerSum_one_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1) (s := 1)
      (by decide) (by decide) rfl
    norm_num at h; exact Nat.cast_injective h
  · have h := gapPowerSum_closure_shifted_neg_one_one (a := 4) (h := 1) (d := 1) (s := 1)
      (by decide) (by decide) rfl 2
    have hb3 : bernoulli 3 = 0 := by
      rw [bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, hb3, Finset.sum_Ico_succ_top] at h
    exact Nat.cast_injective h

end Witnesses

end Papers.arxiv_2303_07149
