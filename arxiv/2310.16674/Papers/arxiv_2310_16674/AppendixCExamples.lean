module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Quesne, "Connecting exceptional
   orthogonal polynomials of different kind", arXiv:2310.16674,
   https://arxiv.org/abs/2310.16674, DOI: https://doi.org/10.1063/5.0186779. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16674.ExceptionalLaguerreTypeIII
public import Papers.arxiv_2310_16674.HermiteConfluenceLimits
public import Papers.arxiv_2310_16674.JacobiLaguerreLimits

/-!
# Appendix C Reductions, Explicit Cubics, and Non-Vacuity (`arxiv-2310.16674`)

Formalizes Appendix C of `arXiv:2310.16674` (`main.tex`,
lines 901--996): codimension-`0` classical reductions (including the Eq. (C.3) sign-typo
counterexample and sharp repair), all seven explicit degree-`3` exceptional orthogonal polynomials,
five concrete limit specializations, and a positive-codimension joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2310_16674.xHermiteIII_zero_codim`, `xLaguerreI_zero_codim`,
  `xLaguerreII_zero_codim`, `xLaguerreII_zero_codim_pole_disproof`, `xLaguerreIII_zero_codim`,
  `xJacobiI_zero_codim`, `xJacobiI_zero_codim_pole_disproof`, `xJacobiII_zero_codim`,
  `xJacobiII_zero_codim_pole_disproof`, `erratum_xJacobiIII_zero_codim_disproof`,
  `xJacobiIII_zero_codim`, `xJacobiIII_zero_codim_pole_degeneracy`
* `Papers.arxiv_2310_16674.xHermiteIII_two_three`, `xHermiteIIIReal_one_three`,
  `xLaguerreI_one_two`, `xLaguerreII_one_two`, `xLaguerreII_one_two_pole_disproof`,
  `xLaguerreIII_two_three`, `xJacobiI_one_two`, `xJacobiI_one_two_pole_disproof`,
  `xJacobiII_one_two`, `xJacobiII_one_two_pole_disproof`, `xJacobiIII_two_three`,
  `xJacobiIII_two_three_pole_disproof`
* `Papers.arxiv_2310_16674.tendsto_xJacobiI_one_two_example`,
  `tendsto_xJacobiII_one_two_example`, `tendsto_xJacobiIII_two_three_example`,
  `tendsto_xJacobiIII_two_three_hermite_example`, `tendsto_xLaguerreIII_two_three_hermite_example`,
  `intended_domain_joint_nonvacuity_witness`

## Source correspondence

* `main.tex`, Appendix C (`\label{eq:C1}`--`\label{eq:C3}`,
  lines 901--996).

## Formalization Notes

* `erratum_xJacobiIII_zero_codim_disproof` refutes the printed `\beta + 1` sign typo in Eq. (C.3)
  (line 920) and `xJacobiIII_zero_codim` proves the repaired `\beta - 1` identity.
* Removable-factor pole disproofs witness isolated parameter poles in Appendix C.
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Papers.arxiv_2310_16674

section Helpers

private lemma ringChoose_two_eq {K : Type*} [Field K] [CharZero K] (a : K) :
    Ring.choose a 2 = a * (a - 1) / 2 := by
  have h := Ring.choose_smul_choose a (show 1 ≤ 2 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Ring.choose_one_right] at h
  field_simp [two_ne_zero]; push_cast at h; linear_combination h

private lemma monicJacobi_two {K : Type*} [Field K] [CharZero K] {α β : K}
    (h3 : α + β + 3 ≠ 0) (h4 : α + β + 4 ≠ 0) :
    monicJacobi K α β 2 =
      X ^ 2 + C (2 * (α - β) / (α + β + 4)) * X +
        C (((α - β) ^ 2 - (α + β + 4)) / ((α + β + 3) * (α + β + 4))) := by
  rw [monicJacobi_def, jacobiPoly_eq_sum_sub_one, sum_range_succ, sum_range_succ, range_one,
    sum_singleton]
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by rfl,
    Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one, Ring.choose_zero_right,
    Ring.choose_one_right, one_mul]
  rw [show α + β + 2 * (2 : K) = α + β + 4 by ring,
    show (2 : K) + α + β + 2 = α + β + 4 by ring, show (2 : K) + α + β + 1 = α + β + 3 by ring,
    ringChoose_two_eq (α + 2), ringChoose_two_eq (α + β + 4),
    show α + 2 - 1 = α + 1 by ring, show α + β + 4 - 1 = α + β + 3 by ring]
  have hquad (a b c d t : K) :
      C a * (C b + C c * (C t * (X - 1)) + C d * (C t * (X - 1)) ^ 2) =
        C (a * d * t ^ 2) * X ^ 2 + C (a * (c * t - 2 * d * t ^ 2)) * X +
          C (a * (b - c * t + d * t ^ 2)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [hquad]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hc2 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2 = 1 := by field_simp [h3, h4, h2]
  have hc1 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + 2) * (α + β + 3) * (2 : K)⁻¹ -
        2 * ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2) =
      2 * (α - β) / (α + β + 4) := by field_simp [h3, h4, h2]; ring
  have hc0 : (2 : K) ^ 2 * ((α + β + 4) * (α + β + 3) / 2)⁻¹ *
      ((α + 2) * (α + 1) / 2 - (α + 2) * (α + β + 3) * (2 : K)⁻¹ +
        ((α + β + 4) * (α + β + 3) / 2) * (2 : K)⁻¹ ^ 2) =
      ((α - β) ^ 2 - (α + β + 4)) / ((α + β + 3) * (α + β + 4)) := by
    field_simp [h3, h4, h2]; ring
  rw [hc2, hc1, hc0, map_one, one_mul]

end Helpers


/-! ### Section 5: Appendix C — Codimension-`0` Reductions and Eq. (C.3) Erratum -/

section CodimensionZero

/-- At codimension `m = 0`, `xHermiteIII 0 n` reduces unconditionally to `monicHermite ℂ n`. -/
theorem xHermiteIII_zero_codim (n : ℕ) :
    xHermiteIII 0 n = monicHermite ℂ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [xHermiteIII_of_ge hn]; simp

/-- At codimension `m = 0`, `xLaguerreI K α 0 n` reduces unconditionally to
`monicLaguerre K (α + 1) n`. -/
theorem xLaguerreI_zero_codim (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    xLaguerreI K α 0 n = monicLaguerre K (α + 1) n := by
  rw [xLaguerreI_def]; simp only [pow_zero, map_one, one_mul, monicLaguerre_zero, one_comp]
  have hA4 := monicLaguerre_sub_one_eq_add K (α + 1) n
  rw [add_sub_cancel_right] at hA4; linear_combination hA4

/-- Away from the removable denominator pole `α + n = 0`, `xLaguerreII K α 0 n` reduces to
`monicLaguerre K (α - 1) n`. -/
theorem xLaguerreII_zero_codim {K : Type*} [Field K] [CharZero K] {α : K} {n : ℕ}
    (hden : α + (n : K) ≠ 0) :
    xLaguerreII K α 0 n = monicLaguerre K (α - 1) n := by
  rw [xLaguerreII_def]
  simp only [Nat.cast_zero, sub_zero, zero_sub, map_neg, monicLaguerre_zero, mul_one, neg_mul,
    sub_neg_eq_add]
  rcases n with _ | k
  · simp only [Nat.cast_zero, add_zero, map_zero, zero_mul, zero_add, monicLaguerre_zero, mul_one,
      ← map_mul, inv_mul_cancel₀ (by simpa using hden), map_one]
  · rw [Nat.add_sub_cancel, mul_assoc (C ((k + 1 : ℕ) : K)), X_mul_monicLaguerre_add_one K α k]
    have hA4 := monicLaguerre_sub_one_eq_add K α (k + 1)
    rw [Nat.add_sub_cancel] at hA4
    have hnum : C ((k + 1 : ℕ) : K) *
          (C ((k : K) + α + 1) * monicLaguerre K α k + monicLaguerre K α (k + 1)) +
        C α * monicLaguerre K α (k + 1) =
        C (α + ((k + 1 : ℕ) : K)) * monicLaguerre K (α - 1) (k + 1) := by
      rw [hA4, show C ((k : K) + α + 1) = C (α + ((k + 1 : ℕ) : K)) by congr 1; push_cast; ring]
      simp only [map_add, Nat.cast_add, Nat.cast_one]; ring
    rw [hnum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hden, map_one, one_mul]

/-- Pole disproof for `xLaguerreII_zero_codim`: at `n = 0, α = 0`, `α + n = 0` annihilates
`xLaguerreII K 0 0 0 = 0` while `monicLaguerre K (0 - 1) 0 = 1 ≠ 0`. -/
theorem xLaguerreII_zero_codim_pole_disproof (K : Type*) [Field K] [CharZero K] :
    (0 : K) + ((0 : ℕ) : K) = 0 ∧ xLaguerreII K 0 0 0 ≠ monicLaguerre K (0 - 1) 0 := by
  refine ⟨by simp, ?_⟩; rw [xLaguerreII_def]; simp

/-- At codimension `m = 0`, `xLaguerreIII K α 0 n` reduces unconditionally to
`monicLaguerre K (α - 1) n`. -/
theorem xLaguerreIII_zero_codim (K : Type*) [Field K] [CharZero K] (α : K) (n : ℕ) :
    xLaguerreIII K α 0 n = monicLaguerre K (α - 1) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [xLaguerreIII_of_ge K α hn]; simp

/-- Away from the denominator pole `α + n = 0` and the Jacobi degree-reduction locus
`Ring.choose (α + β + 2n) n = 0`, `xJacobiII K α β 0 n` reduces to
`monicJacobi K (α - 1) (β + 1) n`. -/
theorem xJacobiII_zero_codim {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (hden : α + (n : K) ≠ 0) (hch : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    xJacobiII K α β 0 n = monicJacobi K (α - 1) (β + 1) n := by
  have hch' : Ring.choose (2 * (n : K) - (-α - 1) + (β + 1) - 2) n ≠ 0 := by
    convert hch using 2; ring
  have hid := monicJacobi_mixed_param_shift (α := -α - 1) (β := β + 1) (m := n) hch'
  rw [show -α - 1 + 1 = -α by ring, show -(-α - 1) - 1 = α by ring,
    show β + 1 - 1 = β by ring, show -(-α - 1) = α + 1 by ring,
    show α + 1 - 2 = α - 1 by ring] at hid
  rw [xJacobiII_def]
  simp only [Nat.cast_zero, zero_sub, monicJacobi_zero, one_mul, map_zero, zero_mul, sub_zero]
  have hnum : C (n : K) * (1 - X) * monicJacobi K (α + 1) (β + 1) (n - 1) -
        C α * monicJacobi K α β n =
      C (-(α + (n : K))) * monicJacobi K (α - 1) (β + 1) n := by
    rw [show C (-α - (n : K)) = C (-(α + (n : K))) by congr 1; ring, map_neg] at hid
    linear_combination hid
  rw [show -(n : K) - α = -(α + (n : K)) by ring, hnum, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (neg_ne_zero.mpr hden), map_one, one_mul]

/-- Sharpness of both hypotheses in `xJacobiII_zero_codim`:
at `n = 0, α = 0, β = 0` (`α + n = 0`, `Ring.choose ≠ 0`), `xJacobiII = 0 ≠ 1`; and at
`n = 1, α = 0, β = -2` (`α + n ≠ 0`, `Ring.choose = 0`), `xJacobiII = 1 - X ≠ 0`. -/
theorem xJacobiII_zero_codim_pole_disproof (K : Type*) [Field K] [CharZero K] :
    ((0 : K) + ((0 : ℕ) : K) = 0 ∧ Ring.choose ((0 : K) + 0 + 2 * ((0 : ℕ) : K)) 0 ≠ 0 ∧
      xJacobiII K 0 0 0 0 ≠ monicJacobi K (0 - 1) (0 + 1) 0) ∧
    ((0 : K) + ((1 : ℕ) : K) ≠ 0 ∧ Ring.choose ((0 : K) + (-2) + 2 * ((1 : ℕ) : K)) 1 = 0 ∧
      xJacobiII K 0 (-2) 0 1 ≠ monicJacobi K (0 - 1) (-2 + 1) 1) := by
  refine ⟨⟨by simp, by simp, by rw [xJacobiII_def]; simp⟩,
    ⟨by norm_num, by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩⟩
  have hz : Ring.choose (((0 : K) - 1) + (-2 + 1) + 2 * ((1 : ℕ) : K)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  rw [monicJacobi_eq_zero_of_choose_eq_zero hz, xJacobiII_def]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, monicJacobi_zero, map_zero, zero_mul,
    sub_zero, one_mul, mul_one]
  intro heq; have hev := congrArg (eval (0 : K)) heq; simp at hev

/-- Away from the denominator pole `β + n = 0` and the Jacobi degree-reduction locus
`Ring.choose (α + β + 2n) n = 0`, `xJacobiI K α β 0 n` reduces to
`monicJacobi K (α + 1) (β - 1) n`. -/
theorem xJacobiI_zero_codim {K : Type*} [Field K] [CharZero K] {α β : K} {n : ℕ}
    (hden : β + (n : K) ≠ 0) (hch : Ring.choose (α + β + 2 * (n : K)) n ≠ 0) :
    xJacobiI K α β 0 n = monicJacobi K (α + 1) (β - 1) n := by
  have hch' : Ring.choose (β + α + 2 * (n : K)) n ≠ 0 := by convert hch using 2; ring
  have hII := congrArg (fun p : K[X] ↦ C ((-1 : K) ^ n) * p.comp (-X))
    (xJacobiII_zero_codim (α := β) (β := α) (n := n) hden hch')
  rw [xJacobiII_eq_comp_neg_xJacobiI, add_zero, mul_comp, C_comp, comp_assoc, neg_comp, X_comp,
    neg_neg, comp_X, ← mul_assoc, ← map_mul,
    show (-1 : K) ^ n * (-1 : K) ^ n = 1 by rw [← mul_pow, neg_one_mul, neg_neg, one_pow],
    map_one, one_mul, monicJacobi_comp_neg_X] at hII
  rw [hII, show (-1 : K[X]) ^ n = C ((-1 : K) ^ n) by simp, ← mul_assoc, ← map_mul,
    show (-1 : K) ^ n * (-1 : K) ^ n = 1 by rw [← mul_pow, neg_one_mul, neg_neg, one_pow],
    map_one, one_mul]

/-- Sharpness of both hypotheses in `xJacobiI_zero_codim`:
at `n = 0, α = 0, β = 0` (`β + n = 0`, `Ring.choose ≠ 0`), `xJacobiI = 0 ≠ 1`; and at
`n = 1, α = -2, β = 0` (`β + n ≠ 0`, `Ring.choose = 0`), `xJacobiI = 1 + X ≠ 0`. -/
theorem xJacobiI_zero_codim_pole_disproof (K : Type*) [Field K] [CharZero K] :
    ((0 : K) + ((0 : ℕ) : K) = 0 ∧ Ring.choose ((0 : K) + 0 + 2 * ((0 : ℕ) : K)) 0 ≠ 0 ∧
      xJacobiI K 0 0 0 0 ≠ monicJacobi K (0 + 1) (0 - 1) 0) ∧
    ((0 : K) + ((1 : ℕ) : K) ≠ 0 ∧ Ring.choose ((-2 : K) + 0 + 2 * ((1 : ℕ) : K)) 1 = 0 ∧
      xJacobiI K (-2) 0 0 1 ≠ monicJacobi K (-2 + 1) (0 - 1) 1) := by
  refine ⟨⟨by simp, by simp, by rw [xJacobiI_def]; simp⟩,
    ⟨by norm_num, by rw [Ring.choose_one_right]; push_cast; ring, ?_⟩⟩
  have hz : Ring.choose (((-2 : K) + 1) + (0 - 1) + 2 * ((1 : ℕ) : K)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  rw [monicJacobi_eq_zero_of_choose_eq_zero hz, xJacobiI_def]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.sub_self, add_zero, sub_zero, map_one,
    monicJacobi_zero, map_zero, zero_mul, one_mul, mul_one]
  intro heq; have hev := congrArg (eval (0 : K)) heq; simp at hev

/-- Disproof of the literal `β + 1` sign typo in `\widehat{P}_n^{(\mathrm{III}, 0)}` at
non-degenerate positive parameters `α = 2, β = 3, n = 1`: all positivity and Jacobi
non-degeneracy conditions hold, while `xJacobiIII ℚ 2 3 0 1 = X - 1/5` differs from
`monicJacobi ℚ (2 - 1) (3 + 1) 1 = X - 3/7` (with constant terms `-1/5 ≠ -3/7` over `ℝ`). -/
theorem erratum_xJacobiIII_zero_codim_disproof :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 ∧ Ring.choose ((2 : ℚ) + 3 + 2 * ((1 : ℕ) : ℚ)) 1 ≠ 0 ∧
      Ring.choose (((2 : ℚ) - 1) + (3 + 1) + 2 * ((1 : ℕ) : ℚ)) 1 ≠ 0 ∧
      Ring.choose (((2 : ℚ) - 1) + (3 - 1) + 2 * ((1 : ℕ) : ℚ)) 1 ≠ 0 ∧
      xJacobiIII ℚ 2 3 0 1 ≠ monicJacobi ℚ (2 - 1) (3 + 1) 1 ∧
      (xJacobiIII ℝ 2 3 0 1).eval 0 ≠ (monicJacobi ℝ (2 - 1) (3 + 1) 1).eval 0 := by
  refine ⟨by norm_num, by norm_num, by rw [Ring.choose_one_right]; norm_num,
    by rw [Ring.choose_one_right]; norm_num, by rw [Ring.choose_one_right]; norm_num, ?_, ?_⟩
  · intro heq; have hev := congrArg (eval (0 : ℚ)) heq
    rw [xJacobiIII_of_ge ℚ 2 3 (by omega), monicJacobi_zero,
      monicJacobi_one (by norm_num), monicJacobi_one (by norm_num)] at hev
    simp only [Nat.sub_zero, Nat.cast_one, Nat.cast_zero, eval_mul, eval_add, eval_C, eval_X,
      eval_one] at hev; norm_num at hev
  · rw [xJacobiIII_of_ge ℝ 2 3 (by omega), monicJacobi_zero,
      monicJacobi_one (by norm_num), monicJacobi_one (by norm_num)]
    simp only [Nat.sub_zero, Nat.cast_one, Nat.cast_zero, eval_mul, eval_add, eval_C, eval_X,
      eval_one]; norm_num

/-- Repaired codimension-`0` identity for type-III $X_m$-Jacobi polynomials: for all `α, β : K`
and `n : ℕ`, `xJacobiIII K α β 0 n = monicJacobi K (α - 1) (β - 1) n` (with `+1` corrected to
`-1` in the second Jacobi parameter). -/
theorem xJacobiIII_zero_codim (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    xJacobiIII K α β 0 n = monicJacobi K (α - 1) (β - 1) n := by
  rcases n with _ | k
  · simp
  · rw [xJacobiIII_of_ge K α β (by omega : 0 + 1 ≤ k + 1)]
    simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero, monicJacobi_zero, mul_one,
      map_zero, zero_mul, add_zero]
    by_cases hden : α + β + ((k + 1 : ℕ) : K) - 1 = 0
    · have hch0 : Ring.choose ((α - 1) + (β - 1) + 2 * ((k + 1 : ℕ) : K)) (k + 1) = 0 := by
        have harg : (α - 1) + (β - 1) + 2 * ((k + 1 : ℕ) : K) = (k : K) := by
          push_cast at hden ⊢; linear_combination hden
        rw [harg, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero]
      rw [hden, inv_zero, map_zero, zero_mul, monicJacobi_eq_zero_of_choose_eq_zero hch0]
    · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hden, map_one, one_mul]

/-- Pole degeneracy witness for `xJacobiIII` at codimension `m = 0`: at `n = 1, α = 0, β = 0`,
`α + β + n - 1 = 0` causes both `xJacobiIII K 0 0 0 1` and `monicJacobi K (-1) (-1) 1` to collapse
to `0` rather than a monic degree-`1` polynomial. -/
theorem xJacobiIII_zero_codim_pole_degeneracy (K : Type*) [Field K] [CharZero K] :
    (0 : K) + 0 + ((1 : ℕ) : K) - 1 = 0 ∧ xJacobiIII K 0 0 0 1 = 0 ∧
      monicJacobi K (0 - 1) (0 - 1) 1 = 0 ∧ ¬ (xJacobiIII K 0 0 0 1).Monic := by
  have hx : xJacobiIII K 0 0 0 1 = 0 := by rw [xJacobiIII_of_ge K 0 0 (by omega)]; simp
  exact ⟨by norm_num, hx, by rw [← xJacobiIII_zero_codim K 0 0 1, hx], by rw [hx]; simp⟩

end CodimensionZero

/-! ### Section 6: Explicit Degree-`3` Polynomials, Concrete Limits, and Joint Non-Vacuity -/

section ExplicitCubicsAndExamples

/-- Explicit cubic formula for `xHermiteIII 2 3`: `X ^ 3 + (3 / 2) X`. -/
theorem xHermiteIII_two_three :
    xHermiteIII 2 3 = X ^ 3 + C (3 / 2 : ℂ) * X := by
  rw [xHermiteIII_of_ge (by omega), show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self, monicHermite_two,
    monicHermite_one, monicHermite_zero]
  simp only [sub_comp, pow_comp, X_comp, C_comp, mul_one]
  have hI2 : (C Complex.I * X : ℂ[X]) ^ 2 = -X ^ 2 := by
    have hII : (C Complex.I * C Complex.I : ℂ[X]) = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination X ^ 2 * hII
  have hIc : C (Complex.I * (((2 : ℕ) : ℂ) / 2)) * (C Complex.I * X) = -X := by
    rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, mul_one, ← mul_assoc, ← map_mul,
      Complex.I_mul_I, map_neg, map_one, neg_one_mul]
  rw [hI2, Complex.I_sq, hIc, map_neg, map_one,
    show C (3 / 2 : ℂ) = C (1 / 2 : ℂ) + 1 by rw [← map_one C, ← map_add]; norm_num]; ring

/-- Real-model explicit cubic formula for `xHermiteIIIReal 1 3`: `X ^ 3 + (3 / 2) X`. -/
theorem xHermiteIIIReal_one_three :
    xHermiteIIIReal 1 3 = X ^ 3 + C (3 / 2 : ℝ) * X := by
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [xHermiteIIIReal_map, show 2 * 1 = 2 by rfl, xHermiteIII_two_three]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, map_div₀, map_ofNat]

/-- Explicit cubic formula for `xLaguerreI K α 1 2`:
`X ^ 3 - (α + 4) X ^ 2 - (α + 1)(α + 4) X + (α + 1)(α + 2)(α + 4)`. -/
theorem xLaguerreI_one_two (K : Type*) [Field K] [CharZero K] (α : K) :
    xLaguerreI K α 1 2 = X ^ 3 - C (α + 4) * X ^ 2 - C ((α + 1) * (α + 4)) * X +
      C ((α + 1) * (α + 2) * (α + 4)) := by
  rw [xLaguerreI_def, show (2 : ℕ) - 1 = 1 by rfl, pow_one, monicLaguerre_one, monicLaguerre_two,
    monicLaguerre_one]
  simp only [sub_comp, X_comp, C_comp]
  simp only [Nat.cast_ofNat, map_neg, map_add, map_mul, map_ofNat, map_one]; ring

/-- Explicit cubic formula for `xLaguerreII K α 1 2` away from `α + 1 = 0`:
`X ^ 3 - (α + 2) X ^ 2 - (α - 1)(α + 2) X + (α - 1) α (α + 2)`. -/
theorem xLaguerreII_one_two {K : Type*} [Field K] [CharZero K] {α : K} (hα : α + 1 ≠ 0) :
    xLaguerreII K α 1 2 = X ^ 3 - C (α + 2) * X ^ 2 - C ((α - 1) * (α + 2)) * X +
      C ((α - 1) * α * (α + 2)) := by
  rw [xLaguerreII_def, show (2 : ℕ) - 1 = 1 by rfl, monicLaguerre_one, monicLaguerre_one,
    monicLaguerre_one, monicLaguerre_two,
    show α + ((2 : ℕ) : K) - ((1 : ℕ) : K) = α + 1 by push_cast; ring]
  have hnum : C ((2 : ℕ) : K) * X * (X - C (-α + 1)) * (X - C (α + 1 + 1)) -
        C (((1 : ℕ) : K) - α) * (X - C (-α - 1 + 1)) *
          (X ^ 2 - C (2 * α + 4) * X + C ((α + 1) * (α + 2))) =
      C (α + 1) * (X ^ 3 - C (α + 2) * X ^ 2 - C ((α - 1) * (α + 2)) * X +
        C ((α - 1) * α * (α + 2))) := by
    simp only [Nat.cast_ofNat, Nat.cast_one, map_add, map_sub, map_mul, map_neg, map_ofNat,
      map_one]; ring
  rw [hnum, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul]

/-- Pole disproof for `xLaguerreII_one_two` at `α = -1`, where `α + 1 = 0` annihilates
`xLaguerreII K (-1) 1 2 = 0` while the cubic formula is monic of degree `3`. -/
theorem xLaguerreII_one_two_pole_disproof (K : Type*) [Field K] [CharZero K] :
    (-1 : K) + 1 = 0 ∧ xLaguerreII K (-1) 1 2 ≠
      X ^ 3 - C ((-1 : K) + 2) * X ^ 2 - C (((-1 : K) - 1) * (-1 + 2)) * X +
        C (((-1 : K) - 1) * (-1) * (-1 + 2)) := by
  refine ⟨by ring, ?_⟩
  have hz : xLaguerreII K (-1) 1 2 = 0 := by
    rw [xLaguerreII_def, show (-1 : K) + ((2 : ℕ) : K) - ((1 : ℕ) : K) = 0 by norm_num, inv_zero,
      map_zero, zero_mul]
  rw [hz]; intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev
  norm_num at hev

/-- Explicit cubic formula for `xLaguerreIII K α 2 3`:
`X ^ 3 - 3 (α - 2) X ^ 2 + 3 (α - 1)(α - 2) X - α (α - 1)(α - 2)`. -/
theorem xLaguerreIII_two_three (K : Type*) [Field K] [CharZero K] (α : K) :
    xLaguerreIII K α 2 3 = X ^ 3 - C (3 * (α - 2)) * X ^ 2 + C (3 * (α - 1) * (α - 2)) * X -
      C (α * (α - 1) * (α - 2)) := by
  rw [xLaguerreIII_of_ge K α (by omega), show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
    monicLaguerre_two, monicLaguerre_one, monicLaguerre_one, monicLaguerre_zero]
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, C_comp]
  simp only [Nat.cast_ofNat, mul_one, neg_one_sq, map_one, one_mul, map_add, map_sub, map_mul,
    map_neg, map_ofNat]; ring

/-- Explicit cubic formula for `xJacobiI K α β 1 2` away from `β + 1 = 0`, `α - β + 2 = 0`,
`α + β + 3 = 0`, and `α + β + 4 = 0`. -/
theorem xJacobiI_one_two {K : Type*} [Field K] [CharZero K] {α β : K}
    (hβ : β + 1 ≠ 0) (h1 : α - β + 2 ≠ 0) (h3 : α + β + 3 ≠ 0) (h4 : α + β + 4 ≠ 0) :
    xJacobiI K α β 1 2 =
      X ^ 3 +
        C ((2 * (α - β + 2) ^ 2 + (α + β) * (α + β + 6)) /
            ((α + β + 4) * (α - β + 2))) * X ^ 2 +
        C (((α - β + 2) ^ 2 + (α + β) * (2 * α + 2 * β + 9)) /
            ((α + β + 3) * (α + β + 4))) * X +
        C (((α - β + 2) ^ 2 * (α + β + 2) - (α + β) * (α + β + 6)) /
            ((α - β + 2) * (α + β + 3) * (α + β + 4))) := by
  have hm1 : α + (-β) + 2 ≠ 0 := fun hz ↦ h1 (by linear_combination hz)
  have hn1 : (α + 1) + (β + 1) + 2 ≠ 0 := fun hz ↦ h4 (by linear_combination hz)
  rw [xJacobiI_def, show (2 : ℕ) - 1 = 1 by rfl, Nat.sub_self, monicJacobi_zero,
    monicJacobi_one hm1, monicJacobi_one hn1, monicJacobi_two h3 h4,
    show β + ((2 : ℕ) : K) - ((1 : ℕ) : K) = β + 1 by push_cast; ring,
    show α + (-β) + 2 = α - β + 2 by ring, show α - (-β) = α + β by ring,
    show (α + 1) + (β + 1) + 2 = α + β + 4 by ring, show (α + 1) - (β + 1) = α - β by ring]
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]
  set p1 := (α + β) / (α - β + 2)
  set p2 := (α - β) / (α + β + 4)
  set q1 := 2 * (α - β) / (α + β + 4)
  set q0 := ((α - β) ^ 2 - (α + β + 4)) / ((α + β + 3) * (α + β + 4))
  have hlhs : C ((β + 1)⁻¹) *
      ((X + C p1) * (C 2 * (1 + X) * (X + C p2) + C β * (X ^ 2 + C q1 * X + C q0)) -
        C 1 * (1 + X) * (X ^ 2 + C q1 * X + C q0)) =
      C ((β + 1)⁻¹ * (β + 1)) * X ^ 3 +
        C ((β + 1)⁻¹ * (2 * (1 + p2 + p1) + β * (q1 + p1) - (q1 + 1))) * X ^ 2 +
        C ((β + 1)⁻¹ * (2 * (p2 + p1 * (1 + p2)) + β * (q0 + p1 * q1) - (q0 + q1))) * X +
        C ((β + 1)⁻¹ * (2 * p1 * p2 + β * p1 * q0 - q0)) := by
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat]; ring
  have hc2 : (β + 1)⁻¹ * (2 * (1 + p2 + p1) + β * (q1 + p1) - (q1 + 1)) =
      (2 * (α - β + 2) ^ 2 + (α + β) * (α + β + 6)) / ((α + β + 4) * (α - β + 2)) := by
    dsimp [p1, p2, q1]; field_simp [hβ, h1, h4]; ring
  have hc1 : (β + 1)⁻¹ * (2 * (p2 + p1 * (1 + p2)) + β * (q0 + p1 * q1) - (q0 + q1)) =
      ((α - β + 2) ^ 2 + (α + β) * (2 * α + 2 * β + 9)) / ((α + β + 3) * (α + β + 4)) := by
    dsimp [p1, p2, q1, q0]; field_simp [hβ, h1, h3, h4]; ring
  have hc0 : (β + 1)⁻¹ * (2 * p1 * p2 + β * p1 * q0 - q0) =
      ((α - β + 2) ^ 2 * (α + β + 2) - (α + β) * (α + β + 6)) /
        ((α - β + 2) * (α + β + 3) * (α + β + 4)) := by
    dsimp [p1, p2, q0]; field_simp [hβ, h1, h3, h4]; ring
  rw [hlhs, inv_mul_cancel₀ hβ, map_one, one_mul, hc2, hc1, hc0]

/-- Pole disproof for `xJacobiI_one_two`: at `α = 2, β = -1`, all three displayed denominators
`α - β + 2 = 5`, `α + β + 3 = 4`, `α + β + 4 = 5` are nonzero, while `β + 1 = 0` annihilates
`xJacobiI K 2 (-1) 1 2 = 0`. -/
theorem xJacobiI_one_two_pole_disproof (K : Type*) [Field K] [CharZero K] :
    (-1 : K) + 1 = 0 ∧ (2 : K) - (-1) + 2 ≠ 0 ∧ (2 : K) + (-1) + 3 ≠ 0 ∧
      (2 : K) + (-1) + 4 ≠ 0 ∧ xJacobiI K 2 (-1) 1 2 ≠
        X ^ 3 + C ((2 * ((2 : K) - (-1) + 2) ^ 2 + (2 + (-1)) * (2 + (-1) + 6)) /
            ((2 + (-1) + 4) * (2 - (-1) + 2))) * X ^ 2 +
          C ((((2 : K) - (-1) + 2) ^ 2 + (2 + (-1)) * (2 * 2 + 2 * (-1) + 9)) /
            ((2 + (-1) + 3) * (2 + (-1) + 4))) * X +
          C ((((2 : K) - (-1) + 2) ^ 2 * (2 + (-1) + 2) - (2 + (-1)) * (2 + (-1) + 6)) /
            ((2 - (-1) + 2) * (2 + (-1) + 3) * (2 + (-1) + 4))) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, ?_⟩
  have hz : xJacobiI K 2 (-1) 1 2 = 0 := by
    rw [xJacobiI_def, show (-1 : K) + ((2 : ℕ) : K) - ((1 : ℕ) : K) = 0 by norm_num, inv_zero,
      map_zero, zero_mul]
  rw [hz]; intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev; norm_num at hev

/-- Explicit cubic formula for `xJacobiII K α β 1 2` away from `α + 1 = 0`, `α - β - 2 = 0`,
`α + β + 3 = 0`, and `α + β + 4 = 0`. -/
theorem xJacobiII_one_two {K : Type*} [Field K] [CharZero K] {α β : K}
    (hα : α + 1 ≠ 0) (h1 : α - β - 2 ≠ 0) (h3 : α + β + 3 ≠ 0) (h4 : α + β + 4 ≠ 0) :
    xJacobiII K α β 1 2 = X ^ 3 +
      C ((2 * (α - β - 2) ^ 2 + (α + β) * (α + β + 6)) / ((α + β + 4) * (α - β - 2))) * X ^ 2 +
      C (((α - β - 2) ^ 2 + (α + β) * (2 * α + 2 * β + 9)) / ((α + β + 3) * (α + β + 4))) * X +
      C (((α - β - 2) ^ 2 * (α + β + 2) - (α + β) * (α + β + 6)) /
          ((α - β - 2) * (α + β + 3) * (α + β + 4))) := by
  have h1' : β - α + 2 ≠ 0 := fun hz ↦ h1 (by linear_combination -hz)
  have h3' : β + α + 3 ≠ 0 := by convert h3 using 1; ring
  have h4' : β + α + 4 ≠ 0 := by convert h4 using 1; ring
  rw [xJacobiII_eq_comp_neg_xJacobiI, xJacobiI_one_two hα h1' h3' h4',
    show 2 + 1 = 3 by rfl, show (-1 : K) ^ 3 = -1 by norm_num]
  simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp, map_neg, map_one, neg_one_mul]
  have hc2 : -((2 * (β - α + 2) ^ 2 + (β + α) * (β + α + 6)) / ((β + α + 4) * (β - α + 2))) =
      (2 * (α - β - 2) ^ 2 + (α + β) * (α + β + 6)) / ((α + β + 4) * (α - β - 2)) := by
    field_simp [h1, h1', h4, h4']; ring
  have hc1 : ((β - α + 2) ^ 2 + (β + α) * (2 * β + 2 * α + 9)) / ((β + α + 3) * (β + α + 4)) =
      ((α - β - 2) ^ 2 + (α + β) * (2 * α + 2 * β + 9)) / ((α + β + 3) * (α + β + 4)) := by
    field_simp [h3, h3', h4, h4']; ring
  have hc0 : -(((β - α + 2) ^ 2 * (β + α + 2) - (β + α) * (β + α + 6)) /
        ((β - α + 2) * (β + α + 3) * (β + α + 4))) =
      ((α - β - 2) ^ 2 * (α + β + 2) - (α + β) * (α + β + 6)) /
        ((α - β - 2) * (α + β + 3) * (α + β + 4)) := by field_simp [h1, h1', h3, h3', h4, h4']; ring
  rw [show (-X : K[X]) ^ 3 = -X ^ 3 by ring, show (-X : K[X]) ^ 2 = X ^ 2 by ring,
    ← hc2, ← hc1, ← hc0, map_neg, map_neg]; ring

/-- Pole disproof for `xJacobiII_one_two`: at `α = -1, β = 2`, all three displayed denominators
are nonzero while `α + 1 = 0` annihilates `xJacobiII K (-1) 2 1 2 = 0`. -/
theorem xJacobiII_one_two_pole_disproof (K : Type*) [Field K] [CharZero K] :
    (-1 : K) + 1 = 0 ∧ (-1 : K) - 2 - 2 ≠ 0 ∧ (-1 : K) + 2 + 3 ≠ 0 ∧
      (-1 : K) + 2 + 4 ≠ 0 ∧ xJacobiII K (-1) 2 1 2 ≠
        X ^ 3 + C ((2 * ((-1 : K) - 2 - 2) ^ 2 + (-1 + 2) * (-1 + 2 + 6)) /
            ((-1 + 2 + 4) * (-1 - 2 - 2))) * X ^ 2 +
          C ((((-1 : K) - 2 - 2) ^ 2 + (-1 + 2) * (2 * (-1) + 2 * 2 + 9)) /
            ((-1 + 2 + 3) * (-1 + 2 + 4))) * X +
          C ((((-1 : K) - 2 - 2) ^ 2 * (-1 + 2 + 2) - (-1 + 2) * (-1 + 2 + 6)) /
            ((-1 - 2 - 2) * (-1 + 2 + 3) * (-1 + 2 + 4))) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, ?_⟩
  have hz : xJacobiII K (-1) 2 1 2 = 0 := by
    rw [xJacobiII_def, show ((1 : ℕ) : K) - ((2 : ℕ) : K) - (-1 : K) = 0 by norm_num, inv_zero,
      map_zero, zero_mul]
  rw [hz]; intro heq; have hev := congrArg (eval (0 : K)) heq
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero] at hev; norm_num at hev

/-- Explicit cubic formula for `xJacobiIII K α β 2 3` away from `α + β = 0`, `α + β - 2 = 0`,
`α + β - 3 = 0`, and `α + β - 4 = 0`. -/
theorem xJacobiIII_two_three {K : Type*} [Field K] [CharZero K] {α β : K}
    (h0 : α + β ≠ 0) (h2 : α + β - 2 ≠ 0) (h3 : α + β - 3 ≠ 0) (h4 : α + β - 4 ≠ 0) :
    xJacobiIII K α β 2 3 = X ^ 3 + C (3 * (α - β) / (α + β - 4)) * X ^ 2 +
      C (3 * ((α - β) ^ 2 + α + β - 4) / ((α + β - 3) * (α + β - 4))) * X +
      C ((α - β) * ((α - β) ^ 2 + 3 * α + 3 * β - 10) /
          ((α + β - 2) * (α + β - 3) * (α + β - 4))) := by
  have hm3 : -α + -β + 3 ≠ 0 := fun hz ↦ h3 (by linear_combination -hz)
  have hm4 : -α + -β + 4 ≠ 0 := fun hz ↦ h4 (by linear_combination -hz)
  have hn1 : (α - 1) + (β - 1) + 2 ≠ 0 := fun hz ↦ h0 (by linear_combination hz)
  have hm1 : (-α + 1) + (-β + 1) + 2 ≠ 0 := fun hz ↦ h4 (by linear_combination -hz)
  rw [xJacobiIII_of_ge K α β (by omega), show (3 : ℕ) - 2 = 1 by rfl, Nat.sub_self,
    monicJacobi_zero, monicJacobi_two hm3 hm4, monicJacobi_one hn1, monicJacobi_one hm1,
    show α + β + ((3 : ℕ) : K) - 2 * ((2 : ℕ) : K) - 1 = α + β - 2 by push_cast; ring,
    show α + β + ((3 : ℕ) : K) - ((2 : ℕ) : K) - 1 = α + β by push_cast; ring,
    show -α - -β = -(α - β) by ring, show -α + -β + 4 = -(α + β - 4) by ring,
    show -α + -β + 3 = -(α + β - 3) by ring,
    show (α - 1) - (β - 1) = α - β by ring, show (α - 1) + (β - 1) + 2 = α + β by ring,
    show (-α + 1) - (-β + 1) = -(α - β) by ring,
    show (-α + 1) + (-β + 1) + 2 = -(α + β - 4) by ring]
  simp only [Nat.cast_ofNat, mul_one]
  set q1 := 2 * -(α - β) / -(α + β - 4)
  set q0 := ((-(α - β)) ^ 2 - -(α + β - 4)) / (-(α + β - 3) * -(α + β - 4))
  set p1 := (α - β) / (α + β)
  set p2 := -(α - β) / -(α + β - 4)
  have hlhs : C ((α + β - 2)⁻¹) *
      (C (α + β) * (X ^ 2 + C q1 * X + C q0) * (X + C p1) + C 2 * (1 - X ^ 2) * (X + C p2)) =
      C ((α + β - 2)⁻¹ * (α + β - 2)) * X ^ 3 +
        C ((α + β - 2)⁻¹ * ((α + β) * (p1 + q1) - 2 * p2)) * X ^ 2 +
        C ((α + β - 2)⁻¹ * ((α + β) * (q1 * p1 + q0) + 2)) * X +
        C ((α + β - 2)⁻¹ * ((α + β) * q0 * p1 + 2 * p2)) := by
    simp only [map_mul, map_add, map_sub, map_ofNat]; ring
  have hc2 : (α + β - 2)⁻¹ * ((α + β) * (p1 + q1) - 2 * p2) = 3 * (α - β) / (α + β - 4) := by
    dsimp [q1, p1, p2]; field_simp [h0, h2, h4]; ring
  have hc1 : (α + β - 2)⁻¹ * ((α + β) * (q1 * p1 + q0) + 2) =
      3 * ((α - β) ^ 2 + α + β - 4) / ((α + β - 3) * (α + β - 4)) := by
    dsimp [q1, q0, p1]; field_simp [h0, h2, h3, h4]; ring
  have hc0 : (α + β - 2)⁻¹ * ((α + β) * q0 * p1 + 2 * p2) =
      (α - β) * ((α - β) ^ 2 + 3 * α + 3 * β - 10) / ((α + β - 2) * (α + β - 3) * (α + β - 4)) := by
    dsimp [q0, p1, p2]; field_simp [h0, h2, h3, h4]; ring
  rw [hlhs, inv_mul_cancel₀ h2, map_one, one_mul, hc2, hc1, hc0]

/-- Pole disproof for `xJacobiIII_two_three`: at `α = 1, β = -1`, all three displayed denominators
`α + β - 2 = -2`, `α + β - 3 = -3`, `α + β - 4 = -4` are nonzero, while `α + β = 0` annihilates
`monicJacobi K (α - 1) (β - 1) 1` so `xJacobiIII K 1 (-1) 2 3` evaluates to `0` at `-1` whereas
the displayed cubic evaluates to `-2`. -/
theorem xJacobiIII_two_three_pole_disproof (K : Type*) [Field K] [CharZero K] :
    (1 : K) + (-1) = 0 ∧ (1 : K) + (-1) - 2 ≠ 0 ∧ (1 : K) + (-1) - 3 ≠ 0 ∧
      (1 : K) + (-1) - 4 ≠ 0 ∧ xJacobiIII K 1 (-1) 2 3 ≠
        X ^ 3 + C (3 * ((1 : K) - (-1)) / (1 + (-1) - 4)) * X ^ 2 +
          C (3 * (((1 : K) - (-1)) ^ 2 + 1 + (-1) - 4) / ((1 + (-1) - 3) * (1 + (-1) - 4))) * X +
          C (((1 : K) - (-1)) * (((1 : K) - (-1)) ^ 2 + 3 * 1 + 3 * (-1) - 10) /
            ((1 + (-1) - 2) * (1 + (-1) - 3) * (1 + (-1) - 4))) := by
  refine ⟨by ring, by norm_num, by norm_num, by norm_num, ?_⟩
  intro heq; have hev := congrArg (eval (-1 : K)) heq
  have hz : Ring.choose (((1 : K) - 1) + (-1 - 1) + 2 * ((1 : ℕ) : K)) 1 = 0 := by
    rw [Ring.choose_one_right]; push_cast; ring
  rw [xJacobiIII_of_ge K 1 (-1) (by omega), show (3 : ℕ) - 2 = 1 by rfl,
    monicJacobi_eq_zero_of_choose_eq_zero hz] at hev
  simp only [mul_zero, zero_add, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_one,
    eval_X] at hev; norm_num at hev

/-- Concrete degree-`3` confluence limit example for `xJacobiI` (`m = 1, n = 2`): as `β → +∞`,
`β ^ 3 * \widehat{P}_2^{(\mathrm{I}, 1)}(1 - 2 x / β; α, β)` converges to
`-8 * \widehat{L}_2^{(\mathrm{I}, 1)}(x; α)`. -/
theorem tendsto_xJacobiI_one_two_example (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ 3 * (xJacobiI ℝ α β 1 2).eval (1 - 2 * x / β))
      atTop (𝓝 (-8 * (xLaguerreI ℝ α 1 2).eval x)) := by
  simpa [show (-2 : ℝ) ^ (2 + 1) = -8 by norm_num] using tendsto_xJacobiI_to_xLaguerreI 1 2 α x

/-- Concrete degree-`3` confluence limit example for `xJacobiII` (`m = 1, n = 2`): as `β → +∞`,
`β ^ 3 * \widehat{P}_2^{(\mathrm{II}, 1)}(1 - 2 x / β; α, β)` converges to
`-8 * \widehat{L}_2^{(\mathrm{II}, 1)}(x; α)`. -/
theorem tendsto_xJacobiII_one_two_example (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ 3 * (xJacobiII ℝ α β 1 2).eval (1 - 2 * x / β))
      atTop (𝓝 (-8 * (xLaguerreII ℝ α 1 2).eval x)) := by
  simpa [show (-2 : ℝ) ^ (2 + 1) = -8 by norm_num] using tendsto_xJacobiII_to_xLaguerreII 1 2 α x

/-- Concrete degree-`3` confluence limit example for `xJacobiIII` to `xLaguerreIII`
(`m = 2, n = 3`): as `β → +∞`,
`β ^ 3 * \widehat{P}_3^{(\mathrm{III}, 2)}(1 - 2 x / β; α, β)` converges to
`-8 * \widehat{L}_3^{(\mathrm{III}, 2)}(x; α)`. -/
theorem tendsto_xJacobiIII_two_three_example (α x : ℝ) :
    Tendsto (fun β : ℝ ↦ β ^ 3 * (xJacobiIII ℝ α β 2 3).eval (1 - 2 * x / β))
      atTop (𝓝 (-8 * (xLaguerreIII ℝ α 2 3).eval x)) := by
  simpa [show (-2 : ℝ) ^ 3 = -8 by norm_num] using
    tendsto_xJacobiIII_to_xLaguerreIII (m := 2) (n := 3) (by omega) α x

/-- Concrete degree-`3` confluence limit example for `xJacobiIII` to `xHermiteIII`
(`m = 2, n = 3`): as `α → +∞`,
`α ^ (3 / 2) * \widehat{P}_3^{(\mathrm{III}, 2)}(x / \sqrt{α}; α, α)` converges to
`\widehat{H}_3^{(\mathrm{III}, 2)}(x)`. -/
theorem tendsto_xJacobiIII_two_three_hermite_example (x : ℝ) :
    Tendsto (fun α : ℝ ↦ ((α ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (((xJacobiIII ℝ α α 2 3).eval (x / Real.sqrt α) : ℝ) : ℂ))
      atTop (𝓝 ((xHermiteIII 2 3).eval (x : ℂ))) := by
  simpa using tendsto_xJacobiIII_to_xHermiteIII (m := 2) (n := 3) (by decide) (by omega) x

/-- Concrete degree-`3` confluence limit example for `xLaguerreIII` to `xHermiteIII`
(`m = 2, n = 3`): as `α → +∞`,
`(1 / (2 * α) ^ (3 / 2)) * \widehat{L}_3^{(\mathrm{III}, 2)}(\sqrt{2α}\, x + α; α)`
converges to `\widehat{H}_3^{(\mathrm{III}, 2)}(x)`. -/
theorem tendsto_xLaguerreIII_two_three_hermite_example (x : ℝ) :
    Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        (((xLaguerreIII ℝ α 2 3).eval (Real.sqrt (2 * α) * x + α) : ℝ) : ℂ))
      atTop (𝓝 ((xHermiteIII 2 3).eval (x : ℂ))) := by
  simpa using tendsto_xLaguerreIII_to_xHermiteIII (m := 2) (n := 3) (by decide) (by omega) x

/-- Joint intended-domain non-vacuity witness at positive even codimension `m = 2`, degree `n = 3`,
parameter `α = 5 / 2`, and evaluation point `x = 1`, verifying simultaneously monicity, degree,
nonvanishing evaluation `(xHermiteIII 2 3).eval 1 = 5 / 2 ≠ 0`, and all five exceptional Askey
confluence limits (`xJacobiI` to `xLaguerreI`, `xJacobiII` to `xLaguerreII`, `xJacobiIII` to
`xLaguerreIII`, `xJacobiIII` to `xHermiteIII`, and `xLaguerreIII` to `xHermiteIII`). -/
theorem intended_domain_joint_nonvacuity_witness :
    Even 2 ∧ 2 + 1 ≤ 3 ∧ (xLaguerreI ℝ (5 / 2) 2 3).Monic ∧
      (xLaguerreII ℝ (5 / 2) 2 3).Monic ∧ (xLaguerreIII ℝ (5 / 2) 2 3).Monic ∧
      (xHermiteIII 2 3).Monic ∧ (xHermiteIII 2 3).natDegree = 3 ∧
      (xHermiteIII 2 3).eval 1 = (5 / 2 : ℂ) ∧ (xHermiteIII 2 3).eval 1 ≠ 0 ∧
      Tendsto (fun β : ℝ ↦ β ^ (3 + 2) * (xJacobiI ℝ (5 / 2) β 2 3).eval (1 - 2 * 1 / β))
        atTop (𝓝 ((-2 : ℝ) ^ (3 + 2) * (xLaguerreI ℝ (5 / 2) 2 3).eval 1)) ∧
      Tendsto (fun β : ℝ ↦ β ^ (3 + 2) * (xJacobiII ℝ (5 / 2) β 2 3).eval (1 - 2 * 1 / β))
        atTop (𝓝 ((-2 : ℝ) ^ (3 + 2) * (xLaguerreII ℝ (5 / 2) 2 3).eval 1)) ∧
      Tendsto (fun β : ℝ ↦ β ^ 3 * (xJacobiIII ℝ (5 / 2) β 2 3).eval (1 - 2 * 1 / β))
        atTop (𝓝 ((-2 : ℝ) ^ 3 * (xLaguerreIII ℝ (5 / 2) 2 3).eval 1)) ∧
      Tendsto (fun α : ℝ ↦ ((α ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((xJacobiIII ℝ α α 2 3).eval ((1 : ℝ) / Real.sqrt α) : ℝ) : ℂ))
        atTop (𝓝 ((xHermiteIII 2 3).eval ((1 : ℝ) : ℂ))) ∧
      Tendsto (fun α : ℝ ↦ ((1 / (2 * α) ^ (((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
          (((xLaguerreIII ℝ α 2 3).eval (Real.sqrt (2 * α) * 1 + α) : ℝ) : ℂ))
        atTop (𝓝 ((xHermiteIII 2 3).eval ((1 : ℝ) : ℂ))) := by
  have hev : (xHermiteIII 2 3).eval 1 = (5 / 2 : ℂ) := by
    rw [xHermiteIII_two_three]; simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X]; norm_num
  exact ⟨by decide, by omega, monic_xLaguerreI ℝ (5 / 2) 2 3, monic_xLaguerreII ℝ (by norm_num),
    monic_xLaguerreIII ℝ (5 / 2) (Or.inr (by omega)),
    monic_xHermiteIII (by decide) (Or.inr (by omega)), natDegree_xHermiteIII (Or.inr (by omega)),
    hev, by rw [hev]; norm_num, tendsto_xJacobiI_to_xLaguerreI 2 3 (5 / 2) 1,
    tendsto_xJacobiII_to_xLaguerreII 2 3 (5 / 2) 1,
    tendsto_xJacobiIII_to_xLaguerreIII (by omega) (5 / 2) 1,
    tendsto_xJacobiIII_to_xHermiteIII (by decide) (by omega) 1,
    tendsto_xLaguerreIII_to_xHermiteIII (by decide) (by omega) 1⟩

end ExplicitCubicsAndExamples

end Papers.arxiv_2310_16674
