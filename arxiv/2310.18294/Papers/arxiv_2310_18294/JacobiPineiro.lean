module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amílcar Branquinho, Juan EF Díaz, Ana
   Foulquié Moreno, Manuel Mañas, "Hypergeometric Expressions for Type I Jacobi-Pi\~neiro
   Orthogonal Polynomials with Arbitrary Number of Weights", arXiv:2310.18294,
   https://arxiv.org/abs/2310.18294, DOI: https://doi.org/10.1090/bproc/225. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18294.Weights
public import Papers.arxiv_2310_18294.KarpPrilepkina
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced

/-!
# Type I Jacobi--Piñeiro Multiple Orthogonal Polynomials

Moment-integral reduction to unit-argument `_{p+2}F_{p+1}(1)` hypergeometric functions,
block-reversed Karp--Prilepkina summation identities, proof of continuous type I multiple
orthogonality for the explicit hypergeometric Jacobi--Piñeiro polynomial family with an arbitrary
number of weights, two-weight (`p = 2`) specialization, and concrete `p = 3` non-vacuity witness,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_18294.jacobiPineiroIntegralUpper`,
  `Papers.arxiv_2310_18294.jacobiPineiroIntegralLower`,
  `Papers.arxiv_2310_18294.integral_jacobiPineiroTypeIPoly_eq_generalized`:
  parameter vectors and exact evaluation of the `j`-th weighted Jacobi--Piñeiro moment integral as
  a terminating `_{p+2}F_{p+1}(1)` hypergeometric series.
* `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm`,
  `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm_eq_neg_sum_erase`,
  `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm_top_eq_sub_sum_erase`,
  `Papers.arxiv_2310_18294.jacobiPineiro_orthogonality_hypergeometric_sum`:
  block-reversed Karp--Prilepkina hypergeometric reductions for `j + 1 < multiIndexNorm n` and
  `j + 1 = multiIndexNorm n`, and the resulting orthogonality summation identity.
* `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_pos_shift`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_two_le_norm`:
  continuous type I multiple orthogonality of `jacobiPineiroTypeIPoly` on `[0, 1]` for `p ≥ 2` and
  positive multi-indices, as well as general multi-indices in `ℕ₀^p` under positive Gamma shifts.
* `Papers.arxiv_2310_18294.jacobiPineiroPartnerParam`,
  `Papers.arxiv_2310_18294.jacobiPineiroPartnerIndex`,
  `Papers.arxiv_2310_18294.jacobiPineiroTypeIPoly_fin_two_eval`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiro_witness_fin_three`:
  classical two-weight `₃F₂` specialization and concrete `p = 3` witness.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.18294`):

* Two-weight `p = 2` formula (Section 2, lines 579–587):
  `Papers.arxiv_2310_18294.jacobiPineiroPartnerParam`,
  `Papers.arxiv_2310_18294.jacobiPineiroPartnerIndex`,
  `Papers.arxiv_2310_18294.jacobiPineiroTypeIPoly_fin_two_eval`.
* `\label{JPTypeITheorem}`, `\label{JPTypeI}`:
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_pos_shift`,
  `Papers.arxiv_2310_18294.isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_two_le_norm`.
* Moment-integral reduction (Section 2, lines 604–623):
  `Papers.arxiv_2310_18294.jacobiPineiroIntegralUpper`,
  `Papers.arxiv_2310_18294.jacobiPineiroIntegralLower`,
  `Papers.arxiv_2310_18294.integral_jacobiPineiroTypeIPoly_eq_generalized`.
* `\label{OrthogonalityJPTypeI}` (Section 2, lines 625–676):
  `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm`,
  `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm_eq_neg_sum_erase`,
  `Papers.arxiv_2310_18294.jacobiPineiroHypergeomTerm_top_eq_sub_sum_erase`,
  `Papers.arxiv_2310_18294.jacobiPineiro_orthogonality_hypergeometric_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_18294

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ### Real Gamma, Pochhammer, and Reindexing Helpers -/

private lemma real_gamma_ne_zero {z : ℝ} (hz : ∀ n : ℕ, z + (n : ℝ) ≠ 0) :
    Real.Gamma z ≠ 0 := by
  intro h0
  have hc : Complex.Gamma (z : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero fun n hn ↦
      hz n (Complex.ofReal_injective (by push_cast; linear_combination hn))
  rw [Complex.Gamma_ofReal, h0, Complex.ofReal_zero] at hc
  exact hc rfl

private lemma real_gamma_add_natCast (z : ℝ) (s : ℕ) (hz : ∀ n : ℕ, z + (n : ℝ) ≠ 0) :
    Real.Gamma (z + (s : ℝ)) = Real.Gamma z * (ascPochhammer ℝ s).eval z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (hz s), ih, ascPochhammer_succ_eval]; ring

private lemma real_gamma_add_natCast_of_pos {z : ℝ} (hz : 0 < z) (s : ℕ) :
    Real.Gamma (z + (s : ℝ)) = Real.Gamma z * (ascPochhammer ℝ s).eval z :=
  real_gamma_add_natCast z s fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_pos_of_pos {z : ℝ} (hz : 0 < z) (s : ℕ) :
    0 < (ascPochhammer ℝ s).eval z := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) s])

private lemma ascPochhammer_ne_zero_of_pos {z : ℝ} (hz : 0 < z) (s : ℕ) :
    (ascPochhammer ℝ s).eval z ≠ 0 :=
  ne_of_gt (ascPochhammer_pos_of_pos hz s)

/-! ### 1. Moment-Integral Reduction to `_{p+2}F_{p+1}(1)` -/

/-- Upper hypergeometric parameter vector
`(-n_i + 1, α_i + j + 1, α_i + β + |n|, (α_i + 1) e_{p-1} - α^{(i)} - n^{(i)})` of length
`(p - 1) + 3` arising from the `j`-th Jacobi--Piñeiro moment integral. -/
def jacobiPineiroIntegralUpper {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (j : ℕ) (i : Fin p) : Fin ((p - 1) + 1 + 1 + 1) → ℝ :=
  Fin.cons (-(n i : ℝ) + 1)
    (Fin.cons (α i + (j : ℝ) + 1)
      (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
        ((α i + 1) • onesVec (p - 1) - removeEntry α i -
          (fun v : Fin (p - 1) ↦ ((removeEntry n i v : ℕ) : ℝ)))))

/-- Definitional expansion of `jacobiPineiroIntegralUpper`. -/
theorem jacobiPineiroIntegralUpper_def {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralUpper α β n j i =
      Fin.cons (-(n i : ℝ) + 1)
        (Fin.cons (α i + (j : ℝ) + 1)
          (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
            ((α i + 1) • onesVec (p - 1) - removeEntry α i -
              (fun v : Fin (p - 1) ↦ ((removeEntry n i v : ℕ) : ℝ))))) := by
  rfl

/-- Coordinate `0` of `jacobiPineiroIntegralUpper`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralUpper_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralUpper α β n j i 0 = -(n i : ℝ) + 1 := by rfl

/-- Coordinate `1` of `jacobiPineiroIntegralUpper`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralUpper_one {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralUpper α β n j i 1 = α i + (j : ℝ) + 1 := by rfl

/-- Coordinate `2` of `jacobiPineiroIntegralUpper`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralUpper_two {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralUpper α β n j i 2 = α i + β + (multiIndexNorm n : ℝ) := by rfl

/-- Shifted tail entries of `jacobiPineiroIntegralUpper`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralUpper_succ_succ_succ {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (j : ℕ) (i : Fin p) (v : Fin (p - 1)) :
    jacobiPineiroIntegralUpper α β n j i v.succ.succ.succ =
      α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ) := by
  simp [jacobiPineiroIntegralUpper_def]

/-- Lower hypergeometric parameter vector
`(α_i + 1, α_i + β + j + 2, (α_i + 1) e_{p-1} - α^{(i)})` of length `(p - 1) + 2` arising from
the `j`-th Jacobi--Piñeiro moment integral. -/
def jacobiPineiroIntegralLower {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (j : ℕ) (i : Fin p) : Fin ((p - 1) + 1 + 1) → ℝ :=
  Fin.cons (α i + 1)
    (Fin.cons (α i + β + (j : ℝ) + 2)
      ((α i + 1) • onesVec (p - 1) - removeEntry α i))

/-- Definitional expansion of `jacobiPineiroIntegralLower`. -/
theorem jacobiPineiroIntegralLower_def {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralLower α β j i =
      Fin.cons (α i + 1)
        (Fin.cons (α i + β + (j : ℝ) + 2)
          ((α i + 1) • onesVec (p - 1) - removeEntry α i)) := by rfl

/-- Coordinate `0` of `jacobiPineiroIntegralLower`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralLower_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralLower α β j i 0 = α i + 1 := by rfl

/-- Coordinate `1` of `jacobiPineiroIntegralLower`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralLower_one {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (j : ℕ) (i : Fin p) :
    jacobiPineiroIntegralLower α β j i 1 = α i + β + (j : ℝ) + 2 := by rfl

/-- Shifted tail entries of `jacobiPineiroIntegralLower`. -/
@[simp, grind =]
theorem jacobiPineiroIntegralLower_succ_succ {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (j : ℕ) (i : Fin p) (v : Fin (p - 1)) :
    jacobiPineiroIntegralLower α β j i v.succ.succ = α i + 1 - α (removeIndex i v) := by
  simp [jacobiPineiroIntegralLower_def]

private lemma sum_range_eval_real (m : ℕ) (f : ℕ → Polynomial ℝ) (x : ℝ) :
    (∑ l ∈ Finset.range m, f l).eval x = ∑ l ∈ Finset.range m, (f l).eval x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, eval_add, ih]

/-- Exact evaluation of the `j`-th weighted Jacobi--Piñeiro integral of
`jacobiPineiroTypeIPoly α β n i` on `[0, 1]` in terms of a unit-argument `_{p+2}F_{p+1}(1)`
hypergeometric series. -/
theorem integral_jacobiPineiroTypeIPoly_eq_generalized {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} {i : Fin p} (hni : 1 ≤ n i) (j : ℕ) :
    ∫ x in Set.Icc (0 : ℝ) 1,
        x ^ j * (jacobiPineiroTypeIPoly α β n i).eval x * jacobiPineiroWeight α i x
          ∂(jacobiPineiroMeasure β) =
      (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
          (((n i - 1)! : ℝ) *
            ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i))) *
        ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
            (ascPochhammer ℝ j).eval (α i + 1)) /
          (Real.Gamma (α i + β + (j : ℝ) + 2) *
            (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1))) *
        Hypergeometric.generalized
          (jacobiPineiroIntegralUpper α β n j i)
          (jacobiPineiroIntegralLower α β j i) 1 := by
  have hαi : -1 < α i := hα.neg_one_lt i
  have hnorm_pos : 1 ≤ multiIndexNorm n := le_trans hni (le_multiIndexNorm n i)
  let N : ℕ := n i - 1
  have hup0 : jacobiPineiroIntegralUpper α β n j i 0 = -(N : ℝ) := by
    dsimp only [N]; rw [jacobiPineiroIntegralUpper_zero, Nat.cast_sub hni, Nat.cast_one]; ring
  let pref : ℝ := (-1 : ℝ) ^ (multiIndexNorm n - 1) *
    ((∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
      (((n i - 1)! : ℝ) * ∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)))
  have hfun : (fun x : ℝ ↦ x ^ j * (jacobiPineiroTypeIPoly α β n i).eval x *
        jacobiPineiroWeight α i x) =
      fun x ↦ ∑ l ∈ Finset.range (N + 1),
        (pref * (Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) /
            (Real.Gamma (β + (multiIndexNorm n : ℝ)) * Real.Gamma (α i + 1))) *
          Hypergeometric.generalizedCoeff
            (jacobiPineiroUpper α β n i) (jacobiPineiroLower α i) 1 l) *
          (x ^ (j + l) * x ^ (α i)) := by
    ext x; rw [jacobiPineiroWeight_apply, jacobiPineiroTypeIPoly_of_one_le α β hni,
      terminatingGeneralizedPoly_def, eval_mul, eval_C, sum_range_eval_real]
    dsimp only [N, pref]; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, pow_add]; ring
  rw [hfun, integral_finsetSum _ fun l _ ↦
    (integrableOn_jacobiPineiro_moment hαi hβ (j + l)).const_mul _,
    ← Hypergeometric.terminatingGeneralized_eq_generalized _ 1 hup0,
    Hypergeometric.terminatingGeneralized_def]
  change _ = pref * ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
      (ascPochhammer ℝ j).eval (α i + 1)) / (Real.Gamma (α i + β + (j : ℝ) + 2) *
      (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1))) *
    ∑ l ∈ Finset.range (N + 1), Hypergeometric.generalizedCoeff
      (jacobiPineiroIntegralUpper α β n j i) (jacobiPineiroIntegralLower α β j i) 1 l
  rw [Finset.mul_sum]
  have hβ1_pos : 0 < β + 1 := by linarith
  have hα1_pos : 0 < α i + 1 := by linarith
  have hαj1_pos : 0 < α i + (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hαβj2_pos : 0 < α i + β + (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hGβ : Real.Gamma (β + (multiIndexNorm n : ℝ)) =
      Real.Gamma (β + 1) * (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1) := by
    rw [show β + (multiIndexNorm n : ℝ) = (β + 1) + ((multiIndexNorm n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hnorm_pos, Nat.cast_one]; ring, real_gamma_add_natCast_of_pos hβ1_pos]
  have hGβ1_ne := ne_of_gt (Real.Gamma_pos_of_pos hβ1_pos)
  have hGα1_ne := ne_of_gt (Real.Gamma_pos_of_pos hα1_pos)
  have hGαβj2_ne := ne_of_gt (Real.Gamma_pos_of_pos hαβj2_pos)
  have hpβ_ne := ascPochhammer_ne_zero_of_pos hβ1_pos (multiIndexNorm n - 1)
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_jacobiPineiro_moment hαi hβ (j + l)]
  have hGαjl : Real.Gamma (α i + ((j + l : ℕ) : ℝ) + 1) =
      Real.Gamma (α i + 1) * (ascPochhammer ℝ j).eval (α i + 1) *
        (ascPochhammer ℝ l).eval (α i + (j : ℝ) + 1) := by
    rw [show α i + ((j + l : ℕ) : ℝ) + 1 = (α i + (j : ℝ) + 1) + (l : ℝ) by push_cast; ring,
      real_gamma_add_natCast_of_pos hαj1_pos,
      show α i + (j : ℝ) + 1 = (α i + 1) + (j : ℝ) by ring, real_gamma_add_natCast_of_pos hα1_pos]
  have hGαβjl : Real.Gamma (α i + β + ((j + l : ℕ) : ℝ) + 2) =
      Real.Gamma (α i + β + (j : ℝ) + 2) * (ascPochhammer ℝ l).eval (α i + β + (j : ℝ) + 2) := by
    rw [show α i + β + ((j + l : ℕ) : ℝ) + 2 = (α i + β + (j : ℝ) + 2) + (l : ℝ) by
      push_cast; ring, real_gamma_add_natCast_of_pos hαβj2_pos]
  have hpα1_ne := ascPochhammer_ne_zero_of_pos hα1_pos l
  have hpαβj2_ne := ascPochhammer_ne_zero_of_pos hαβj2_pos l
  have hptail_ne :
      (∏ v : Fin (p - 1), (ascPochhammer ℝ l).eval (α i + 1 - α (removeIndex i v))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      rw [show α i + 1 - α (removeIndex i v) = α i - α (removeIndex i v) + 1 by ring]
      exact hα.ascPochhammer_sub_add_one_ne_zero (removeIndex_ne i v).symm l
  have hfl_ne : (l ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
  rw [hGβ, hGαjl, hGαβjl, Hypergeometric.generalizedCoeff_def,
    Hypergeometric.generalizedCoeff_def, one_pow, mul_one,
    jacobiPineiroUpper_def, jacobiPineiroLower_def,
    jacobiPineiroIntegralUpper_def, jacobiPineiroIntegralLower_def,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one, removeEntry_apply]
  field_simp [hGβ1_ne, hGα1_ne, hGαβj2_ne, hpβ_ne, hpα1_ne, hpαβj2_ne, hptail_ne, hfl_ne]

/-! ### 2. Block-Reversed Hypergeometric Reductions and `\label{OrthogonalityJPTypeI}` -/

/-- The `i`-th summand inside the Jacobi--Piñeiro orthogonality hypergeometric sum. -/
noncomputable def jacobiPineiroHypergeomTerm {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (j : ℕ) (i : Fin p) : ℝ :=
  ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
      (ascPochhammer ℝ j).eval (α i + 1)) /
    (((n i - 1)! : ℝ) *
      (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
      Real.Gamma (α i + β + (j : ℝ) + 2))) *
    Hypergeometric.generalized
      (jacobiPineiroIntegralUpper α β n j i)
      (jacobiPineiroIntegralLower α β j i) 1

/-- Definitional expansion of `jacobiPineiroHypergeomTerm`. -/
theorem jacobiPineiroHypergeomTerm_def {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (j : ℕ) :
    jacobiPineiroHypergeomTerm α β n j = fun i ↦
      ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
          (ascPochhammer ℝ j).eval (α i + 1)) /
        (((n i - 1)! : ℝ) *
          (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
          Real.Gamma (α i + β + (j : ℝ) + 2))) *
        Hypergeometric.generalized
          (jacobiPineiroIntegralUpper α β n j i)
          (jacobiPineiroIntegralLower α β j i) 1 := by rfl

/-- Pointwise evaluation of `jacobiPineiroHypergeomTerm`. -/
theorem jacobiPineiroHypergeomTerm_apply {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) (j : ℕ) (i : Fin p) :
    jacobiPineiroHypergeomTerm α β n j i =
      ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
          (ascPochhammer ℝ j).eval (α i + 1)) /
        (((n i - 1)! : ℝ) *
          (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
          Real.Gamma (α i + β + (j : ℝ) + 2))) *
        Hypergeometric.generalized
          (jacobiPineiroIntegralUpper α β n j i)
          (jacobiPineiroIntegralLower α β j i) 1 := by rfl

private def liftSuccEquiv {a b : ℕ} (e : Fin a ≃ Fin b) : Fin (a + 1) ≃ Fin (b + 1) where
  toFun := Fin.cases 0 (fun x ↦ (e x).succ)
  invFun := Fin.cases 0 (fun y ↦ (e.symm y).succ)
  left_inv x := Fin.cases rfl (fun x' ↦ by simp) x
  right_inv y := Fin.cases rfl (fun y' ↦ by simp) y

private def doubleRemoveTarget {p : ℕ} (i : Fin p) (v : Fin (p - 1)) :
    Fin (((p - 1) - 1) + 1) → Fin p :=
  Fin.cons i (fun w ↦ removeIndex i (removeIndex v w))

private lemma doubleRemoveTarget_ne {p : ℕ} (i : Fin p) (v : Fin (p - 1))
    (t : Fin (((p - 1) - 1) + 1)) :
    doubleRemoveTarget i v t ≠ removeIndex i v :=
  Fin.cases (removeIndex_ne i v).symm
    (fun w h ↦ removeIndex_ne v w ((removeIndex i).injective h)) t

private lemma doubleRemoveTarget_injective {p : ℕ} (i : Fin p) (v : Fin (p - 1)) :
    Function.Injective (doubleRemoveTarget i v) := by
  intro t₁ t₂
  refine Fin.cases ?_ (fun w₁ ↦ ?_) t₁ <;> refine Fin.cases ?_ (fun w₂ ↦ ?_) t₂ <;> intro h
  · rfl
  · exact absurd h.symm (removeIndex_ne i _)
  · exact absurd h (removeIndex_ne i _)
  · exact congrArg Fin.succ ((removeIndex v).injective ((removeIndex i).injective h))

private noncomputable def doubleRemoveMap {p : ℕ} (i : Fin p) (v : Fin (p - 1))
    (t : Fin (((p - 1) - 1) + 1)) : Fin (p - 1) :=
  ((mem_range_removeIndex_iff (removeIndex i v) (doubleRemoveTarget i v t)).mpr
    (doubleRemoveTarget_ne i v t)).choose

private lemma doubleRemoveMap_spec {p : ℕ} (i : Fin p) (v : Fin (p - 1))
    (t : Fin (((p - 1) - 1) + 1)) :
    removeIndex (removeIndex i v) (doubleRemoveMap i v t) = doubleRemoveTarget i v t :=
  ((mem_range_removeIndex_iff (removeIndex i v) (doubleRemoveTarget i v t)).mpr
    (doubleRemoveTarget_ne i v t)).choose_spec

private noncomputable def doubleRemoveEquiv {p : ℕ} (i : Fin p) (v : Fin (p - 1)) :
    Fin (((p - 1) - 1) + 1) ≃ Fin (p - 1) :=
  Equiv.ofBijective (doubleRemoveMap i v)
    ((Fintype.bijective_iff_injective_and_card (doubleRemoveMap i v)).mpr
      ⟨fun t₁ t₂ h ↦ doubleRemoveTarget_injective i v
        (by rw [← doubleRemoveMap_spec i v t₁, ← doubleRemoveMap_spec i v t₂, h]),
        by have hv := v.isLt; simp only [Fintype.card_fin]; omega⟩)

private lemma doubleRemoveEquiv_spec {p : ℕ} (i : Fin p) (v : Fin (p - 1))
    (t : Fin (((p - 1) - 1) + 1)) :
    removeIndex (removeIndex i v) (doubleRemoveEquiv i v t) = doubleRemoveTarget i v t := by
  change removeIndex (removeIndex i v) (doubleRemoveMap i v t) = _
  exact doubleRemoveMap_spec i v t

private lemma doubleRemoveEquiv_zero {p : ℕ} (i : Fin p) (v : Fin (p - 1)) :
    removeIndex (removeIndex i v) (doubleRemoveEquiv i v 0) = i :=
  doubleRemoveEquiv_spec i v 0

private lemma doubleRemoveEquiv_succ {p : ℕ} (i : Fin p) (v : Fin (p - 1))
    (w : Fin ((p - 1) - 1)) :
    removeIndex (removeIndex i v) (doubleRemoveEquiv i v w.succ) =
      removeIndex i (removeIndex v w) :=
  doubleRemoveEquiv_spec i v w.succ

private lemma removeIndex_succ_succ {m : ℕ} (v : Fin (m + 1)) (w : Fin m) :
    removeIndex v.succ w.succ = (removeIndex v w).succ := by
  apply Fin.ext; simp only [removeIndex_val, Fin.val_succ]; split_ifs <;> omega

private lemma prod_erase_succ_zero {m : ℕ} (v : Fin m) (g : Fin (m + 1) → ℝ) :
    (∏ u ∈ Finset.univ.erase v.succ, g u) = g 0 * ∏ w ∈ Finset.univ.erase v, g w.succ := by
  cases m with
  | zero => exact v.elim0
  | succ m =>
    rw [← prod_removeIndex v.succ g]
    change (∏ w : Fin (m + 1), g (removeIndex v.succ w)) = _
    rw [Fin.prod_univ_succ]; congr 1
    · congr 1; apply Fin.ext; rw [removeIndex_val]; simp
    · simp_rw [removeIndex_succ_succ]; exact prod_removeIndex v (fun u ↦ g u.succ)

private lemma prod_erase_double {p : ℕ} (i : Fin p) (v : Fin (p - 1)) (g : Fin p → ℝ) :
    g i * (∏ w ∈ Finset.univ.erase v, g (removeIndex i w)) =
      ∏ u ∈ Finset.univ.erase (removeIndex i v), g u := by
  rw [← prod_removeIndex v (fun w ↦ g (removeIndex i w))]
  have h1 : g i * (∏ w : Fin ((p - 1) - 1), g (removeIndex i (removeIndex v w))) =
      ∏ t : Fin (((p - 1) - 1) + 1), g (doubleRemoveTarget i v t) := by
    rw [Fin.prod_univ_succ]; rfl
  rw [h1]; simp_rw [← doubleRemoveEquiv_spec i v]
  rw [(doubleRemoveEquiv i v).prod_comp (fun u ↦ g (removeIndex (removeIndex i v) u)),
    prod_removeIndex]

private lemma kpBetaReal_tail_injective {p : ℕ} {α : Fin p → ℝ} (hα : IsATParams α)
    (n : Fin p → ℕ) (i : Fin p) :
    Function.Injective (kpBetaReal
      (fun v : Fin (p - 1) ↦ α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ))
      (removeEntry n i)) := by
  rintro ⟨v₁, s₁⟩ ⟨v₂, s₂⟩ h; simp only [kpBetaReal_apply] at h
  by_cases hv : v₁ = v₂
  · subst hv; exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))))
  · exfalso
    apply hα.sub_ne_intCast ((removeIndex i).injective.ne hv)
      ((s₁ : ℤ) - (n (removeIndex i v₁) : ℤ) - (s₂ : ℤ) + (n (removeIndex i v₂) : ℤ))
    push_cast; linarith

private lemma prod_sub_reflect_erase {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p) :
    (∏ v : Fin (p - 1), (ascPochhammer ℝ (n (removeIndex i v))).eval
        (α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ))) =
      (∏ v : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v))) *
        ∏ u ∈ Finset.univ.erase i, (ascPochhammer ℝ (n u)).eval (α u - α i) := by
  rw [← prod_removeIndex i (fun u ↦ (ascPochhammer ℝ (n u)).eval (α u - α i)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have h := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat
    (n (removeIndex i v)) (α (removeIndex i v) - α i)
  rwa [show 1 - (α (removeIndex i v) - α i) - (n (removeIndex i v) : ℝ) =
    α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ) by ring] at h

private lemma sign_prod_erase_eq {p : ℕ} {n : Fin p → ℕ} (i : Fin p) (v : Fin (p - 1))
    (hnq : 1 ≤ n (removeIndex i v)) :
    (∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v'))) *
        (-1 : ℝ) ^ (n (removeIndex i v) - 1) =
      -(∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) := by
  rw [← Finset.mul_prod_erase Finset.univ
    (fun v' : Fin (p - 1) ↦ (-1 : ℝ) ^ (n (removeIndex i v'))) (Finset.mem_univ v)]
  have hpow : (-1 : ℝ) ^ (n (removeIndex i v)) * (-1 : ℝ) ^ (n (removeIndex i v) - 1) = -1 := by
    rw [← pow_add, show n (removeIndex i v) + (n (removeIndex i v) - 1) =
      2 * (n (removeIndex i v) - 1) + 1 by omega, pow_add, pow_mul]; norm_num
  linear_combination (∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) * hpow

private lemma prod_cross_erase_eq {p : ℕ} (α : Fin p → ℝ) (n : Fin p → ℕ) (i : Fin p)
    (v : Fin (p - 1)) :
    (ascPochhammer ℝ (n i)).eval (α i - α (removeIndex i v)) *
        (∏ w ∈ Finset.univ.erase v, (ascPochhammer ℝ (n (removeIndex i w))).eval
          (α (removeIndex i v) + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ))) =
      (∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) *
        ∏ u ∈ Finset.univ.erase (removeIndex i v),
          (ascPochhammer ℝ (n u)).eval (α u - α (removeIndex i v)) := by
  have h1 : (∏ w ∈ Finset.univ.erase v, (ascPochhammer ℝ (n (removeIndex i w))).eval
        (α (removeIndex i v) + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ))) =
      (∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) *
        ∏ w ∈ Finset.univ.erase v, (ascPochhammer ℝ (n (removeIndex i w))).eval
          (α (removeIndex i w) - α (removeIndex i v)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
    have h := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat
      (n (removeIndex i w)) (α (removeIndex i w) - α (removeIndex i v))
    rwa [show 1 - (α (removeIndex i w) - α (removeIndex i v)) - (n (removeIndex i w) : ℝ) =
      α (removeIndex i v) + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ) by ring] at h
  rw [h1, ← mul_assoc,
    mul_comm ((ascPochhammer ℝ (n i)).eval _) (∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ _),
    mul_assoc,
    prod_erase_double i v (fun u ↦ (ascPochhammer ℝ (n u)).eval (α u - α (removeIndex i v)))]

private lemma prod_ascPochhammer_sub_erase_ne_zero {p : ℕ} {α : Fin p → ℝ}
    (hα : IsATParams α) (n : Fin p → ℕ) (i : Fin p) :
    (∏ u ∈ Finset.univ.erase i, (ascPochhammer ℝ (n u)).eval (α u - α i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun u hu ↦
    hα.ascPochhammer_sub_ne_zero (Finset.ne_of_mem_erase hu) (n u)

private lemma sign_prod_ne_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    (∏ w ∈ s, (-1 : ℝ) ^ (g w)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

private noncomputable def case1LowerEquiv {p : ℕ} (i : Fin p) (v : Fin (p - 1)) :
    Fin ((2 + ((p - 1) - 1)) + 1) ≃ Fin ((p - 1) + 1 + 1) where
  toFun := Fin.cases ((doubleRemoveEquiv i v 0).succ.succ)
    (Fin.addCases (Fin.cases 0 (fun _ ↦ (0 : Fin ((p - 1) + 1)).succ))
      (fun w ↦ (doubleRemoveEquiv i v w.succ).succ.succ))
  invFun := Fin.cases ((Fin.castAdd ((p - 1) - 1) 0).succ)
    (Fin.cases ((Fin.castAdd ((p - 1) - 1) ((0 : Fin 1).succ)).succ)
      (fun u ↦ Fin.cases 0 (fun w ↦ (Fin.natAdd 2 w).succ) ((doubleRemoveEquiv i v).symm u)))
  left_inv x := by
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · simp only [Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply]
    · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
      · rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨z', rfl⟩
        · simp only [Fin.cases_succ, Fin.addCases_left, Fin.cases_zero]
        · rw [Subsingleton.elim z' 0]
          simp only [Fin.cases_succ, Fin.addCases_left, Fin.cases_zero]
      · simp only [Fin.cases_succ, Fin.addCases_right, Equiv.symm_apply_apply]
  right_inv y := by
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y₁, rfl⟩
    · simp only [Fin.cases_zero, Fin.cases_succ, Fin.addCases_left]
    · rcases Fin.eq_zero_or_eq_succ y₁ with rfl | ⟨u, rfl⟩
      · simp only [Fin.cases_zero, Fin.cases_succ, Fin.addCases_left]
      · simp only [Fin.cases_succ]
        generalize ht : (doubleRemoveEquiv i v).symm u = t
        have hu : doubleRemoveEquiv i v t = u := ht ▸ (doubleRemoveEquiv i v).apply_symm_apply u
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨w, rfl⟩
        · simp only [Fin.cases_zero, ← hu]
        · simp only [Fin.cases_succ, Fin.addCases_right, ← hu]

private lemma case1_generalized_rev_eq {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    {j : ℕ} (hj : j + 1 < multiIndexNorm n) (i : Fin p) (v : Fin (p - 1)) :
    Hypergeometric.generalized
      (kpReformulatedUpper (-(n i : ℝ) + 1) ![α i + 1, α i + β + (j : ℝ) + 2]
        ![j, multiIndexNorm n - 2 - j]
        (fun w : Fin (p - 1) ↦ α i + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ))
        (removeEntry n i) v)
      (kpReformulatedLower ![α i + 1, α i + β + (j : ℝ) + 2] ![j, multiIndexNorm n - 2 - j]
        (fun w : Fin (p - 1) ↦ α i + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ))
        (removeEntry n i) v) 1 =
      Hypergeometric.generalized (jacobiPineiroIntegralUpper α β n j (removeIndex i v))
        (jacobiPineiroIntegralLower α β j (removeIndex i v)) 1 := by
  have hsub : ((multiIndexNorm n - 2 - j : ℕ) : ℝ) = (multiIndexNorm n : ℝ) - 2 - (j : ℝ) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (show (multiIndexNorm n - 2 - j) + (j + 2) =
      multiIndexNorm n by omega)
    push_cast at hc; linarith
  refine generalized_congr_reindex (liftSuccEquiv (case1LowerEquiv i v)) (case1LowerEquiv i v)
    (fun u ↦ ?_) (fun u ↦ ?_) 1
  · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨x, rfl⟩
    · simp [liftSuccEquiv]
    · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
      · dsimp only [liftSuccEquiv, case1LowerEquiv, Equiv.coe_fn_mk]
        simp only [Fin.cases_zero, Fin.cases_succ]
        rw [Fin.succ_zero_eq_one, kpReformulatedUpper_one,
          jacobiPineiroIntegralUpper_succ_succ_succ, doubleRemoveEquiv_zero, removeEntry_apply]
        ring
      · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
        · rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨z', rfl⟩
          · dsimp only [liftSuccEquiv, case1LowerEquiv, Equiv.coe_fn_mk]
            simp only [Fin.cases_succ, Fin.addCases_left, Fin.cases_zero]
            change _ = jacobiPineiroIntegralUpper α β n j (removeIndex i v) 1
            rw [kpReformulatedUpper_succ_succ_castAdd, kpTildeF_apply,
              jacobiPineiroIntegralUpper_one]
            simp only [Matrix.cons_val_zero, removeEntry_apply]; ring
          · rw [Subsingleton.elim z' 0]
            dsimp only [liftSuccEquiv, case1LowerEquiv, Equiv.coe_fn_mk]
            simp only [Fin.cases_succ, Fin.addCases_left]
            change _ = jacobiPineiroIntegralUpper α β n j (removeIndex i v) 2
            rw [kpReformulatedUpper_succ_succ_castAdd, kpTildeF_apply,
              jacobiPineiroIntegralUpper_two]
            simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
              removeEntry_apply, hsub]; ring
        · dsimp only [liftSuccEquiv, case1LowerEquiv, Equiv.coe_fn_mk]
          simp only [Fin.cases_succ, Fin.addCases_right]
          rw [kpReformulatedUpper_succ_succ_natAdd, jacobiPineiroIntegralUpper_succ_succ_succ,
            doubleRemoveEquiv_succ]; simp only [removeEntry_apply]; ring
  · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨y, rfl⟩
    · dsimp only [case1LowerEquiv, Equiv.coe_fn_mk]; simp only [Fin.cases_zero]
      rw [kpReformulatedLower_zero, jacobiPineiroIntegralLower_succ_succ,
        doubleRemoveEquiv_zero, removeEntry_apply]; ring
    · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
      · rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨z', rfl⟩
        · dsimp only [case1LowerEquiv, Equiv.coe_fn_mk]
          simp only [Fin.cases_succ, Fin.addCases_left, Fin.cases_zero]
          rw [kpReformulatedLower_succ_castAdd, kpTildeF_apply, jacobiPineiroIntegralLower_zero]
          simp only [Matrix.cons_val_zero, removeEntry_apply]; ring
        · rw [Subsingleton.elim z' 0]; dsimp only [case1LowerEquiv, Equiv.coe_fn_mk]
          simp only [Fin.cases_succ, Fin.addCases_left]
          change _ = jacobiPineiroIntegralLower α β j (removeIndex i v) 1
          rw [kpReformulatedLower_succ_castAdd, kpTildeF_apply, jacobiPineiroIntegralLower_one]
          simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
            removeEntry_apply]; ring
      · dsimp only [case1LowerEquiv, Equiv.coe_fn_mk]
        simp only [Fin.cases_succ, Fin.addCases_right]
        rw [kpReformulatedLower_succ_natAdd, jacobiPineiroIntegralLower_succ_succ,
          doubleRemoveEquiv_succ]; simp only [removeEntry_apply]; ring

/-- Sub-maximal hypergeometric reduction (`j + 1 < multiIndexNorm n`) in the proof of Theorem 2:
applying the block-reversed Karp--Prilepkina summation formula expresses the `i`-th hypergeometric
term as the negative sum of the remaining `q ≠ i` hypergeometric terms. -/
theorem jacobiPineiroHypergeomTerm_eq_neg_sum_erase {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn : ∀ k : Fin p, 0 < n k) (i : Fin p)
    {j : ℕ} (hj : j + 1 < multiIndexNorm n) :
    jacobiPineiroHypergeomTerm α β n j i =
      -∑ q ∈ Finset.univ.erase i, jacobiPineiroHypergeomTerm α β n j q := by
  let a : ℝ := -(n i : ℝ) + 1
  let f : Fin 2 → ℝ := ![α i + 1, α i + β + (j : ℝ) + 2]
  let m : Fin 2 → ℕ := ![j, multiIndexNorm n - 2 - j]
  let b : Fin (p - 1) → ℝ := fun v ↦ α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ)
  let k : Fin (p - 1) → ℕ := removeEntry n i
  have hsub : ((multiIndexNorm n - 2 - j : ℕ) : ℝ) = (multiIndexNorm n : ℝ) - 2 - (j : ℝ) := by
    have hc := congrArg (Nat.cast (R := ℝ)) (show (multiIndexNorm n - 2 - j) + (j + 2) =
      multiIndexNorm n by omega)
    push_cast at hc; linarith
  have hlhs : Hypergeometric.generalized
        (jacobiPineiroIntegralUpper α β n j i) (jacobiPineiroIntegralLower α β j i) 1 =
      Hypergeometric.generalized (kpUpperReal a f m b) (kpLowerReal f b k) 1 := by
    have hu_eq : p - 1 + 1 + 1 + 1 = 2 + (p - 1) + 1 := by omega
    have hl_eq : p - 1 + 1 + 1 = 2 + (p - 1) := by omega
    refine generalized_congr_reindex (finCongr hu_eq) (finCongr hl_eq) (fun u ↦ ?_) (fun u ↦ ?_) 1
    · refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ Fin.cases ?_ (fun v ↦ ?_) u₂) u₁) u
      · rw [show finCongr hu_eq 0 = 0 by ext; simp]; simp [a]
      · rw [show finCongr hu_eq (Fin.succ 0) = (Fin.castAdd (p - 1) 0).succ by ext; simp]
        change jacobiPineiroIntegralUpper α β n j i 1 = _
        rw [jacobiPineiroIntegralUpper_one, kpUpperReal_succ, Fin.append_left]
        simp only [f, m, Matrix.cons_val_zero]; ring
      · rw [show finCongr hu_eq (Fin.succ 0).succ = (Fin.castAdd (p - 1) 1).succ by ext; simp]
        change jacobiPineiroIntegralUpper α β n j i 2 = _
        rw [jacobiPineiroIntegralUpper_two, kpUpperReal_succ, Fin.append_left]
        simp only [f, m, Matrix.cons_val_one, Matrix.cons_val_zero, hsub]; ring
      · rw [show finCongr hu_eq v.succ.succ.succ = (Fin.natAdd 2 v).succ by ext; simp; omega,
          jacobiPineiroIntegralUpper_succ_succ_succ, kpUpperReal_succ, Fin.append_right]
    · refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun v ↦ ?_) u₁) u
      · rw [show finCongr hl_eq 0 = Fin.castAdd (p - 1) 0 by ext; simp]; simp [f]
      · rw [show finCongr hl_eq (Fin.succ 0) = Fin.castAdd (p - 1) 1 by ext; simp]
        change jacobiPineiroIntegralLower α β j i 1 = _; simp [f]
      · rw [show finCongr hl_eq v.succ.succ = Fin.natAdd 2 v by ext; simp; omega,
          jacobiPineiroIntegralLower_succ_succ, kpLowerReal_natAdd]
        simp only [b, k, removeEntry_apply]; ring
  have hk_pos : ∀ v : Fin (p - 1), 0 < k v := fun v ↦ by
    dsimp only [k]; rw [removeEntry_apply]; exact hn (removeIndex i v)
  have hf_ne : ∀ r_idx : Fin 2, ∀ u : ℕ, f r_idx + (u : ℝ) ≠ 0 := fun r_idx u ↦ by
    fin_cases r_idx <;> dsimp only [Fin.zero_eta, Fin.mk_one, f] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linarith [hα.neg_one_lt i, Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) u]
  have hb_ne : ∀ v : Fin (p - 1), ∀ u : ℕ, b v + (u : ℝ) ≠ 0 := fun v u ↦ by
    dsimp only [b]
    rw [show α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ) + (u : ℝ) =
      α i - α (removeIndex i v) + (((1 + u : ℤ) - (n (removeIndex i v) : ℤ) : ℤ) : ℝ) by
      push_cast; ring]
    exact hα.sub_add_int_ne_zero (removeIndex_ne i v).symm _
  have ha_ne : ∀ u : ℕ, 1 - a ≠ -(u : ℝ) := fun u hc ↦ by
    dsimp only [a] at hc; linarith [Nat.cast_pos (α := ℝ).mpr (hn i), Nat.cast_nonneg (α := ℝ) u]
  have hrev_ne : ∀ v : Fin (p - 1), ∀ r_idx : Fin 2,
      (ascPochhammer ℝ (k v - 1)).eval (kpTildeF f m b k v r_idx - (m r_idx : ℝ)) ≠ 0 := by
    intro v r_idx; fin_cases r_idx <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      rw [kpTildeF_apply] <;> dsimp only [f, b, k]
    · simp only [Matrix.cons_val_zero, removeEntry_apply]
      rw [show α i + 1 - (α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ)) + 1 -
          (n (removeIndex i v) : ℝ) + (m 0 : ℝ) - (m 0 : ℝ) = α (removeIndex i v) + 1 by ring]
      exact ascPochhammer_ne_zero_of_pos (hα.add_one_pos (removeIndex i v)) _
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, removeEntry_apply]
      rw [show α i + β + (j : ℝ) + 2 -
          (α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ)) + 1 -
          (n (removeIndex i v) : ℝ) + (m 1 : ℝ) - (m 1 : ℝ) =
          α (removeIndex i v) + β + (j : ℝ) + 2 by ring]
      exact ascPochhammer_ne_zero_of_pos
        (by linarith [hα.neg_one_lt (removeIndex i v), Nat.cast_nonneg (α := ℝ) j]) _
  have hconv : 0 < (multiIndexNorm k : ℝ) - a - (multiIndexNorm m : ℝ) := by
    have hk_norm : (multiIndexNorm k : ℝ) + (n i : ℝ) = (multiIndexNorm n : ℝ) := by
      exact_mod_cast multiIndexNorm_removeEntry_add n i
    have hm_norm : (multiIndexNorm m : ℝ) = (multiIndexNorm n : ℝ) - 2 := by
      dsimp only [m]; rw [multiIndexNorm_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add, hsub]; ring
    dsimp only [a]; linarith
  rw [jacobiPineiroHypergeomTerm_apply, hlhs,
    karpPrilepkina_reformulated_real a f m b k hk_pos (kpBetaReal_tail_injective hα n i)
      hf_ne hb_ne ha_ne hrev_ne hconv,
    ← sum_removeIndex i (jacobiPineiroHypergeomTerm α β n j), ← Finset.sum_neg_distrib,
    ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [case1_generalized_rev_eq α β n hj i v, jacobiPineiroHypergeomTerm_apply,
    neg_mul_eq_neg_mul, ← mul_assoc]
  congr 1
  let q := removeIndex i v
  have hni1 : 1 ≤ n i := hn i
  have hnq1 : 1 ≤ n q := hn q
  have hG1a : Real.Gamma (1 - a) = ((n i - 1)! : ℝ) := by
    rw [show 1 - a = ((n i - 1 : ℕ) : ℝ) + 1 by
      dsimp only [a]; rw [Nat.cast_sub hni1, Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  have hαij2_pos : 0 < α i + β + (j : ℝ) + 2 := by
    linarith [hα.neg_one_lt i, Nat.cast_nonneg (α := ℝ) j]
  have hαqj2_pos : 0 < α q + β + (j : ℝ) + 2 := by
    linarith [hα.neg_one_lt q, Nat.cast_nonneg (α := ℝ) j]
  have hGαi_top : Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) =
      Real.Gamma (α i + β + (j : ℝ) + 2) *
        (ascPochhammer ℝ (multiIndexNorm n - 2 - j)).eval (α i + β + (j : ℝ) + 2) := by
    rw [show α i + β + (multiIndexNorm n : ℝ) =
      (α i + β + (j : ℝ) + 2) + ((multiIndexNorm n - 2 - j : ℕ) : ℝ) by rw [hsub]; ring,
      real_gamma_add_natCast_of_pos hαij2_pos]
  have hGαq_top : Real.Gamma (α q + β + (multiIndexNorm n : ℝ)) =
      Real.Gamma (α q + β + (j : ℝ) + 2) *
        (ascPochhammer ℝ (multiIndexNorm n - 2 - j)).eval (α q + β + (j : ℝ) + 2) := by
    rw [show α q + β + (multiIndexNorm n : ℝ) =
      (α q + β + (j : ℝ) + 2) + ((multiIndexNorm n - 2 - j : ℕ) : ℝ) by rw [hsub]; ring,
      real_gamma_add_natCast_of_pos hαqj2_pos]
  have hsub_iq_nz : ∀ u : ℕ, α i - α q + (u : ℝ) ≠ 0 :=
    hα.sub_add_nat_ne_zero (removeIndex_ne i v).symm
  have hGb_num : Real.Gamma (b v + (k v : ℝ) - 1) = Real.Gamma (α i - α q) := by
    congr 1; dsimp only [b, k, q]; rw [removeEntry_apply]; ring
  have hGb_den : Real.Gamma (b v + (k v : ℝ) - a) =
      Real.Gamma (α i - α q) * (ascPochhammer ℝ (n i)).eval (α i - α q) := by
    rw [show b v + (k v : ℝ) - a = (α i - α q) + (n i : ℝ) by
      dsimp only [b, k, a, q]; rw [removeEntry_apply]; ring,
      real_gamma_add_natCast (α i - α q) (n i) hsub_iq_nz]
  have hb_prod : (∏ v' : Fin (p - 1), (ascPochhammer ℝ (k v')).eval (b v')) =
      (∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v'))) *
        ∏ u ∈ Finset.univ.erase i, (ascPochhammer ℝ (n u)).eval (α u - α i) := by
    simp only [b, k, removeEntry_apply]; exact prod_sub_reflect_erase α n i
  have hp_iq_ne : (ascPochhammer ℝ (n i)).eval (α i - α q) ≠ 0 :=
    hα.ascPochhammer_sub_ne_zero (removeIndex_ne i v).symm (n i)
  have hcross_div : (∏ w ∈ Finset.univ.erase v,
        (ascPochhammer ℝ (k w)).eval (b w - b v - (k v : ℝ) + 1)) =
      ((∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) *
        ∏ u ∈ Finset.univ.erase q, (ascPochhammer ℝ (n u)).eval (α u - α q)) /
        (ascPochhammer ℝ (n i)).eval (α i - α q) := by
    refine eq_div_of_mul_eq hp_iq_ne ?_
    rw [mul_comm, show (∏ w ∈ Finset.univ.erase v,
          (ascPochhammer ℝ (k w)).eval (b w - b v - (k v : ℝ) + 1)) =
        ∏ w ∈ Finset.univ.erase v, (ascPochhammer ℝ (n (removeIndex i w))).eval
          (α q + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ)) from
      Finset.prod_congr rfl fun w _ ↦ by
        dsimp only [b, k, q]; rw [removeEntry_apply, removeEntry_apply]; congr 1; ring]
    exact prod_cross_erase_eq α n i v
  have hf_prod : (∏ j_idx : Fin 2, (ascPochhammer ℝ (m j_idx)).eval (f j_idx)) =
      (ascPochhammer ℝ j).eval (α i + 1) *
        (ascPochhammer ℝ (multiIndexNorm n - 2 - j)).eval (α i + β + (j : ℝ) + 2) :=
    Fin.prod_univ_two _
  have htilde_prod : (∏ j_idx : Fin 2,
        (ascPochhammer ℝ (m j_idx)).eval (kpTildeF f m b k v j_idx - (m j_idx : ℝ))) =
      (ascPochhammer ℝ j).eval (α q + 1) *
        (ascPochhammer ℝ (multiIndexNorm n - 2 - j)).eval (α q + β + (j : ℝ) + 2) := by
    rw [Fin.prod_univ_two]; dsimp only [f, m, b, k, q]
    simp only [kpTildeF_apply, Matrix.cons_val_zero, Matrix.cons_val_one, removeEntry_apply]
    congr 1 <;> congr 1 <;> ring
  have hp_ei := prod_ascPochhammer_sub_erase_ne_zero hα n i
  have hp_eq := prod_ascPochhammer_sub_erase_ne_zero hα n q
  have hsw_ne := sign_prod_ne_zero (Finset.univ.erase v) (fun w ↦ n (removeIndex i w))
  have hfni_ne : (((n i - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n i - 1).factorial_ne_zero
  have hfnq_ne : (((n q - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n q - 1).factorial_ne_zero
  have hGij_ne := ne_of_gt (Real.Gamma_pos_of_pos hαij2_pos)
  have hGqj_ne := ne_of_gt (Real.Gamma_pos_of_pos hαqj2_pos)
  have hp0_ne := ascPochhammer_ne_zero_of_pos (hα.add_one_pos i) j
  have hp1_ne := ascPochhammer_ne_zero_of_pos hαij2_pos (multiIndexNorm n - 2 - j)
  have hGsub_ne := real_gamma_ne_zero hsub_iq_nz
  have hkv_eq : k v = n q := removeEntry_apply n i v
  dsimp only [q] at *
  rw [hG1a, hGαi_top, hGαq_top, hGb_num, hGb_den, hb_prod, hf_prod, htilde_prod, hcross_div,
    hkv_eq]
  field_simp [hp_ei, hp_eq, hp_iq_ne, hsw_ne, hfni_ne, hfnq_ne, hGij_ne, hGqj_ne, hp0_ne, hp1_ne,
    hGsub_ne]
  linear_combination
    ((ascPochhammer ℝ j).eval (α (removeIndex i v) + 1) *
      (ascPochhammer ℝ (multiIndexNorm n - 2 - j)).eval (α (removeIndex i v) + β + (j : ℝ) + 2)) *
      sign_prod_erase_eq i v hnq1

private noncomputable def case2LowerEquiv {m : ℕ} (i : Fin (m + 2)) (v : Fin (m + 1)) :
    Fin ((1 + (m + 1)) + 1) ≃ Fin ((m + 1) + 1 + 1) where
  toFun := Fin.cases ((doubleRemoveEquiv i v 0).succ.succ)
    (Fin.addCases (fun _ ↦ 0)
      (Fin.cases ((0 : Fin (m + 2)).succ) (fun w' ↦ (doubleRemoveEquiv i v w'.succ).succ.succ)))
  invFun := Fin.cases ((Fin.castAdd (m + 1) 0).succ)
    (Fin.cases ((Fin.natAdd 1 0).succ)
      (fun u ↦ Fin.cases 0 (fun w' ↦ (Fin.natAdd 1 w'.succ).succ)
        ((doubleRemoveEquiv i v).symm u)))
  left_inv x := by
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · simp only [Fin.cases_zero, Fin.cases_succ, Equiv.symm_apply_apply]
    · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
      · rw [Subsingleton.elim z 0]; simp only [Fin.cases_succ, Fin.addCases_left, Fin.cases_zero]
      · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
        · simp only [Fin.cases_succ, Fin.addCases_right, Fin.cases_zero]
        · simp only [Fin.cases_succ, Fin.addCases_right, Equiv.symm_apply_apply]
  right_inv y := by
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨y₁, rfl⟩
    · simp only [Fin.cases_zero, Fin.cases_succ, Fin.addCases_left]
    · rcases Fin.eq_zero_or_eq_succ y₁ with rfl | ⟨u, rfl⟩
      · simp only [Fin.cases_zero, Fin.cases_succ, Fin.addCases_right]
      · simp only [Fin.cases_succ]
        generalize ht : (doubleRemoveEquiv i v).symm u = t
        have hu : doubleRemoveEquiv i v t = u := ht ▸ (doubleRemoveEquiv i v).apply_symm_apply u
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨w', rfl⟩
        · simp only [Fin.cases_zero, ← hu]
        · simp only [Fin.cases_succ, Fin.addCases_right, ← hu]

private lemma case2_generalized_rev_eq {p : ℕ} (α : Fin p → ℝ) (β : ℝ) (n : Fin p → ℕ)
    {j : ℕ} (hj : j + 1 = multiIndexNorm n) (i : Fin p) (v : Fin (p - 1)) :
    Hypergeometric.generalized
      (kpReformulatedUpper (-(n i : ℝ) + 1) ![α i + 1] ![j]
        (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
          (fun w : Fin (p - 1) ↦ α i + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ)))
        (Fin.cons 1 (removeEntry n i)) v.succ)
      (kpReformulatedLower ![α i + 1] ![j]
        (Fin.cons (α i + β + (multiIndexNorm n : ℝ))
          (fun w : Fin (p - 1) ↦ α i + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ)))
        (Fin.cons 1 (removeEntry n i)) v.succ) 1 =
      Hypergeometric.generalized (jacobiPineiroIntegralUpper α β n j (removeIndex i v))
        (jacobiPineiroIntegralLower α β j (removeIndex i v)) 1 := by
  cases p with
  | zero => exact i.elim0
  | succ p₀ =>
    cases p₀ with
    | zero => exact v.elim0
    | succ m =>
      have hj_cast : (multiIndexNorm n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj.symm
      have hrem0 : removeIndex v.succ (0 : Fin (m + 1)) = 0 := by
        apply Fin.ext; rw [removeIndex_val]; simp
      refine generalized_congr_reindex (liftSuccEquiv (case2LowerEquiv i v)) (case2LowerEquiv i v)
        (fun u ↦ ?_) (fun u ↦ ?_) 1
      · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨x, rfl⟩
        · simp [liftSuccEquiv]
        · rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
          · dsimp only [liftSuccEquiv, case2LowerEquiv, Equiv.coe_fn_mk]
            simp only [Fin.cases_zero, Fin.cases_succ]
            rw [Fin.succ_zero_eq_one, kpReformulatedUpper_one,
              jacobiPineiroIntegralUpper_succ_succ_succ, doubleRemoveEquiv_zero]
            simp only [Fin.cons_succ, removeEntry_apply]; ring
          · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
            · rw [Subsingleton.elim z 0]
              dsimp only [liftSuccEquiv, case2LowerEquiv, Equiv.coe_fn_mk]
              simp only [Fin.cases_succ, Fin.addCases_left]
              change _ = jacobiPineiroIntegralUpper α β n j (removeIndex i v) 1
              erw [kpReformulatedUpper_succ_succ_castAdd]
              rw [kpTildeF_apply, jacobiPineiroIntegralUpper_one]
              simp only [Matrix.cons_val_zero, Fin.cons_succ, removeEntry_apply]; ring
            · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
              · dsimp only [liftSuccEquiv, case2LowerEquiv, Equiv.coe_fn_mk]
                simp only [Fin.cases_succ, Fin.addCases_right, Fin.cases_zero]
                change _ = jacobiPineiroIntegralUpper α β n j (removeIndex i v) 2
                rw [kpReformulatedUpper_succ_succ_natAdd, hrem0, jacobiPineiroIntegralUpper_two]
                simp only [Fin.cons_zero, Fin.cons_succ, removeEntry_apply]; ring
              · dsimp only [liftSuccEquiv, case2LowerEquiv, Equiv.coe_fn_mk]
                simp only [Fin.cases_succ, Fin.addCases_right]
                rw [kpReformulatedUpper_succ_succ_natAdd, removeIndex_succ_succ,
                  jacobiPineiroIntegralUpper_succ_succ_succ, doubleRemoveEquiv_succ]
                simp only [Fin.cons_succ, removeEntry_apply]; ring
      · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨y, rfl⟩
        · dsimp only [case2LowerEquiv, Equiv.coe_fn_mk]; simp only [Fin.cases_zero]
          rw [kpReformulatedLower_zero, jacobiPineiroIntegralLower_succ_succ,
            doubleRemoveEquiv_zero]
          simp only [Fin.cons_succ, removeEntry_apply]; ring
        · refine Fin.addCases (fun z ↦ ?_) (fun w ↦ ?_) y
          · rw [Subsingleton.elim z 0]; dsimp only [case2LowerEquiv, Equiv.coe_fn_mk]
            simp only [Fin.cases_succ, Fin.addCases_left]
            erw [kpReformulatedLower_succ_castAdd]
            rw [kpTildeF_apply, jacobiPineiroIntegralLower_zero]
            simp only [Matrix.cons_val_zero, Fin.cons_succ, removeEntry_apply]; ring
          · rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
            · dsimp only [case2LowerEquiv, Equiv.coe_fn_mk]
              simp only [Fin.cases_succ, Fin.addCases_right, Fin.cases_zero]
              change _ = jacobiPineiroIntegralLower α β j (removeIndex i v) 1
              rw [kpReformulatedLower_succ_natAdd, hrem0, jacobiPineiroIntegralLower_one]
              simp only [Fin.cons_zero, Fin.cons_succ, removeEntry_apply, Nat.cast_one, hj_cast]
              ring
            · dsimp only [case2LowerEquiv, Equiv.coe_fn_mk]
              simp only [Fin.cases_succ, Fin.addCases_right]
              rw [kpReformulatedLower_succ_natAdd, removeIndex_succ_succ,
                jacobiPineiroIntegralLower_succ_succ, doubleRemoveEquiv_succ]
              simp only [Fin.cons_succ, removeEntry_apply]; ring

/-- Top-degree hypergeometric reduction (`j + 1 = multiIndexNorm n`) in the proof of Theorem 2:
introducing the additional block `(b_0, k_0) = (α_i + β + |n|, 1)` in the block-reversed
Karp--Prilepkina summation formula produces the exact normalization constant minus the sum of the
remaining `q ≠ i` hypergeometric terms. -/
theorem jacobiPineiroHypergeomTerm_top_eq_sub_sum_erase {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn : ∀ k : Fin p, 0 < n k) (i : Fin p)
    (hpos : 0 < α i + β + (multiIndexNorm n : ℝ))
    {j : ℕ} (hj : j + 1 = multiIndexNorm n) :
    jacobiPineiroHypergeomTerm α β n j i =
      (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1) /
          ∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) -
        ∑ q ∈ Finset.univ.erase i, jacobiPineiroHypergeomTerm α β n j q := by
  have hpos_all : ∀ u : Fin p, 0 < α u + β + (multiIndexNorm n : ℝ) := fun u ↦ by
    by_cases hui : u = i
    · rwa [hui]
    · have hp2 : 2 ≤ p := by
        have hne : (u : ℕ) ≠ (i : ℕ) := fun h ↦ hui (Fin.ext h)
        have := i.isLt; have := u.isLt; omega
      linarith [hα.neg_one_lt u,
        Nat.ofNat_le_cast (α := ℝ).mpr (two_le_multiIndexNorm_of_two_le hp2 hn)]
  let a : ℝ := -(n i : ℝ) + 1
  let f : Fin 1 → ℝ := ![α i + 1]
  let m : Fin 1 → ℕ := ![j]
  let b : Fin ((p - 1) + 1) → ℝ := Fin.cons (α i + β + (multiIndexNorm n : ℝ))
    (fun v ↦ α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ))
  let k : Fin ((p - 1) + 1) → ℕ := Fin.cons 1 (removeEntry n i)
  have hj_cast : (multiIndexNorm n : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hj.symm
  have hj_sub : multiIndexNorm n - 1 = j := by omega
  have hlhs : Hypergeometric.generalized
        (jacobiPineiroIntegralUpper α β n j i) (jacobiPineiroIntegralLower α β j i) 1 =
      Hypergeometric.generalized (kpUpperReal a f m b) (kpLowerReal f b k) 1 := by
    have hu_eq : p - 1 + 1 + 1 + 1 = 1 + ((p - 1) + 1) + 1 := by omega
    have hl_eq : p - 1 + 1 + 1 = 1 + ((p - 1) + 1) := by omega
    refine generalized_congr_reindex (finCongr hu_eq) (finCongr hl_eq) (fun u ↦ ?_) (fun u ↦ ?_) 1
    · refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun u₂ ↦ Fin.cases ?_ (fun v ↦ ?_) u₂) u₁) u
      · rw [show finCongr hu_eq 0 = 0 by ext; simp]; simp [a]
      · rw [show finCongr hu_eq (Fin.succ 0) = (Fin.castAdd ((p - 1) + 1) 0).succ by ext; simp]
        change jacobiPineiroIntegralUpper α β n j i 1 = _
        rw [jacobiPineiroIntegralUpper_one, kpUpperReal_succ, Fin.append_left]
        simp only [f, m, Matrix.cons_val_zero]; ring
      · rw [show finCongr hu_eq (Fin.succ 0).succ = (Fin.natAdd 1 0).succ by ext; simp]
        change jacobiPineiroIntegralUpper α β n j i 2 = _; simp [b]
      · rw [show finCongr hu_eq v.succ.succ.succ = (Fin.natAdd 1 v.succ).succ by ext; simp; omega,
          jacobiPineiroIntegralUpper_succ_succ_succ, kpUpperReal_succ, Fin.append_right]; simp [b]
    · refine Fin.cases ?_ (fun u₁ ↦ Fin.cases ?_ (fun v ↦ ?_) u₁) u
      · rw [show finCongr hl_eq 0 = Fin.castAdd ((p - 1) + 1) 0 by ext; simp]; simp [f]
      · rw [show finCongr hl_eq (Fin.succ 0) = Fin.natAdd 1 0 by ext; simp]
        change jacobiPineiroIntegralLower α β j i 1 = _
        rw [jacobiPineiroIntegralLower_one, kpLowerReal_natAdd]
        simp only [b, k, Fin.cons_zero, Nat.cast_one, hj_cast]; ring
      · rw [show finCongr hl_eq v.succ.succ = Fin.natAdd 1 v.succ by ext; simp; omega,
          jacobiPineiroIntegralLower_succ_succ, kpLowerReal_natAdd]
        simp only [b, k, Fin.cons_succ, removeEntry_apply]; ring
  have hk_pos : ∀ q_idx : Fin ((p - 1) + 1), 0 < k q_idx :=
    Fin.cases Nat.one_pos fun v ↦ by
      dsimp only [k]; simp only [Fin.cons_succ, removeEntry_apply]; exact hn (removeIndex i v)
  have h0_ne_succ : ∀ (s₀ : Fin (k 0)) (v : Fin (p - 1)) (s : Fin (k v.succ)),
      kpBetaReal b k ⟨0, s₀⟩ ≠ kpBetaReal b k ⟨v.succ, s⟩ := fun s₀ v s h ↦ by
    have hs₀ : (s₀ : ℕ) = 0 := by have h1 := s₀.isLt; simp only [k, Fin.cons_zero] at h1; omega
    have hs : ((s : ℕ) : ℝ) + 1 ≤ (n (removeIndex i v) : ℝ) := by
      exact_mod_cast (show (s : ℕ) < n (removeIndex i v) by
        simpa [k, removeEntry_apply] using s.isLt)
    have hnorm2 : (2 : ℝ) ≤ (multiIndexNorm n : ℝ) :=
      Nat.ofNat_le_cast.mpr (two_le_multiIndexNorm_of_two_le (by have := v.isLt; omega) hn)
    simp only [kpBetaReal_apply, b, Fin.cons_zero, Fin.cons_succ, hs₀, Nat.cast_zero,
      add_zero] at h
    linarith [hα.neg_one_lt (removeIndex i v)]
  have hβ_inj : Function.Injective (kpBetaReal b k) := by
    rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    rcases Fin.eq_zero_or_eq_succ q₁ with rfl | ⟨v₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ q₂ with rfl | ⟨v₂, rfl⟩
    · exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) s₁ s₂))
    · exact absurd h (h0_ne_succ s₁ v₂ s₂)
    · exact absurd h.symm (h0_ne_succ s₂ v₁ s₁)
    · rcases Sigma.mk.inj_iff.mp (kpBetaReal_tail_injective hα n i (a₁ := ⟨v₁, s₁⟩)
        (a₂ := ⟨v₂, s₂⟩) (by simpa [kpBetaReal_apply, b, k] using h)) with ⟨rfl, hs⟩
      rcases eq_of_heq hs with rfl; rfl
  have hf_ne : ∀ r_idx : Fin 1, ∀ u : ℕ, f r_idx + (u : ℝ) ≠ 0 := fun r_idx u ↦ by
    fin_cases r_idx; dsimp only [Fin.zero_eta, f]; simp only [Matrix.cons_val_zero]
    linarith [hα.neg_one_lt i, Nat.cast_nonneg (α := ℝ) u]
  have hb_ne : ∀ q_idx : Fin ((p - 1) + 1), ∀ u : ℕ, b q_idx + (u : ℝ) ≠ 0 :=
    Fin.cases (fun u ↦ by
      dsimp only [b]; simp only [Fin.cons_zero]; linarith [Nat.cast_nonneg (α := ℝ) u])
      fun v u ↦ by
        dsimp only [b]; simp only [Fin.cons_succ]
        rw [show α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ) + (u : ℝ) =
          α i - α (removeIndex i v) + (((1 + u : ℤ) - (n (removeIndex i v) : ℤ) : ℤ) : ℝ) by
          push_cast; ring]
        exact hα.sub_add_int_ne_zero (removeIndex_ne i v).symm _
  have ha_ne : ∀ u : ℕ, 1 - a ≠ -(u : ℝ) := fun u hc ↦ by
    dsimp only [a] at hc; linarith [Nat.cast_pos (α := ℝ).mpr (hn i), Nat.cast_nonneg (α := ℝ) u]
  have hrev_ne : ∀ q_idx : Fin ((p - 1) + 1), ∀ r_idx : Fin 1,
      (ascPochhammer ℝ (k q_idx - 1)).eval (kpTildeF f m b k q_idx r_idx - (m r_idx : ℝ)) ≠ 0 :=
    Fin.cases (fun _ ↦ by simp [k]) fun v r_idx ↦ by
      fin_cases r_idx; dsimp only [Fin.zero_eta]; rw [kpTildeF_apply]; dsimp only [f, b, k]
      simp only [Matrix.cons_val_zero, Fin.cons_succ, removeEntry_apply]
      rw [show α i + 1 - (α i + 1 - α (removeIndex i v) - (n (removeIndex i v) : ℝ)) + 1 -
          (n (removeIndex i v) : ℝ) + (m 0 : ℝ) - (m 0 : ℝ) = α (removeIndex i v) + 1 by ring]
      exact ascPochhammer_ne_zero_of_pos (hα.add_one_pos (removeIndex i v)) _
  have hconv : 0 < (multiIndexNorm k : ℝ) - a - (multiIndexNorm m : ℝ) := by
    have hrem : (multiIndexNorm (removeEntry n i) : ℝ) + (n i : ℝ) = (multiIndexNorm n : ℝ) := by
      exact_mod_cast multiIndexNorm_removeEntry_add n i
    have hk_norm : (multiIndexNorm k : ℝ) = 1 + ((multiIndexNorm n : ℝ) - (n i : ℝ)) := by
      dsimp only [k]; rw [multiIndexNorm_def, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, Nat.cast_add, Nat.cast_one]; rw [← multiIndexNorm_def]; linarith
    have hm_norm : (multiIndexNorm m : ℝ) = (j : ℝ) := by dsimp only [m]; simp [multiIndexNorm_def]
    dsimp only [a]; linarith
  rw [show (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1) /
          ∏ u : Fin p, (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ))) -
        ∑ q ∈ Finset.univ.erase i, jacobiPineiroHypergeomTerm α β n j q =
      (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1) /
          ∏ u : Fin p, (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ))) +
        ∑ v : Fin (p - 1), -jacobiPineiroHypergeomTerm α β n j (removeIndex i v) by
      rw [← sum_removeIndex i (jacobiPineiroHypergeomTerm α β n j), Finset.sum_neg_distrib,
        sub_eq_add_neg],
    jacobiPineiroHypergeomTerm_apply, hlhs,
    karpPrilepkina_reformulated_real a f m b k hk_pos hβ_inj hf_ne hb_ne ha_ne hrev_ne hconv,
    Fin.sum_univ_succ, ← mul_assoc, ← mul_assoc, mul_add, Finset.mul_sum]
  have hG1a : Real.Gamma (1 - a) = ((n i - 1)! : ℝ) := by
    rw [show 1 - a = ((n i - 1 : ℕ) : ℝ) + 1 by
      dsimp only [a]; rw [Nat.cast_sub (hn i), Nat.cast_one]; ring, Real.Gamma_nat_eq_factorial]
  have hGαi_succ : Real.Gamma (α i + β + (j : ℝ) + 2) =
      (α i + β + (multiIndexNorm n : ℝ)) * Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) := by
    rw [show α i + β + (j : ℝ) + 2 = (α i + β + (multiIndexNorm n : ℝ)) + 1 by
      rw [hj_cast]; ring, Real.Gamma_add_one (ne_of_gt hpos)]
  have hb_prod : (∏ q_idx : Fin ((p - 1) + 1), (ascPochhammer ℝ (k q_idx)).eval (b q_idx)) =
      (α i + β + (multiIndexNorm n : ℝ)) *
        ((∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v'))) *
          ∏ u ∈ Finset.univ.erase i, (ascPochhammer ℝ (n u)).eval (α u - α i)) := by
    rw [Fin.prod_univ_succ]
    simp only [b, k, Fin.cons_zero, Fin.cons_succ, removeEntry_apply, ascPochhammer_one, eval_X]
    rw [prod_sub_reflect_erase α n i]
  have hp_ei := prod_ascPochhammer_sub_erase_ne_zero hα n i
  have hfni_ne : (((n i - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n i - 1).factorial_ne_zero
  have hp_fi0_ne := ascPochhammer_ne_zero_of_pos (hα.add_one_pos i) j
  have hpos_ne : α i + β + (multiIndexNorm n : ℝ) ≠ 0 := ne_of_gt hpos
  have hGpos_ne := ne_of_gt (Real.Gamma_pos_of_pos hpos)
  have hout_eq :
      ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) * (ascPochhammer ℝ j).eval (α i + 1)) /
          (((n i - 1)! : ℝ) *
            (∏ u ∈ Finset.univ.erase i, (ascPochhammer ℝ (n u)).eval (α u - α i)) *
            Real.Gamma (α i + β + (j : ℝ) + 2))) *
        Real.Gamma (1 - a) *
        ((∏ q_idx : Fin ((p - 1) + 1), (ascPochhammer ℝ (k q_idx)).eval (b q_idx)) /
          (∏ j_idx : Fin 1, (ascPochhammer ℝ (m j_idx)).eval (f j_idx))) =
      ∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v')) := by
    rw [hG1a, hGαi_succ, hb_prod, Fin.prod_univ_one]
    dsimp only [f, m]; simp only [Matrix.cons_val_zero]
    field_simp [hp_ei, hfni_ne, hp_fi0_ne, hpos_ne, hGpos_ne]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun v _ ↦ ?_)
  · rw [hout_eq]
    have hgen0 : Hypergeometric.generalized
        (kpReformulatedUpper a f m b k 0) (kpReformulatedLower f m b k 0) 1 = 1 :=
      Hypergeometric.generalized_eq_one_of_upper_zero (i₀ := 0) _ 1
        (by simp [kpReformulatedUpper_zero, k])
    have htilde0 : (∏ j_idx : Fin 1,
          (ascPochhammer ℝ (m j_idx)).eval (kpTildeF f m b k 0 j_idx - (m j_idx : ℝ))) =
        (-1 : ℝ) ^ (multiIndexNorm n - 1) *
          (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1) := by
      rw [Fin.prod_univ_one]; dsimp only [f, m, b, k]
      simp only [kpTildeF_apply, Matrix.cons_val_zero, Fin.cons_zero, Nat.cast_one]
      rw [show α i + 1 - (α i + β + (multiIndexNorm n : ℝ)) + 1 - 1 + (j : ℝ) - (j : ℝ) =
        1 - (β + 1) - (j : ℝ) by rw [hj_cast]; ring,
        Hypergeometric.ascPochhammer_eval_one_sub_sub_nat j (β + 1), hj_sub]
    have hGb0_num : Real.Gamma (b 0 + (k 0 : ℝ) - 1) =
        Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) := by congr 1; simp [b, k]
    have hGb0_den : Real.Gamma (b 0 + (k 0 : ℝ) - a) =
        Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
          (ascPochhammer ℝ (n i)).eval (α i + β + (multiIndexNorm n : ℝ)) := by
      rw [show b 0 + (k 0 : ℝ) - a = (α i + β + (multiIndexNorm n : ℝ)) + (n i : ℝ) by
        dsimp only [b, k, a]; simp only [Fin.cons_zero, Nat.cast_one]; ring,
        real_gamma_add_natCast_of_pos hpos]
    have her0 : (∏ q_idx ∈ Finset.univ.erase (0 : Fin ((p - 1) + 1)),
          (ascPochhammer ℝ (k q_idx)).eval (b q_idx - b 0 - (k 0 : ℝ) + 1)) *
        (ascPochhammer ℝ (n i)).eval (α i + β + (multiIndexNorm n : ℝ)) =
      (∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v'))) *
        ∏ u : Fin p, (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ)) := by
      have hrem0 : ∀ v' : Fin (p - 1), removeIndex (0 : Fin ((p - 1) + 1)) v' = v'.succ := by
        intro v'; apply Fin.ext; rw [removeIndex_val]; simp
      rw [← prod_removeIndex (0 : Fin ((p - 1) + 1))
        (fun q_idx ↦ (ascPochhammer ℝ (k q_idx)).eval (b q_idx - b 0 - (k 0 : ℝ) + 1))]
      change (∏ v' : Fin (p - 1), _) * _ = _; simp_rw [hrem0]
      have hcongr : (∏ v' : Fin (p - 1),
            (ascPochhammer ℝ (k v'.succ)).eval (b v'.succ - b 0 - (k 0 : ℝ) + 1)) =
          (∏ v' : Fin (p - 1), (-1 : ℝ) ^ (n (removeIndex i v'))) *
            ∏ v' : Fin (p - 1), (ascPochhammer ℝ (n (removeIndex i v'))).eval
              (α (removeIndex i v') + β + (multiIndexNorm n : ℝ)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun v' _ ↦ ?_
        dsimp only [b, k]; simp only [Fin.cons_zero, Fin.cons_succ, removeEntry_apply, Nat.cast_one]
        have href := Hypergeometric.ascPochhammer_eval_one_sub_sub_nat
          (n (removeIndex i v')) (α (removeIndex i v') + β + (multiIndexNorm n : ℝ))
        rwa [show 1 - (α (removeIndex i v') + β + (multiIndexNorm n : ℝ)) -
            (n (removeIndex i v') : ℝ) =
          α i + 1 - α (removeIndex i v') - (n (removeIndex i v') : ℝ) -
            (α i + β + (multiIndexNorm n : ℝ)) - 1 + 1 by ring] at href
      rw [hcongr, prod_removeIndex i
        (fun u ↦ (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ))),
        mul_assoc, mul_comm (∏ u ∈ Finset.univ.erase i, _) _,
        Finset.mul_prod_erase Finset.univ
          (fun u ↦ (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ)))
          (Finset.mem_univ i)]
    have hs_all_ne := sign_prod_ne_zero Finset.univ (fun v' ↦ n (removeIndex i v'))
    have hp_all_ne :
        (∏ u : Fin p, (ascPochhammer ℝ (n u)).eval (α u + β + (multiIndexNorm n : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ ascPochhammer_ne_zero_of_pos (hpos_all u) (n u)
    have hp_ni_ne := ascPochhammer_ne_zero_of_pos hpos (n i)
    rw [hgen0, mul_one, htilde0, hGb0_num, hGb0_den, eq_div_of_mul_eq hp_ni_ne her0,
      show k 0 = 1 from rfl]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    field_simp [hGpos_ne, hs_all_ne, hp_all_ne, hp_ni_ne]
  · rw [hout_eq, case2_generalized_rev_eq α β n hj i v, jacobiPineiroHypergeomTerm_apply,
      neg_mul_eq_neg_mul, ← mul_assoc]
    congr 1
    let q := removeIndex i v
    have hnq1 : 1 ≤ n q := hn q
    have hpos_q : 0 < α q + β + (multiIndexNorm n : ℝ) := hpos_all q
    have hGαq_succ : Real.Gamma (α q + β + (j : ℝ) + 2) =
        (α q + β + (multiIndexNorm n : ℝ)) * Real.Gamma (α q + β + (multiIndexNorm n : ℝ)) := by
      rw [show α q + β + (j : ℝ) + 2 = (α q + β + (multiIndexNorm n : ℝ)) + 1 by
        rw [hj_cast]; ring, Real.Gamma_add_one (ne_of_gt hpos_q)]
    have hsub_iq_nz : ∀ u : ℕ, α i - α q + (u : ℝ) ≠ 0 :=
      hα.sub_add_nat_ne_zero (removeIndex_ne i v).symm
    have hGb_num : Real.Gamma (b v.succ + (k v.succ : ℝ) - 1) = Real.Gamma (α i - α q) := by
      congr 1; dsimp only [b, k, q]; simp only [Fin.cons_succ, removeEntry_apply]; ring
    have hGb_den : Real.Gamma (b v.succ + (k v.succ : ℝ) - a) =
        Real.Gamma (α i - α q) * (ascPochhammer ℝ (n i)).eval (α i - α q) := by
      rw [show b v.succ + (k v.succ : ℝ) - a = (α i - α q) + (n i : ℝ) by
        dsimp only [b, k, a, q]; simp only [Fin.cons_succ, removeEntry_apply]; ring,
        real_gamma_add_natCast (α i - α q) (n i) hsub_iq_nz]
    have htilde_v : (∏ j_idx : Fin 1,
          (ascPochhammer ℝ (m j_idx)).eval (kpTildeF f m b k v.succ j_idx - (m j_idx : ℝ))) =
        (ascPochhammer ℝ j).eval (α q + 1) := by
      rw [Fin.prod_univ_one]; dsimp only [f, m, b, k, q]
      simp only [kpTildeF_apply, Matrix.cons_val_zero, Fin.cons_succ, removeEntry_apply]
      congr 1; ring
    have hp_iq_ne : (ascPochhammer ℝ (n i)).eval (α i - α q) ≠ 0 :=
      hα.ascPochhammer_sub_ne_zero (removeIndex_ne i v).symm (n i)
    have hcross_div : (∏ u_idx ∈ Finset.univ.erase v.succ,
          (ascPochhammer ℝ (k u_idx)).eval (b u_idx - b v.succ - (k v.succ : ℝ) + 1)) =
        ((α q + β + (multiIndexNorm n : ℝ)) *
          ((∏ w ∈ Finset.univ.erase v, (-1 : ℝ) ^ (n (removeIndex i w))) *
            ∏ u ∈ Finset.univ.erase q, (ascPochhammer ℝ (n u)).eval (α u - α q))) /
          (ascPochhammer ℝ (n i)).eval (α i - α q) := by
      refine eq_div_of_mul_eq hp_iq_ne ?_
      rw [mul_comm, prod_erase_succ_zero v
        (fun u_idx ↦ (ascPochhammer ℝ (k u_idx)).eval (b u_idx - b v.succ - (k v.succ : ℝ) + 1))]
      have h0_val : (ascPochhammer ℝ (k 0)).eval (b 0 - b v.succ - (k v.succ : ℝ) + 1) =
          α q + β + (multiIndexNorm n : ℝ) := by
        dsimp only [b, k, q]
        simp only [Fin.cons_zero, Fin.cons_succ, removeEntry_apply, ascPochhammer_one, eval_X]; ring
      have htail_val : (∏ w ∈ Finset.univ.erase v,
            (ascPochhammer ℝ (k w.succ)).eval (b w.succ - b v.succ - (k v.succ : ℝ) + 1)) =
          ∏ w ∈ Finset.univ.erase v, (ascPochhammer ℝ (n (removeIndex i w))).eval
            (α q + 1 - α (removeIndex i w) - (n (removeIndex i w) : ℝ)) :=
        Finset.prod_congr rfl fun w _ ↦ by
          dsimp only [b, k, q]; simp only [Fin.cons_succ, removeEntry_apply]; congr 1; ring
      rw [h0_val, htail_val, ← mul_assoc,
        mul_comm ((ascPochhammer ℝ (n i)).eval _) (α q + β + (multiIndexNorm n : ℝ)),
        mul_assoc, prod_cross_erase_eq α n i v]
    have hp_eq := prod_ascPochhammer_sub_erase_ne_zero hα n q
    have hsw_ne := sign_prod_ne_zero (Finset.univ.erase v) (fun w ↦ n (removeIndex i w))
    have hfnq_ne : (((n q - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n q - 1).factorial_ne_zero
    have hpos_q_ne : α q + β + (multiIndexNorm n : ℝ) ≠ 0 := ne_of_gt hpos_q
    have hGpos_q_ne := ne_of_gt (Real.Gamma_pos_of_pos hpos_q)
    have hGsub_ne := real_gamma_ne_zero hsub_iq_nz
    have hkv_eq : k v.succ = n q := by dsimp only [k]; exact removeEntry_apply n i v
    dsimp only [q] at *
    rw [hGαq_succ, hGb_num, hGb_den, htilde_v, hcross_div, hkv_eq]
    field_simp [hp_eq, hp_iq_ne, hsw_ne, hfnq_ne, hpos_q_ne, hGpos_q_ne, hGsub_ne]
    linear_combination (ascPochhammer ℝ j).eval (α (removeIndex i v) + 1) *
      sign_prod_erase_eq i v hnq1

private lemma hypergeometric_sum_eq_of_pos {p : ℕ} (hp : 1 ≤ p)
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i)
    (hpos : ∀ i : Fin p, 0 < α i + β + (multiIndexNorm n : ℝ))
    {j : ℕ} (hj : j < multiIndexNorm n) :
    (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
          (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1)) *
        ∑ i : Fin p, jacobiPineiroHypergeomTerm α β n j i =
      if j + 1 = multiIndexNorm n then 1 else 0 := by
  let i₀ : Fin p := ⟨0, hp⟩
  rw [← Finset.add_sum_erase Finset.univ (jacobiPineiroHypergeomTerm α β n j) (Finset.mem_univ i₀)]
  by_cases htop : j + 1 = multiIndexNorm n
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd htop hne,
      jacobiPineiroHypergeomTerm_top_eq_sub_sum_erase hα hβ hn i₀ (hpos i₀) htop, sub_add_cancel]
    have hpβ_ne := ascPochhammer_ne_zero_of_pos (by linarith : 0 < β + 1) (multiIndexNorm n - 1)
    have hp_all_ne :
        (∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ ascPochhammer_ne_zero_of_pos (hpos k) (n k)
    field_simp [hpβ_ne, hp_all_ne]; rw [sq, ← pow_add, ← two_mul, pow_mul]; norm_num
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq htop,
      jacobiPineiroHypergeomTerm_eq_neg_sum_erase hα hβ hn i₀ (by omega),
      neg_add_cancel, mul_zero]

/-- Orthogonality hypergeometric summation formula for `p ≥ 2`
and positive multi-indices: the weighted sum of `_{p+2}F_{p+1}(1)` hypergeometric functions
vanishes for `j < multiIndexNorm n - 1` and equals `1` at `j = multiIndexNorm n - 1`. -/
theorem jacobiPineiro_orthogonality_hypergeometric_sum {p : ℕ} (hp : 2 ≤ p)
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) {j : ℕ} (hj : j < multiIndexNorm n) :
    (-1 : ℝ) ^ (multiIndexNorm n - 1) *
        ((∏ k : Fin p,
            (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) /
          (ascPochhammer ℝ (multiIndexNorm n - 1)).eval (β + 1)) *
        ∑ i : Fin p,
          ((Real.Gamma (α i + β + (multiIndexNorm n : ℝ)) *
              (ascPochhammer ℝ j).eval (α i + 1)) /
            (((n i - 1)! : ℝ) *
              (∏ k ∈ Finset.univ.erase i, (ascPochhammer ℝ (n k)).eval (α k - α i)) *
              Real.Gamma (α i + β + (j : ℝ) + 2))) *
            Hypergeometric.generalized
              (jacobiPineiroIntegralUpper α β n j i)
              (jacobiPineiroIntegralLower α β j i) 1 =
      if j + 1 = multiIndexNorm n then 1 else 0 := by
  refine hypergeometric_sum_eq_of_pos (by omega) hα hβ hn (fun i ↦ ?_) hj
  have hnorm2 : (2 : ℝ) ≤ (multiIndexNorm n : ℝ) :=
    Nat.ofNat_le_cast.mpr (two_le_multiIndexNorm_of_two_le hp hn)
  linarith [hα.neg_one_lt i]

/-! ### 3. Continuous Type I Multiple Orthogonality -/

private lemma jacobiPineiroTypeIPoly_eq_zero_of_eq_zero {p : ℕ} (α : Fin p → ℝ) (β : ℝ)
    (n : Fin p → ℕ) {i : Fin p} (hi : n i = 0) :
    jacobiPineiroTypeIPoly α β n i = 0 := by
  have hdeg := jacobiPineiroTypeIPoly_degree_lt α β n i
  rw [hi, Nat.cast_zero] at hdeg
  by_contra hne; rw [Polynomial.degree_eq_natDegree hne] at hdeg
  exact not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le _)) hdeg

private noncomputable def posSupportEmb {p : ℕ} (n : Fin p → ℕ) :
    Fin (Finset.univ.filter (fun k : Fin p ↦ 0 < n k)).card ↪ Fin p :=
  let eS := (Finset.univ.filter (fun k : Fin p ↦ 0 < n k)).equivFin.symm
  ⟨fun r ↦ (eS r).1, fun {_ _} h ↦ eS.injective (Subtype.ext h)⟩

private lemma map_univ_posSupportEmb {p : ℕ} (n : Fin p → ℕ) :
    Finset.univ.map (posSupportEmb n) = Finset.univ.filter (fun k : Fin p ↦ 0 < n k) := by
  let eS := (Finset.univ.filter (fun k : Fin p ↦ 0 < n k)).equivFin.symm
  ext k; simp only [Finset.mem_map, Finset.mem_univ, true_and, posSupportEmb]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eS r).2,
    fun hk ↦ ⟨eS.symm ⟨k, hk⟩, congrArg Subtype.val (eS.apply_symm_apply ⟨k, hk⟩)⟩⟩

private lemma multiIndexNorm_comp_posSupportEmb {p : ℕ} (n : Fin p → ℕ) :
    multiIndexNorm (n ∘ posSupportEmb n) = multiIndexNorm n := by
  rw [multiIndexNorm_def, multiIndexNorm_def]; simp only [Function.comp_apply]
  rw [← Finset.sum_map Finset.univ (posSupportEmb n) n, map_univ_posSupportEmb]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] using hk

private lemma jacobiPineiroTypeIPoly_restrict_support {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) (β : ℝ) (n : Fin p → ℕ)
    (r : Fin (Finset.univ.filter (fun k : Fin p ↦ 0 < n k)).card) :
    jacobiPineiroTypeIPoly α β n (posSupportEmb n r) =
      jacobiPineiroTypeIPoly (α ∘ posSupportEmb n) β (n ∘ posSupportEmb n) r := by
  let S := Finset.univ.filter (fun k : Fin p ↦ 0 < n k)
  let emb := posSupportEmb n
  have hmap_S : Finset.univ.map emb = S := map_univ_posSupportEmb n
  have hmap_erase : (Finset.univ.erase r).map emb = S.erase (emb r) := by
    ext k; simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      ← hmap_S]
    exact ⟨fun ⟨r', hne, heq⟩ ↦ ⟨heq ▸ emb.injective.ne hne, r', heq⟩,
      fun ⟨hne, r', heq⟩ ↦ ⟨r', fun hr' ↦ hne (heq.symm.trans (congrArg emb hr')), heq⟩⟩
  have hnorm_eq : multiIndexNorm (n ∘ emb) = multiIndexNorm n := multiIndexNorm_comp_posSupportEmb n
  have hnr : 1 ≤ n (emb r) := Nat.succ_le_of_lt (by
    have hmem : emb r ∈ S := hmap_S ▸ Finset.mem_map_of_mem emb (Finset.mem_univ r)
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hmem)
  rw [jacobiPineiroTypeIPoly_of_one_le α β hnr, jacobiPineiroTypeIPoly_of_one_le (α ∘ emb) β hnr]
  have hprod_top : (∏ k : Fin p, (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))) =
      ∏ r' : Fin S.card, (ascPochhammer ℝ ((n ∘ emb) r')).eval
        ((α ∘ emb) r' + β + (multiIndexNorm (n ∘ emb) : ℝ)) := by
    simp only [Function.comp_apply, hnorm_eq]
    rw [← Finset.prod_map Finset.univ emb
      (fun k ↦ (ascPochhammer ℝ (n k)).eval (α k + β + (multiIndexNorm n : ℝ))), hmap_S]
    symm; refine Finset.prod_subset (Finset.subset_univ S) fun k _ hk ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk
    simp [hk]
  have hprod_erase : (∏ k ∈ Finset.univ.erase (emb r),
        (ascPochhammer ℝ (n k)).eval (α k - α (emb r))) =
      ∏ r' ∈ Finset.univ.erase r,
        (ascPochhammer ℝ ((n ∘ emb) r')).eval ((α ∘ emb) r' - (α ∘ emb) r) := by
    simp only [Function.comp_apply]
    rw [← Finset.prod_map (Finset.univ.erase r) emb
      (fun k ↦ (ascPochhammer ℝ (n k)).eval (α k - α (emb r))), hmap_erase]
    symm; refine Finset.prod_subset (Finset.erase_subset_erase (emb r) (Finset.subset_univ S))
      fun k hk hnot ↦ ?_
    have hk_not_S : k ∉ S := fun hs ↦ hnot (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hk, hs⟩)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk_not_S
    simp [hk_not_S]
  have hpoly_eq : terminatingGeneralizedPoly (n (emb r) - 1)
        (jacobiPineiroUpper α β n (emb r)) (jacobiPineiroLower α (emb r)) =
      terminatingGeneralizedPoly ((n ∘ emb) r - 1)
        (jacobiPineiroUpper (α ∘ emb) β (n ∘ emb) r) (jacobiPineiroLower (α ∘ emb) r) := by
    rw [terminatingGeneralizedPoly_def, terminatingGeneralizedPoly_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 2
    rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
      jacobiPineiroUpper_def, jacobiPineiroLower_def,
      jacobiPineiroUpper_def, jacobiPineiroLower_def,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one, removeEntry_apply, Function.comp_apply, hnorm_eq, one_pow]
    have htail_ratio :
        (∏ v : Fin (p - 1), (ascPochhammer ℝ l).eval
            (α (emb r) + 1 - α (removeIndex (emb r) v) - (n (removeIndex (emb r) v) : ℝ))) /
          (∏ v : Fin (p - 1),
            (ascPochhammer ℝ l).eval (α (emb r) + 1 - α (removeIndex (emb r) v))) =
        (∏ v' : Fin (S.card - 1), (ascPochhammer ℝ l).eval
            (α (emb r) + 1 - α (emb (removeIndex r v')) - (n (emb (removeIndex r v')) : ℝ))) /
          (∏ v' : Fin (S.card - 1),
            (ascPochhammer ℝ l).eval (α (emb r) + 1 - α (emb (removeIndex r v')))) := by
      rw [prod_removeIndex (emb r)
          (fun k ↦ (ascPochhammer ℝ l).eval (α (emb r) + 1 - α k - (n k : ℝ))),
        prod_removeIndex (emb r) (fun k ↦ (ascPochhammer ℝ l).eval (α (emb r) + 1 - α k)),
        prod_removeIndex r
          (fun r' ↦ (ascPochhammer ℝ l).eval (α (emb r) + 1 - α (emb r') - (n (emb r') : ℝ))),
        prod_removeIndex r (fun r' ↦ (ascPochhammer ℝ l).eval (α (emb r) + 1 - α (emb r'))),
        ← Finset.prod_div_distrib, ← Finset.prod_div_distrib,
        ← Finset.prod_map (Finset.univ.erase r) emb
          (fun k ↦ (ascPochhammer ℝ l).eval (α (emb r) + 1 - α k - (n k : ℝ)) /
            (ascPochhammer ℝ l).eval (α (emb r) + 1 - α k)), hmap_erase]
      symm; refine Finset.prod_subset (Finset.erase_subset_erase (emb r) (Finset.subset_univ S))
        fun k hk hnot ↦ ?_
      have hk_ne : k ≠ emb r := Finset.ne_of_mem_erase hk
      have hk_not_S : k ∉ S := fun hs ↦ hnot (Finset.mem_erase.mpr ⟨hk_ne, hs⟩)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk_not_S
      rw [hk_not_S, Nat.cast_zero, sub_zero,
        show α (emb r) + 1 - α k = α (emb r) - α k + 1 by ring]
      exact div_self (hα.ascPochhammer_sub_add_one_ne_zero hk_ne.symm l)
    have hdiv_split : ∀ a₁ a₂ u d₁ c₁ v : ℝ,
        a₁ * (a₂ * u) / (d₁ * (c₁ * v)) = (a₁ * a₂ / (d₁ * c₁)) * (u / v) := by intros; ring
    rw [hdiv_split, hdiv_split, htail_ratio]
  rw [hprod_top, hprod_erase, hpoly_eq]; dsimp only [emb] at hnorm_eq ⊢
  simp only [Function.comp_apply, hnorm_eq]; rfl

/-- General continuous type I multiple orthogonality of `jacobiPineiroTypeIPoly` over `ℕ₀^p`
whenever every active coordinate `0 < n i` has positive Gamma shift
`0 < α i + β + multiIndexNorm n`. -/
theorem isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_pos_shift {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ}
    (hpos : ∀ i : Fin p, 0 < n i → 0 < α i + β + (multiIndexNorm n : ℝ)) :
    IsTypeIOrthogonal (jacobiPineiroWeight α) (jacobiPineiroMeasure β)
      (Set.Icc (0 : ℝ) 1) n (jacobiPineiroTypeIPoly α β n) := by
  rw [isTypeIOrthogonal_iff]
  refine ⟨fun i ↦ jacobiPineiroTypeIPoly_degree_lt α β n i,
    fun i j _ ↦ by
      simp_rw [jacobiPineiroWeight_apply]
      exact integrableOn_jacobiPineiro_poly (hα.neg_one_lt i) hβ j
        (jacobiPineiroTypeIPoly α β n i),
    fun j hj ↦ ?_⟩
  let S := Finset.univ.filter (fun k : Fin p ↦ 0 < n k)
  let emb := posSupportEmb n
  let α' : Fin S.card → ℝ := α ∘ emb
  let n' : Fin S.card → ℕ := n ∘ emb
  have hmap_S : Finset.univ.map emb = S := map_univ_posSupportEmb n
  have hnorm_eq : multiIndexNorm n' = multiIndexNorm n := multiIndexNorm_comp_posSupportEmb n
  have hα' : IsATParams α' := isATParams_iff.mpr ⟨fun r ↦ hα.neg_one_lt (emb r),
    fun r₁ r₂ hne m ↦ hα.sub_ne_intCast (emb.injective.ne hne) m⟩
  have hn' : ∀ r : Fin S.card, 0 < n' r := fun r ↦ by
    have hmem : emb r ∈ S := hmap_S ▸ Finset.mem_map_of_mem emb (Finset.mem_univ r)
    simpa only [n', Function.comp_apply, S, Finset.mem_filter, Finset.mem_univ, true_and]
      using hmem
  have hcard_pos : 1 ≤ S.card := by
    by_contra h0
    have hnorm0 : multiIndexNorm n' = 0 := by
      rw [multiIndexNorm_def]
      exact Finset.sum_eq_zero fun r _ ↦ by exfalso; have := r.isLt; omega
    omega
  have hpos' : ∀ r : Fin S.card, 0 < α' r + β + (multiIndexNorm n' : ℝ) := fun r ↦ by
    rw [hnorm_eq]; exact hpos (emb r) (hn' r)
  have hsum_restrict :
      (∑ i : Fin p, ∫ x in Set.Icc (0 : ℝ) 1,
          x ^ j * (jacobiPineiroTypeIPoly α β n i).eval x * jacobiPineiroWeight α i x
            ∂(jacobiPineiroMeasure β)) =
        ∑ r : Fin S.card, ∫ x in Set.Icc (0 : ℝ) 1,
          x ^ j * (jacobiPineiroTypeIPoly α' β n' r).eval x * jacobiPineiroWeight α' r x
            ∂(jacobiPineiroMeasure β) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk
      simp [jacobiPineiroTypeIPoly_eq_zero_of_eq_zero α β n hk]]
    refine (Finset.sum_congr hmap_S.symm fun _ _ ↦ rfl).trans ?_
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpoly := jacobiPineiroTypeIPoly_restrict_support hα β n r
    dsimp only [α', n', emb] at hpoly ⊢; rw [hpoly]; simp [jacobiPineiroWeight_apply]
  rw [hsum_restrict, ← hnorm_eq, show (∑ r : Fin S.card,
        ∫ x in Set.Icc (0 : ℝ) 1,
          x ^ j * (jacobiPineiroTypeIPoly α' β n' r).eval x * jacobiPineiroWeight α' r x
            ∂(jacobiPineiroMeasure β)) =
      (-1 : ℝ) ^ (multiIndexNorm n' - 1) *
        ((∏ k : Fin S.card,
            (ascPochhammer ℝ (n' k)).eval (α' k + β + (multiIndexNorm n' : ℝ))) /
          (ascPochhammer ℝ (multiIndexNorm n' - 1)).eval (β + 1)) *
        ∑ r : Fin S.card, jacobiPineiroHypergeomTerm α' β n' j r by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [integral_jacobiPineiroTypeIPoly_eq_generalized hα' hβ (hn' r) j,
      jacobiPineiroHypergeomTerm_apply]; ring]
  exact hypergeometric_sum_eq_of_pos hcard_pos hα' hβ hn' hpos' (hnorm_eq.symm ▸ hj)

/-- Continuous type I multiple orthogonality of `jacobiPineiroTypeIPoly` over `ℕ₀^p` whenever
`2 ≤ multiIndexNorm n` (allowing individual coordinates `n i = 0`). -/
theorem isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_two_le_norm {p : ℕ}
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn2 : 2 ≤ multiIndexNorm n) :
    IsTypeIOrthogonal (jacobiPineiroWeight α) (jacobiPineiroMeasure β)
      (Set.Icc (0 : ℝ) 1) n (jacobiPineiroTypeIPoly α β n) :=
  isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_pos_shift hα hβ fun i _ ↦ by
    linarith [hα.neg_one_lt i, Nat.ofNat_le_cast (α := ℝ).mpr hn2]

/-- Theorem 2: for `p ≥ 2`, AT-system parameters `α` (`α_i > -1` and
`α_i - α_j ∉ ℤ` for `i ≠ j`), `β > -1`, and any multi-index `n` with positive coordinates, the
explicit `_{p+1}F_p` polynomials `jacobiPineiroTypeIPoly α β n` satisfy the continuous type I
multiple orthogonality relations for the Jacobi--Piñeiro weights on `[0, 1]`. -/
theorem isTypeIOrthogonal_jacobiPineiroTypeIPoly {p : ℕ} (hp : 2 ≤ p)
    {α : Fin p → ℝ} (hα : IsATParams α) {β : ℝ} (hβ : -1 < β)
    {n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i) :
    IsTypeIOrthogonal (jacobiPineiroWeight α) (jacobiPineiroMeasure β)
      (Set.Icc (0 : ℝ) 1) n (jacobiPineiroTypeIPoly α β n) :=
  isTypeIOrthogonal_jacobiPineiroTypeIPoly_of_two_le_norm hα hβ
    (two_le_multiIndexNorm_of_two_le hp hn)

/-! ### 4. Two-Weight (`p = 2`) Specialization and `p = 3` Witness -/

/-- Partner parameter `\hat{α}_i = δ_{i, 2} α_1 + δ_{i, 1} α_2` in the two-weight (`p = 2`)
specialization. -/
def jacobiPineiroPartnerParam (α : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then α 1 else α 0

/-- Definitional expansion of `jacobiPineiroPartnerParam`. -/
theorem jacobiPineiroPartnerParam_def (α : Fin 2 → ℝ) (i : Fin 2) :
    jacobiPineiroPartnerParam α i = if i = 0 then α 1 else α 0 := by rfl

/-- Partner parameter at index `0`. -/
@[simp, grind =]
theorem jacobiPineiroPartnerParam_zero (α : Fin 2 → ℝ) :
    jacobiPineiroPartnerParam α 0 = α 1 := by rfl

/-- Partner parameter at index `1`. -/
@[simp, grind =]
theorem jacobiPineiroPartnerParam_one (α : Fin 2 → ℝ) :
    jacobiPineiroPartnerParam α 1 = α 0 := by rfl

/-- Partner degree index `\hat{n}_i = δ_{i, 2} n_1 + δ_{i, 1} n_2` in the two-weight (`p = 2`)
specialization. -/
def jacobiPineiroPartnerIndex (n : Fin 2 → ℕ) (i : Fin 2) : ℕ :=
  if i = 0 then n 1 else n 0

/-- Definitional expansion of `jacobiPineiroPartnerIndex`. -/
theorem jacobiPineiroPartnerIndex_def (n : Fin 2 → ℕ) (i : Fin 2) :
    jacobiPineiroPartnerIndex n i = if i = 0 then n 1 else n 0 := by rfl

/-- Partner degree index at `0`. -/
@[simp, grind =]
theorem jacobiPineiroPartnerIndex_zero (n : Fin 2 → ℕ) :
    jacobiPineiroPartnerIndex n 0 = n 1 := by rfl

/-- Partner degree index at `1`. -/
@[simp, grind =]
theorem jacobiPineiroPartnerIndex_one (n : Fin 2 → ℕ) :
    jacobiPineiroPartnerIndex n 1 = n 0 := by rfl

/-- Classical `₃F₂` hypergeometric expression for two-weight (`p = 2`) type I Jacobi--Piñeiro
multiple orthogonal polynomials. -/
theorem jacobiPineiroTypeIPoly_fin_two_eval (α : Fin 2 → ℝ) (β : ℝ)
    {n : Fin 2 → ℕ} {i : Fin 2} (hni : 1 ≤ n i) (x : ℝ) :
    (jacobiPineiroTypeIPoly α β n i).eval x =
      (-1 : ℝ) ^ (n 0 + n 1 - 1) *
        (((ascPochhammer ℝ (n 0)).eval (α 0 + β + ((n 0 + n 1 : ℕ) : ℝ)) *
            (ascPochhammer ℝ (n 1)).eval (α 1 + β + ((n 0 + n 1 : ℕ) : ℝ))) /
          (((n i - 1)! : ℝ) *
            (ascPochhammer ℝ (jacobiPineiroPartnerIndex n i)).eval
              (jacobiPineiroPartnerParam α i - α i))) *
        (Real.Gamma (α i + β + ((n 0 + n 1 : ℕ) : ℝ)) /
          (Real.Gamma (β + ((n 0 + n 1 : ℕ) : ℝ)) * Real.Gamma (α i + 1))) *
        Hypergeometric.generalized
          ![-(n i : ℝ) + 1, α i + β + ((n 0 + n 1 : ℕ) : ℝ),
            α i - jacobiPineiroPartnerParam α i -
              (jacobiPineiroPartnerIndex n i : ℝ) + 1]
          ![α i + 1, α i - jacobiPineiroPartnerParam α i + 1] x := by
  rw [jacobiPineiroTypeIPoly_eval α β hni x, multiIndexNorm_def, Fin.sum_univ_two,
    Fin.prod_univ_two]
  let partner : Fin 2 := if i = 0 then 1 else 0
  have hrem : removeIndex i (0 : Fin 1) = partner := by
    fin_cases i <;> { apply Fin.ext; rw [removeIndex_val]; decide }
  have her : (Finset.univ : Finset (Fin 2)).erase i = {partner} := by fin_cases i <;> decide
  have hp_α : jacobiPineiroPartnerParam α i = α partner := by fin_cases i <;> rfl
  have hp_n : jacobiPineiroPartnerIndex n i = n partner := by fin_cases i <;> rfl
  have hup : jacobiPineiroUpper α β n i =
      ![-(n i : ℝ) + 1, α i + β + ((n 0 + n 1 : ℕ) : ℝ),
        α i - α partner - (n partner : ℝ) + 1] := by
    funext k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp
    · simp [multiIndexNorm_def, Fin.sum_univ_two]
    · change jacobiPineiroUpper α β n i (0 : Fin 1).succ.succ = _
      rw [jacobiPineiroUpper_succ_succ, hrem]; dsimp; ring
  have hlow : jacobiPineiroLower α i = ![α i + 1, α i - α partner + 1] := by
    funext k; fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp
    · change jacobiPineiroLower α i (0 : Fin 1).succ = _
      rw [jacobiPineiroLower_succ, hrem]; dsimp; ring
  rw [her, Finset.prod_singleton, hp_α, hp_n, hup, hlow]

/-- Concrete intended-domain non-vacuity witness for `p = 3` weights:
`α = (0, 1/3, 2/3)`, `β = 1/2`, and multi-index `n = (2, 1, 2)`. -/
theorem isTypeIOrthogonal_jacobiPineiro_witness_fin_three :
    IsTypeIOrthogonal (jacobiPineiroWeight ![0, (1 : ℝ) / 3, 2 / 3])
      (jacobiPineiroMeasure (1 / 2)) (Set.Icc (0 : ℝ) 1) ![2, 1, 2]
      (jacobiPineiroTypeIPoly ![0, (1 : ℝ) / 3, 2 / 3] (1 / 2) ![2, 1, 2]) := by
  refine isTypeIOrthogonal_jacobiPineiroTypeIPoly (by decide) isATParams_witness_fin_three
    (by norm_num) fun i ↦ ?_
  fin_cases i <;> decide

end Papers.arxiv_2310_18294
