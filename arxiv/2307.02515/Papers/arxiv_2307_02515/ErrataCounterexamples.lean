module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. del Carmen Listán-García, María Pilar
   Romero de la Rosa, "Korovkin-type approximation results through summability methods in the
   Applied Science", arXiv:2307.02515, https://arxiv.org/abs/2307.02515v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02515.SummabilityPreservers
public import Papers.arxiv_2307_02515.KorovkinAlgebraic
public import Papers.arxiv_2307_02515.KorovkinPeriodic
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusFunction
public import PaperLib.Analysis.SequenceSpace.Summability.ModulusCesaro

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Counterexamples for Source Statement Discrepancies

This module provides compiling counterexamples on canonical Banach spaces (`C(unitInterval, ℝ)`
and `C(AddCircle (2 * Real.pi), ℝ)`) demonstrating why the repaired hypotheses documented in
`README.md#formalization-notes` are necessary:

1. **Theorem 2.3 (lines 250–277)**: omitting the additive `ε` slack from uniform continuity
   yields the false claim that for every `f ∈ C([0, 1], ℝ)` there is a single constant `C > 0`
   such that `‖L f - f‖ ≤ C (‖L 1 - 1‖ + ‖L t - t‖ + ‖L t^2 - t^2‖)` for all positive linear
   operators `L`. For `f(t) = |t - 1/2|` and classical Bernstein polynomials `B_n`,
   `‖B_n f - f‖ ≥ 3 / (32 * √n)` while `‖B_n 1 - 1‖ + ‖B_n t - t‖ + ‖B_n t^2 - t^2‖ = 1 / (4n)`.
2. **Lemma 2.6 (lines 308–310)**: the literal bound
   `|L f x - f x| < C |L 1 x - x + L cos x - cos x + L sin x - sin x|` fails for `L = id` (and
   even with `≤` fails for `L f = f + δ • f(0) • 1` because individual absolute values and `+ ε`
   are omitted).
3. **Corollary 3.6 (line 450)**: omitting non-vanishing row sums on non-negative matrices `A`
   allows `A = 0`, where `∑_j A_{nj} ‖x_j - L‖ = 0` for every `L` so limits are not unique.
4. **Corollary 3.7 (lines 484–501)**: for the unbounded non-compatible modulus
   `f(x) = Real.log (x + 1)`, classical Bernstein polynomials `B_n` satisfy `f`-strong Cesàro
   convergence on all three test monomials `1, t, t^2`, yet fail `f`-strong Cesàro convergence
   on `g(t) = |t - 1/2|`.

## Main declarations

* `Papers.arxiv_2307_02515.absHalfUnitInterval`: the Lipschitz continuous tent function
  `t ↦ |t - 1/2|` in `C(unitInterval, ℝ)`.
* `Papers.arxiv_2307_02515.bernstein_absHalf_norm_ge`: quantitative lower bound
  `3 / (32 * Real.sqrt n) ≤ ‖bernsteinPosLinearMap n absHalfUnitInterval - absHalfUnitInterval‖`.
* `Papers.arxiv_2307_02515.not_exists_uniform_const_korovkin_unitInterval`: disproof of an
  `ε`-independent Korovkin constant in Theorem 2.3.
* `Papers.arxiv_2307_02515.not_literal_lemma26_periodic`: disproof of the unguarded literal
  bound in Lemma 2.6.
* `Papers.arxiv_2307_02515.zeroMatrix_aStrong_nonunique`: non-uniqueness of limits for `A = 0`
  in Corollary 3.6.
* `Papers.arxiv_2307_02515.logModulus_bernstein_test_and_not_absHalf`: disproof of unguarded
  `f`-strong Cesàro Korovkin convergence in Corollary 3.7 for `f(x) = Real.log (x + 1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.02515v1`), Theorem 2.3
(lines 250–277), Lemma 2.6 (lines 308–310), Corollary 3.6 (line 450), and Corollary 3.7
(lines 484–501).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_02515

open Filter Set PaperLib
open scoped Topology unitInterval

local instance instFactPosTwoMulPiErrata : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-! ### Quantitative Lower Bound for Bernstein Approximation of `|t - 1/2|` -/

section BernsteinAbsHalf

/-- The continuous function `t ↦ |t - 1/2|` on `[0, 1]`. -/
@[expose] noncomputable def absHalfUnitInterval : C(unitInterval, ℝ) :=
  |algTestOne - ContinuousMap.const unitInterval (1 / 2 : ℝ)|

/-- Definitional unfolding of `absHalfUnitInterval`. -/
lemma absHalfUnitInterval_def :
    absHalfUnitInterval = |algTestOne - ContinuousMap.const unitInterval (1 / 2 : ℝ)| := rfl

/-- Pointwise evaluation of `absHalfUnitInterval`. -/
@[simp, grind =]
lemma absHalfUnitInterval_apply (x : unitInterval) :
    absHalfUnitInterval x = |(x : ℝ) - 1 / 2| := rfl

private lemma sq_le_delta_abs_add_fourth_div {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    u ^ 2 ≤ δ * |u| + u ^ 4 / δ ^ 2 := by
  by_cases hu : |u| ≤ δ
  · have h1 : u ^ 2 ≤ δ * |u| := by
      calc
        u ^ 2 = |u| * |u| := by rw [← sq_abs u, sq]
        _ ≤ δ * |u| := mul_le_mul_of_nonneg_right hu (abs_nonneg u)
    have h2 : 0 ≤ u ^ 4 / δ ^ 2 := by positivity
    linarith
  · push Not at hu
    have hδ2 : δ ^ 2 ≤ u ^ 2 := by
      calc
        δ ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ hδ.le hu.le 2
        _ = u ^ 2 := sq_abs u
    have h1 : 1 ≤ u ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ)).mpr hδ2
    have h2 : u ^ 2 ≤ u ^ 4 / δ ^ 2 := by
      calc
        u ^ 2 = u ^ 2 * 1 := (mul_one _).symm
        _ ≤ u ^ 2 * (u ^ 2 / δ ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
        _ = u ^ 4 / δ ^ 2 := by ring
    have h3 : 0 ≤ δ * |u| := by positivity
    linarith

private lemma bernstein_centralMoment_two_half {n : ℕ} (hn : n ≠ 0) :
    (bernsteinPosLinearMap n).centralMoment 2 ⟨1 / 2, by norm_num, by norm_num⟩ =
      1 / (4 * (n : ℝ)) := by
  rw [bernsteinPosLinearMap_centralMoment_two hn]
  norm_num
  ring

private lemma bernstein_centralMoment_four_half_le {n : ℕ} (hn : n ≠ 0) :
    (bernsteinPosLinearMap n).centralMoment 4 ⟨1 / 2, by norm_num, by norm_num⟩ ≤
      1 / (4 * (n : ℝ) ^ 2) := by
  rw [bernsteinPosLinearMap_centralMoment_four hn]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have heq :
      3 * ((1 / 2 : ℝ)) ^ 2 * (1 - 1 / 2) ^ 2 / (n : ℝ) ^ 2 +
        (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - 6 * (1 / 2 : ℝ) * (1 - 1 / 2)) / (n : ℝ) ^ 3 =
      3 / (16 * (n : ℝ) ^ 2) - 1 / (8 * (n : ℝ) ^ 3) := by ring
  rw [heq]
  have hnonneg : 0 ≤ 1 / (8 * (n : ℝ) ^ 3) := by positivity
  have hle : 3 / (16 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have : (0 : ℝ) ≤ 1 / (16 * (n : ℝ) ^ 2) := by positivity
    linarith [show 1 / (4 * (n : ℝ) ^ 2) = 3 / (16 * (n : ℝ) ^ 2) + 1 / (16 * (n : ℝ) ^ 2) by ring]
  linarith

/-- Quantitative `Ω(n^(-1/2))` lower bound on Bernstein approximation of `t ↦ |t - 1/2|` at
`1/2`. -/
theorem bernstein_absHalf_norm_ge {n : ℕ} (hn : n ≠ 0) :
    3 / (32 * Real.sqrt n) ≤
      ‖bernsteinPosLinearMap n absHalfUnitInterval - absHalfUnitInterval‖ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  let δ : ℝ := 2 / Real.sqrt n
  have hδ : 0 < δ := by positivity
  let ψ : C(unitInterval, ℝ) := algTestOne - ContinuousMap.const unitInterval (1 / 2 : ℝ)
  have hpt : ψ ^ 2 ≤ δ • absHalfUnitInterval + (1 / δ ^ 2) • ψ ^ 4 := by
    refine ContinuousMap.le_def.mpr fun t ↦ ?_
    change ((t : ℝ) - 1 / 2) ^ 2 ≤ δ * |(t : ℝ) - 1 / 2| + (1 / δ ^ 2) * ((t : ℝ) - 1 / 2) ^ 4
    simpa [div_eq_mul_inv, mul_comm] using sq_le_delta_abs_add_fourth_div hδ ((t : ℝ) - 1 / 2)
  have hmono :
      (bernsteinPosLinearMap n) (ψ ^ 2) half ≤
        (bernsteinPosLinearMap n) (δ • absHalfUnitInterval + (1 / δ ^ 2) • ψ ^ 4) half :=
    (bernsteinPosLinearMap n).monotone hpt half
  rw [map_add, map_smul, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, smul_eq_mul] at hmono
  have hm2 : (bernsteinPosLinearMap n) (ψ ^ 2) half = 1 / (4 * (n : ℝ)) := by
    change (bernsteinPosLinearMap n).centralMoment 2 half = 1 / (4 * (n : ℝ))
    exact bernstein_centralMoment_two_half hn
  have hm4 : (bernsteinPosLinearMap n) (ψ ^ 4) half ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    change (bernsteinPosLinearMap n).centralMoment 4 half ≤ 1 / (4 * (n : ℝ) ^ 2)
    exact bernstein_centralMoment_four_half_le hn
  rw [hm2] at hmono
  have hterm4 : (1 / δ ^ 2) * (bernsteinPosLinearMap n) (ψ ^ 4) half ≤ 1 / (16 * (n : ℝ)) := by
    have hδsq : δ ^ 2 = 4 / (n : ℝ) := by
      dsimp only [δ]
      rw [div_pow, Real.sq_sqrt hnpos.le]
      norm_num
    calc
      (1 / δ ^ 2) * (bernsteinPosLinearMap n) (ψ ^ 4) half
        ≤ (1 / δ ^ 2) * (1 / (4 * (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hm4 (by positivity)
      _ = 1 / (16 * (n : ℝ)) := by
          rw [hδsq]
          field_simp
          ring
  have hlower :
      3 / (16 * (n : ℝ)) ≤
        (2 / Real.sqrt n) * bernsteinPosLinearMap n absHalfUnitInterval half := by
    dsimp only [δ] at hmono
    linarith [show 1 / (4 * (n : ℝ)) - 1 / (16 * (n : ℝ)) = 3 / (16 * (n : ℝ)) by ring]
  have hval : 3 / (32 * Real.sqrt n) ≤ bernsteinPosLinearMap n absHalfUnitInterval half := by
    have hmul : (3 / (32 * Real.sqrt n)) * (2 / Real.sqrt n) = 3 / (16 * (n : ℝ)) := by
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnpos.le
      calc
        (3 / (32 * Real.sqrt n)) * (2 / Real.sqrt n)
          = 6 / (32 * (Real.sqrt n * Real.sqrt n)) := by ring
        _ = 6 / (32 * (n : ℝ)) := by rw [hsq]
        _ = 3 / (16 * (n : ℝ)) := by ring
    nlinarith [show (0 : ℝ) < 2 / Real.sqrt n by positivity]
  have hhalf0 : absHalfUnitInterval half = 0 := by
    simp [absHalfUnitInterval_apply, half]
  have hpos_bound : 0 < 3 / (32 * Real.sqrt n) := by positivity
  calc
    3 / (32 * Real.sqrt n)
      ≤ |(bernsteinPosLinearMap n absHalfUnitInterval - absHalfUnitInterval) half| := by
          rw [ContinuousMap.sub_apply, hhalf0, sub_zero, abs_of_pos (by linarith)]
          exact hval
    _ ≤ ‖bernsteinPosLinearMap n absHalfUnitInterval - absHalfUnitInterval‖ :=
          (bernsteinPosLinearMap n absHalfUnitInterval - absHalfUnitInterval).norm_coe_le_norm half

private lemma bernstein_test_norm_sum_eq {n : ℕ} (hn : n ≠ 0) :
    ‖bernsteinPosLinearMap n algTestZero - algTestZero‖ +
      ‖bernsteinPosLinearMap n algTestOne - algTestOne‖ +
      ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖ = 1 / (4 * (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h0 : ‖bernsteinPosLinearMap n algTestZero - algTestZero‖ = 0 := by
    have heq : bernsteinPosLinearMap n algTestZero = algTestZero := by
      simp [algTestZero_def]
    rw [heq, sub_self, norm_zero]
  have h1 : ‖bernsteinPosLinearMap n algTestOne - algTestOne‖ = 0 := by
    have heq : bernsteinPosLinearMap n algTestOne = algTestOne := by
      ext x
      have hcm := bernsteinPosLinearMap_centralMoment_one hn x
      rw [(bernsteinPosLinearMap n).centralMoment_one x, bernsteinPosLinearMap_one] at hcm
      change bernsteinPosLinearMap n algTestOne x - (x : ℝ) * 1 = 0 at hcm
      rw [algTestOne_apply]
      linarith
    rw [heq, sub_self, norm_zero]
  have h2 : ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖ = 1 / (4 * (n : ℝ)) := by
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (by positivity)]
      intro x
      have hcm := bernsteinPosLinearMap_centralMoment_two hn x
      rw [(bernsteinPosLinearMap n).centralMoment_two x, bernsteinPosLinearMap_one] at hcm
      have h1x : bernsteinPosLinearMap n algTestOne x = (x : ℝ) := by
        have hcm1 := bernsteinPosLinearMap_centralMoment_one hn x
        rw [(bernsteinPosLinearMap n).centralMoment_one x, bernsteinPosLinearMap_one] at hcm1
        change bernsteinPosLinearMap n algTestOne x - (x : ℝ) * 1 = 0 at hcm1
        linarith
      change bernsteinPosLinearMap n algTestTwo x -
        2 * (x : ℝ) * bernsteinPosLinearMap n algTestOne x +
        (x : ℝ) ^ 2 * 1 = (x : ℝ) * (1 - x) / n at hcm
      rw [h1x] at hcm
      rw [ContinuousMap.sub_apply, algTestTwo_apply, Real.norm_eq_abs]
      have hdiff : bernsteinPosLinearMap n algTestTwo x - (x : ℝ) ^ 2 = (x : ℝ) * (1 - x) / n := by
        linarith
      rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)) hnpos.le)]
      have hquad : (x : ℝ) * (1 - x) ≤ 1 / 4 := by
        nlinarith [sq_nonneg ((x : ℝ) - 1 / 2)]
      calc
        (x : ℝ) * (1 - x) / n ≤ (1 / 4) / (n : ℝ) :=
          div_le_div_of_nonneg_right hquad hnpos.le
        _ = 1 / (4 * (n : ℝ)) := by ring
    · let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      have hcm := bernsteinPosLinearMap_centralMoment_two hn half
      rw [(bernsteinPosLinearMap n).centralMoment_two half, bernsteinPosLinearMap_one] at hcm
      have h1x : bernsteinPosLinearMap n algTestOne half = (1 / 2 : ℝ) := by
        have hcm1 := bernsteinPosLinearMap_centralMoment_one hn half
        rw [(bernsteinPosLinearMap n).centralMoment_one half, bernsteinPosLinearMap_one] at hcm1
        change bernsteinPosLinearMap n algTestOne half - (1 / 2 : ℝ) * 1 = 0 at hcm1
        linarith
      change bernsteinPosLinearMap n algTestTwo half - 2 * (1 / 2 : ℝ) *
        bernsteinPosLinearMap n algTestOne half + (1 / 2 : ℝ) ^ 2 * 1 =
        (1 / 2 : ℝ) * (1 - 1 / 2) / n at hcm
      rw [h1x] at hcm
      have hval : |(bernsteinPosLinearMap n algTestTwo - algTestTwo) half| = 1 / (4 * (n : ℝ)) := by
        rw [ContinuousMap.sub_apply, algTestTwo_apply]
        have hhalf : (half : ℝ) = 1 / 2 := rfl
        rw [hhalf]
        have heq : bernsteinPosLinearMap n algTestTwo half - (1 / 2 : ℝ) ^ 2 =
            1 / (4 * (n : ℝ)) := by
          linarith [show (1 / 2 : ℝ) * (1 - 1 / 2) / (n : ℝ) = 1 / (4 * (n : ℝ)) by ring]
        rw [heq, abs_of_pos (by positivity)]
      calc
        1 / (4 * (n : ℝ)) = ‖(bernsteinPosLinearMap n algTestTwo - algTestTwo) half‖ := by
          rw [Real.norm_eq_abs, hval]
        _ ≤ ‖bernsteinPosLinearMap n algTestTwo - algTestTwo‖ :=
          (bernsteinPosLinearMap n algTestTwo - algTestTwo).norm_coe_le_norm half
  linarith

/-- Disproof of an `ε`-independent Korovkin constant in Theorem 2.3 (`main.tex`, lines 250–277):
no `C > 0` satisfies `‖L f - f‖ ≤ C (‖L 1 - 1‖ + ‖L t - t‖ + ‖L t^2 - t^2‖)` uniformly over
positive linear operators `L` for `f = absHalfUnitInterval`. -/
theorem not_exists_uniform_const_korovkin_unitInterval :
    ¬ ∃ C > 0, ∀ L : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ),
      ‖L absHalfUnitInterval - absHalfUnitInterval‖ ≤
        C * (‖L algTestZero - algTestZero‖ + ‖L algTestOne - algTestOne‖ +
          ‖L algTestTwo - algTestTwo‖) := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((8 * C / 3) ^ 2)
  let n : ℕ := max N 1
  have hn : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have h1 := bernstein_absHalf_norm_ge hn
  have h2 := hbound (bernsteinPosLinearMap n)
  rw [bernstein_test_norm_sum_eq hn] at h2
  have hle : 3 / (32 * Real.sqrt n) ≤ C * (1 / (4 * (n : ℝ))) := h1.trans h2
  have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnpos.le
  have hsqrt_le : Real.sqrt n ≤ 8 * C / 3 := by
    have hmul : 3 * (n : ℝ) ≤ 8 * C * Real.sqrt n := by
      have : (3 / (32 * Real.sqrt n)) * (32 * (n : ℝ)) ≤
          (C * (1 / (4 * (n : ℝ)))) * (32 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      have lhs_eq : (3 / (32 * Real.sqrt n)) * (32 * (n : ℝ)) = 3 * Real.sqrt n := by
        calc
          (3 / (32 * Real.sqrt n)) * (32 * (n : ℝ))
            = (3 / (32 * Real.sqrt n)) * (32 * (Real.sqrt n * Real.sqrt n)) := by rw [hsq]
          _ = 3 * Real.sqrt n := by field_simp
      have rhs_eq : (C * (1 / (4 * (n : ℝ)))) * (32 * (n : ℝ)) = 8 * C := by
        field_simp; ring
      rw [lhs_eq, rhs_eq] at this
      nlinarith [show (1 : ℝ) ≤ Real.sqrt n by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (le_max_right N 1 : 1 ≤ n))]
    nlinarith
  have hn_le : (n : ℝ) ≤ (8 * C / 3) ^ 2 := by
    calc
      (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hnpos.le).symm
      _ ≤ (8 * C / 3) ^ 2 := pow_le_pow_left₀ hsqrt_pos.le hsqrt_le 2
  have hN_lt : ((8 * C / 3) ^ 2) < (n : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_max_left N 1 : N ≤ n))
  linarith

end BernsteinAbsHalf

/-! ### Counterexample to Literal Lemma 2.6 -/

section Lemma26Counterexample

/-- Disproof of the literal inequality stated in Lemma 2.6 (`main.tex`, lines 308–310): for
`L = id` and `f = periodicCos`, `|L f x - f x| < C |L 1 x - x + L cos x - cos x + L sin x - sin x|`
fails because the left-hand side is `0` while strict inequality `< 0` cannot hold. -/
theorem not_literal_lemma26_periodic :
    ¬ ∀ (f : C(AddCircle (2 * Real.pi), ℝ)),
      ∃ C > 0, ∀ (L : C(AddCircle (2 * Real.pi), ℝ) →ₚ[ℝ] C(AddCircle (2 * Real.pi), ℝ))
        (x : ℝ),
        |L f (x : AddCircle (2 * Real.pi)) - f (x : AddCircle (2 * Real.pi))| <
          C * |(L 1 (x : AddCircle (2 * Real.pi)) - x) +
            (L periodicCos (x : AddCircle (2 * Real.pi)) - Real.cos x) +
            (L periodicSin (x : AddCircle (2 * Real.pi)) - Real.sin x)| := by
  intro hall
  obtain ⟨C, _, hbound⟩ := hall periodicCos
  have h0 := hbound (PositiveLinearMap.id ℝ C(AddCircle (2 * Real.pi), ℝ)) 1
  simp at h0

end Lemma26Counterexample

/-! ### Counterexample to Unguarded Matrix Hypothesis in Corollary 3.6 -/

section ZeroMatrixCounterexample

/-- For the non-negative zero matrix `A = 0`, the `A`-strong convergence condition
`∑' j, A n j * ‖x j - L‖ → 0` holds simultaneously for distinct limits `L = 0` and `L = 1`
(demonstrating why Corollary 3.6 requires non-vanishing row sums). -/
theorem zeroMatrix_aStrong_nonunique :
    ∃ (A : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (L₁ L₂ : ℝ),
      (∀ i j, 0 ≤ A i j) ∧
      L₁ ≠ L₂ ∧
      (∀ n, Summable (fun j ↦ A n j * ‖x j - L₁‖)) ∧
      Filter.Tendsto (fun n ↦ ∑' j, A n j * ‖x j - L₁‖) Filter.atTop (nhds 0) ∧
      (∀ n, Summable (fun j ↦ A n j * ‖x j - L₂‖)) ∧
      Filter.Tendsto (fun n ↦ ∑' j, A n j * ‖x j - L₂‖) Filter.atTop (nhds 0) := by
  refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, 0, 1, fun _ _ ↦ le_rfl, zero_ne_one, ?_, ?_, ?_, ?_⟩
  · intro _; simp
  · simp
  · intro _; simp
  · simp

end ZeroMatrixCounterexample

/-! ### Counterexample to Unguarded Corollary 3.7 for `f(x) = log(x + 1)` -/

section LogModulusCounterexample

private lemma sum_inv_Icc_le_one_add_log_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [Real.log_one]
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem, add_comm]
    have hle_m := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
    rw [Real.log_div hmpos.ne' hm1pos.ne'] at hle_m
    have hdiff_m : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast
      have hne : (m : ℝ) + 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith

private lemma sum_inv_Icc_le_one_add_log (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  by_cases hn : n = 0
  · subst hn; simp [Real.log_one]
  · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 := sum_inv_Icc_le_one_add_log_of_pos (Nat.pos_of_ne_zero hn)
    have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
      Real.log_le_log hpos (by linarith)
    linarith

private lemma log_one_add_le_two_sqrt {y : ℝ} (hy : 0 ≤ y) :
    Real.log (y + 1) ≤ 2 * Real.sqrt y := by
  have hsq : y + 1 ≤ (Real.sqrt y + 1) ^ 2 := by
    have hmul : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy
    nlinarith [Real.sqrt_nonneg y]
  have h1 : Real.log (y + 1) ≤ Real.log ((Real.sqrt y + 1) ^ 2) :=
    Real.log_le_log (by linarith) hsq
  rw [Real.log_pow] at h1
  have h2 : Real.log (Real.sqrt y + 1) ≤ Real.sqrt y := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y + 1 by positivity)]
  push_cast at h1
  linarith

/-- Disproof of Corollary 3.7 for `f`-strong Cesàro convergence when the unbounded modulus `f`
is not compatible (`main.tex`, lines 484–501): for `f(x) = Real.log (x + 1)` and classical
Bernstein operators `B_n` on `C([0, 1], ℝ)`, `B_n e_i → e_i` in `f`-strong Cesàro sense for
`e_i ∈ {1, t, t^2}`, whereas `B_n absHalfUnitInterval` does NOT `f`-strong Cesàro converge to
`absHalfUnitInterval`. -/
theorem logModulus_bernstein_test_and_not_absHalf :
    let f : ℝ → ℝ := fun x ↦ Real.log (x + 1)
    SequenceSpace.IsUnboundedModulus f ∧
      SequenceSpace.TendstoModulusCesaro f
        (fun n ↦ bernsteinPosLinearMap n algTestZero) algTestZero ∧
      SequenceSpace.TendstoModulusCesaro f
        (fun n ↦ bernsteinPosLinearMap n algTestOne) algTestOne ∧
      SequenceSpace.TendstoModulusCesaro f
        (fun n ↦ bernsteinPosLinearMap n algTestTwo) algTestTwo ∧
      ¬ SequenceSpace.TendstoModulusCesaro f
        (fun n ↦ bernsteinPosLinearMap n absHalfUnitInterval) absHalfUnitInterval := by
  dsimp only
  refine ⟨SequenceSpace.isUnboundedModulus_log_add_one, ?_, ?_, ?_, ?_⟩
  · rw [SequenceSpace.tendstoModulusCesaro_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hsum :
        (∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestZero - algTestZero‖) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have heq : bernsteinPosLinearMap k algTestZero = algTestZero := by
        simp [algTestZero_def]
      simp [heq]
    simp [hsum]
  · rw [SequenceSpace.tendstoModulusCesaro_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hsum :
        (∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestOne - algTestOne‖) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by
        simp only [Finset.mem_Icc] at hk; omega
      have heq : bernsteinPosLinearMap k algTestOne = algTestOne := by
        ext x
        have hcm := bernsteinPosLinearMap_centralMoment_one hk0 x
        rw [(bernsteinPosLinearMap k).centralMoment_one x, bernsteinPosLinearMap_one] at hcm
        change bernsteinPosLinearMap k algTestOne x - (x : ℝ) * 1 = 0 at hcm
        rw [algTestOne_apply]
        linarith
      simp [heq]
    simp [hsum]
  · rw [SequenceSpace.tendstoModulusCesaro_iff]
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have hupper : Tendsto (fun n : ℕ ↦
        (2 * Real.sqrt (1 + Real.log ((n : ℝ) + 1))) / Real.log ((n : ℝ) + 1)) atTop (nhds 0) := by
      have hinv : Tendsto (fun n : ℕ ↦ 2 * (1 / Real.sqrt (Real.log ((n : ℝ) + 1))) +
          2 * (1 / Real.log ((n : ℝ) + 1))) atTop (nhds 0) := by
        have h1 :
            Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt (Real.log ((n : ℝ) + 1))) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hlog_top)
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlog_top
        simpa using (h1.const_mul 2).add (h2.const_mul 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
        positivity
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
        have hsqrt_le : Real.sqrt (1 + Real.log ((n : ℝ) + 1)) ≤
            1 + Real.sqrt (Real.log ((n : ℝ) + 1)) := by
          have hsq : 1 + Real.log ((n : ℝ) + 1) ≤ (1 + Real.sqrt (Real.log ((n : ℝ) + 1))) ^ 2 := by
            have hm := Real.mul_self_sqrt hlog_pos.le
            nlinarith [Real.sqrt_nonneg (Real.log ((n : ℝ) + 1))]
          calc
            Real.sqrt (1 + Real.log ((n : ℝ) + 1))
              ≤ Real.sqrt ((1 + Real.sqrt (Real.log ((n : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = 1 + Real.sqrt (Real.log ((n : ℝ) + 1)) := Real.sqrt_sq (by positivity)
        have hsq_u : Real.sqrt (Real.log ((n : ℝ) + 1)) * Real.sqrt (Real.log ((n : ℝ) + 1)) =
            Real.log ((n : ℝ) + 1) := Real.mul_self_sqrt hlog_pos.le
        have hdiv_eq : Real.sqrt (Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) =
            1 / Real.sqrt (Real.log ((n : ℝ) + 1)) := by
          have hspos : 0 < Real.sqrt (Real.log ((n : ℝ) + 1)) := Real.sqrt_pos.mpr hlog_pos
          rw [div_eq_div_iff hlog_pos.ne' hspos.ne', one_mul, hsq_u]
        calc
          (2 * Real.sqrt (1 + Real.log ((n : ℝ) + 1))) / Real.log ((n : ℝ) + 1)
            ≤ (2 * (1 + Real.sqrt (Real.log ((n : ℝ) + 1)))) / Real.log ((n : ℝ) + 1) := by gcongr
          _ = 2 * (1 / Real.sqrt (Real.log ((n : ℝ) + 1))) + 2 * (1 / Real.log ((n : ℝ) + 1)) := by
              rw [← hdiv_eq]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      exact div_nonneg (Real.log_nonneg (by linarith)) hlog_pos.le
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
      have hsum_le :
          (∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖) ≤
            1 + Real.log ((n : ℝ) + 1) := by
        calc
          (∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖)
            ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
              have h0 : ‖bernsteinPosLinearMap k algTestZero - algTestZero‖ = 0 := by
                have heq : bernsteinPosLinearMap k algTestZero = algTestZero := by
                  simp [algTestZero_def]
                rw [heq, sub_self, norm_zero]
              have h1 : ‖bernsteinPosLinearMap k algTestOne - algTestOne‖ = 0 := by
                have heq : bernsteinPosLinearMap k algTestOne = algTestOne := by
                  ext x
                  have hcm := bernsteinPosLinearMap_centralMoment_one hk0 x
                  rw [(bernsteinPosLinearMap k).centralMoment_one x,
                    bernsteinPosLinearMap_one] at hcm
                  change bernsteinPosLinearMap k algTestOne x - (x : ℝ) * 1 = 0 at hcm
                  rw [algTestOne_apply]
                  linarith
                rw [heq, sub_self, norm_zero]
              have htot := bernstein_test_norm_sum_eq hk0
              rw [h0, h1] at htot
              have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
              linarith [show 1 / (4 * (k : ℝ)) ≤ 1 / (k : ℝ) by
                exact div_le_div_of_nonneg_left zero_le_one hkpos (by linarith)]
          _ ≤ 1 + Real.log ((n : ℝ) + 1) := sum_inv_Icc_le_one_add_log n
      have hnum_le :
          Real.log ((∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖) + 1) ≤
            2 * Real.sqrt (1 + Real.log ((n : ℝ) + 1)) := by
        calc
          Real.log ((∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖) + 1)
            ≤ Real.log ((1 + Real.log ((n : ℝ) + 1)) + 1) := by
              refine Real.log_le_log ?_ (by linarith)
              have hsum_nn :
                  0 ≤ ∑ k ∈ Finset.Icc 1 n, ‖bernsteinPosLinearMap k algTestTwo - algTestTwo‖ :=
                Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              linarith
          _ ≤ 2 * Real.sqrt (1 + Real.log ((n : ℝ) + 1)) :=
              log_one_add_le_two_sqrt (by linarith)
      exact div_le_div_of_nonneg_right hnum_le hlog_pos.le
  · rw [SequenceSpace.tendstoModulusCesaro_iff, Metric.tendsto_atTop]
    intro hconv
    obtain ⟨N, hN⟩ := hconv (1 / 4) (by norm_num)
    let n : ℕ := max N 20000
    have hn_ge_N : N ≤ n := le_max_left N 20000
    have hn_ge_big : 20000 ≤ n := le_max_right N 20000
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog_pos : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (show 1 < n + 1 by omega))
    have hsum_ge : (3 / 32 : ℝ) * Real.sqrt n ≤
        ∑ k ∈ Finset.Icc 1 n,
          ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖ := by
      have hterm : ∀ k ∈ Finset.Icc 1 n,
          3 / (32 * Real.sqrt n) ≤
            ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖ := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk0 : k ≠ 0 := by omega
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
        have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk.2
        have hsqrt_le : Real.sqrt k ≤ Real.sqrt n := Real.sqrt_le_sqrt hkn
        calc
          3 / (32 * Real.sqrt n) ≤ 3 / (32 * Real.sqrt k) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          _ ≤ ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖ :=
            bernstein_absHalf_norm_ge hk0
      calc
        (3 / 32 : ℝ) * Real.sqrt n = (n : ℝ) * (3 / (32 * Real.sqrt n)) := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnpos.le
          calc
            (3 / 32 : ℝ) * Real.sqrt n
              = (3 * (Real.sqrt n * Real.sqrt n)) / (32 * Real.sqrt n) := by
                  have hspos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
                  field_simp
            _ = (n : ℝ) * (3 / (32 * Real.sqrt n)) := by rw [hsq]; ring
        _ = ∑ _k ∈ Finset.Icc 1 n, 3 / (32 * Real.sqrt n) := by
          simp [Nat.card_Icc]
        _ ≤ ∑ k ∈ Finset.Icc 1 n,
              ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖ :=
          Finset.sum_le_sum hterm
    have hfourth : Real.sqrt (Real.sqrt ((n : ℝ) + 1)) ≤ (3 / 32 : ℝ) * Real.sqrt n + 1 := by
      have hn_real : (20000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge_big
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnpos.le
      have h4 : (n : ℝ) + 1 ≤ ((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 4 := by
        have hpow4 : ((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 4 ≥ ((3 / 32 : ℝ) * Real.sqrt n) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        have hval : ((3 / 32 : ℝ) * Real.sqrt n) ^ 4 = (81 / 1048576 : ℝ) * (n : ℝ) ^ 2 := by
          calc
            ((3 / 32 : ℝ) * Real.sqrt n) ^ 4
              = (81 / 1048576 : ℝ) *
                  ((Real.sqrt n * Real.sqrt n) * (Real.sqrt n * Real.sqrt n)) := by ring
            _ = (81 / 1048576 : ℝ) * (n : ℝ) ^ 2 := by rw [hsq]; ring
        nlinarith
      have h2 : Real.sqrt ((n : ℝ) + 1) ≤ ((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 2 := by
        calc
          Real.sqrt ((n : ℝ) + 1)
            ≤ Real.sqrt (((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 4) := Real.sqrt_le_sqrt h4
          _ = Real.sqrt ((((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 2) ^ 2) := by ring_nf
          _ = ((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 2 := Real.sqrt_sq (by positivity)
      calc
        Real.sqrt (Real.sqrt ((n : ℝ) + 1))
          ≤ Real.sqrt (((3 / 32 : ℝ) * Real.sqrt n + 1) ^ 2) := Real.sqrt_le_sqrt h2
        _ = (3 / 32 : ℝ) * Real.sqrt n + 1 := Real.sqrt_sq (by positivity)
    have hlog_ge : (1 / 4 : ℝ) * Real.log ((n : ℝ) + 1) ≤
        Real.log ((∑ k ∈ Finset.Icc 1 n,
          ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖) + 1) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt ((n : ℝ) + 1))) ≤
          Real.log ((∑ k ∈ Finset.Icc 1 n,
            ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖) + 1) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)] at h1
      linarith
    have hdist := hN n hn_ge_N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by linarith) hlog_pos.le)] at hdist
    have hge_quarter : (1 / 4 : ℝ) ≤
        Real.log ((∑ k ∈ Finset.Icc 1 n,
          ‖bernsteinPosLinearMap k absHalfUnitInterval - absHalfUnitInterval‖) + 1) /
          Real.log ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hlog_pos]
      exact hlog_ge
    linarith

end LogModulusCounterexample

end Papers.arxiv_2307_02515
