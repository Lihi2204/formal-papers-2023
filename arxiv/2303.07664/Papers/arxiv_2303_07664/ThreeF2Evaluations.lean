module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, Mykola A. Shpot, "Two
   closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$",
   arXiv:2303.07664, https://arxiv.org/abs/2303.07664. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FrobeniusSolution
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
import PaperLib.Analysis.SpecialFunctions.LogSine
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2303_07664.ClausenEvaluations
import Papers.arxiv_2303_07664.EvenOddHypergeometric

/-!
# Closed-Form Evaluations of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid \pm 1/4)$

This module formalizes the central-binomial series expansions, golden-ratio dilogarithm special
values, and the three closed-form evaluations of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid \pm 1/4)$
used in Sections 3 and 4 of Arjun K. Rathie and Mykola A. Shpot, *"Two closed-form evaluations for
the generalized hypergeometric function ${}_4F_3(\frac1{16})$"* (`arXiv:2303.07664`):

1. **Central-binomial series forms**:
   `ascPochhammer_one_half_div_three_half`, `generalizedCoeff_threeF2_half`,
   `hasSum_threeF2_half_series`, and `hasSum_threeF2_half_alt_series`.
2. **Dilogarithm functional equations and golden-ratio values**:
   `polylog_two_sq_add_polylog_two_neg`, `landen_polylog_two`,
   `polylog_two_inv_goldenRatio`, `polylog_two_inv_goldenRatio_sq`, and
   `polylog_two_neg_inv_goldenRatio` (stated directly on Mathlib's `Real.goldenRatio⁻¹`).
3. **Closed-form ${}_3F_2(\pm 1/4)$ evaluations**:
   - `\eqref{5*}` (`threeF2_half_one_fourth_eq_clausen`):
     ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid 1/4) = \mathrm{Cl}_2(\pi / 3)$, proved by termwise
     integration of the $\arcsin s / s$ expansion and log-sine reduction.
   - `\eqref{RP2}` (`threeF2_half_one_fourth_eq`):
     ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid 1/4) = \frac{1}{2\sqrt{3}}\psi'(1/3) -
     \frac{\pi^2}{3\sqrt{3}}$.
   - `\eqref{RP1}` (`threeF2_half_neg_one_fourth_eq`):
     ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid -1/4) = \frac{\pi^2}{10}$, proved by termwise
     integration of the $\mathrm{arsinh}\, s / s$ expansion and dilogarithmic antidifferentiation.

## Main declarations

* `Papers.arxiv_2303_07664.ascPochhammer_one_half_div_three_half`,
  `Papers.arxiv_2303_07664.generalizedCoeff_threeF2_half`,
  `Papers.arxiv_2303_07664.hasSum_threeF2_half_series`,
  `Papers.arxiv_2303_07664.hasSum_threeF2_half_alt_series`.
* `Papers.arxiv_2303_07664.polylog_two_sq_add_polylog_two_neg`,
  `Papers.arxiv_2303_07664.landen_polylog_two`,
  `Papers.arxiv_2303_07664.polylog_two_inv_goldenRatio`,
  `Papers.arxiv_2303_07664.polylog_two_inv_goldenRatio_sq`,
  `Papers.arxiv_2303_07664.polylog_two_neg_inv_goldenRatio`.
* `Papers.arxiv_2303_07664.threeF2_half_one_fourth_eq_clausen`,
  `Papers.arxiv_2303_07664.threeF2_half_one_fourth_eq`,
  `Papers.arxiv_2303_07664.threeF2_half_neg_one_fourth_eq`.

## Source correspondence

* `main.tex`:
  - Section 3 (`\eqref{RP1}`, `main.tex:193-195`): `threeF2_half_neg_one_fourth_eq`.
  - Section 3 (`\eqref{RP2}`, `main.tex:197-201`): `threeF2_half_one_fourth_eq`.
  - Section 4, Remark 3 (`\eqref{BC}`, `\eqref{5*}`, `main.tex:323-330,343-345`):
    `ascPochhammer_one_half_div_three_half`, `generalizedCoeff_threeF2_half`,
    `hasSum_threeF2_half_series`, `threeF2_half_one_fourth_eq_clausen`.
  - Section 4, Remark 4 (`\eqref{BZ9}`, `main.tex:394-396`): `hasSum_threeF2_half_alt_series`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_07664

open Filter MeasureTheory Polynomial Set
open scoped Topology

/-! ### 1. Central-Binomial Series Forms of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid \pm t^2)$ -/

section SeriesForms

private lemma ascPochhammer_three_half_ne_zero {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (ascPochhammer K k).eval (3 / 2 : K) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    have hnum : ((2 * k + 3 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrew : (3 / 2 : K) + (k : K) = ((2 * k + 3 : ℕ) : K) / 2 := by
      push_cast; field_simp [h2]; ring
    rw [hrew]
    exact div_ne_zero hnum h2

/-- Quotient identity `(1 / 2)_k / (3 / 2)_k = 1 / (2 * k + 1)` over any field of characteristic
zero. -/
theorem ascPochhammer_one_half_div_three_half {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (ascPochhammer K k).eval (1 / 2 : K) / (ascPochhammer K k).eval (3 / 2 : K) =
      1 / (2 * (k : K) + 1) := by
  have hmul : (ascPochhammer K k).eval (1 / 2 : K) * (2 * (k : K) + 1) =
      (ascPochhammer K k).eval (3 / 2 : K) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have h1 : (1 / 2 : K) + (k : K) = (2 * (k : K) + 1) / 2 := by field_simp [h2]; ring
      have h3 : (3 / 2 : K) + (k : K) = (2 * ((k + 1 : ℕ) : K) + 1) / 2 := by
        push_cast; field_simp [h2]; ring
      rw [h1, h3]
      calc (ascPochhammer K k).eval (1 / 2 : K) * ((2 * (k : K) + 1) / 2) *
              (2 * ((k + 1 : ℕ) : K) + 1)
          = ((ascPochhammer K k).eval (1 / 2 : K) * (2 * (k : K) + 1)) *
              ((2 * ((k + 1 : ℕ) : K) + 1) / 2) := by ring
        _ = (ascPochhammer K k).eval (3 / 2 : K) * ((2 * ((k + 1 : ℕ) : K) + 1) / 2) := by
            rw [ih]
  have hden1 : (ascPochhammer K k).eval (3 / 2 : K) ≠ 0 := ascPochhammer_three_half_ne_zero k
  have hden2 : 2 * (k : K) + 1 ≠ 0 := by
    have h := (Nat.cast_ne_zero (R := K)).mpr (show 2 * k + 1 ≠ 0 by omega)
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  rw [div_eq_div_iff hden1 hden2, one_mul, hmul]

/-- Explicit coefficient formula for ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid x)$ in terms of
`Real.centralBinomHalf`. -/
theorem generalizedCoeff_threeF2_half (x : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] x k =
      Real.centralBinomHalf k / (2 * (k : ℝ) + 1) ^ 2 * x ^ k := by
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hrat := ascPochhammer_one_half_div_three_half (K := ℝ) k
  have h3 : (ascPochhammer ℝ k).eval (3 / 2 : ℝ) ≠ 0 := ascPochhammer_three_half_ne_zero k
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have heq : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * (ascPochhammer ℝ k).eval (1 / 2 : ℝ) *
      (ascPochhammer ℝ k).eval (1 / 2 : ℝ) * x ^ k /
        ((k.factorial : ℝ) * ((ascPochhammer ℝ k).eval (3 / 2 : ℝ) *
          (ascPochhammer ℝ k).eval (3 / 2 : ℝ))) =
      ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (k.factorial : ℝ)) *
        ((ascPochhammer ℝ k).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval (3 / 2 : ℝ)) ^ 2 *
        x ^ k := by
    field_simp [h3, hk]
  rw [heq, ← Real.centralBinomHalf_eq_ascPochhammer_div_factorial, hrat]
  have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h2k]

private lemma nonResonantLower_three_half :
    Hypergeometric.NonResonantLower (Complex.ofReal ∘ (![3 / 2, 3 / 2] : Fin 2 → ℝ)) := by
  intro j m h0
  have hre := congrArg Complex.re h0
  simp only [Function.comp_apply, Complex.add_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.zero_re] at hre
  have hv : (![(3 / 2 : ℝ), 3 / 2] : Fin 2 → ℝ) j = 3 / 2 := by fin_cases j <;> rfl
  rw [hv] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Series representation of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid t^2)$ for $|t| < 1$. -/
theorem hasSum_threeF2_half_series {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k * t ^ (2 * k) / (2 * (k : ℝ) + 1) ^ 2)
      (Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (t ^ 2)) := by
  have ht2 : |t ^ 2| < 1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg t]
  have h := hasSum_generalized_real_of_abs_lt_one (by decide : 3 ≤ 2 + 1)
    ![1 / 2, 1 / 2, 1 / 2] nonResonantLower_three_half ht2
  refine h.congr_fun fun k ↦ ?_
  rw [generalizedCoeff_threeF2_half, one_pow, mul_one, ← pow_mul]
  ring

/-- Alternating series representation of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid -t^2)$ for
$|t| < 1$. -/
theorem hasSum_threeF2_half_alt_series {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * t ^ (2 * k) / (2 * (k : ℝ) + 1) ^ 2)
      (Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(t ^ 2))) := by
  have ht2 : |-(t ^ 2)| < 1 := by
    rw [abs_neg, abs_pow]
    nlinarith [abs_nonneg t]
  have h := hasSum_generalized_real_of_abs_lt_one (by decide : 3 ≤ 2 + 1)
    ![1 / 2, 1 / 2, 1 / 2] nonResonantLower_three_half ht2
  refine h.congr_fun fun k ↦ ?_
  rw [generalizedCoeff_threeF2_half, one_pow, mul_one, neg_eq_neg_one_mul (t ^ 2), mul_pow,
    ← pow_mul]
  ring

end SeriesForms

/-! ### 2. Dilogarithm Functional Identities and Golden-Ratio Special Values -/

section DilogarithmIdentities

private lemma inv_goldenRatio_eq : Real.goldenRatio⁻¹ = (Real.sqrt 5 - 1) / 2 := by
  rw [Real.inv_goldenRatio, Real.goldenConj]
  ring

private lemma inv_goldenRatio_pos : 0 < Real.goldenRatio⁻¹ :=
  inv_pos.mpr Real.goldenRatio_pos

private lemma inv_goldenRatio_lt_one : Real.goldenRatio⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma inv_goldenRatio_sq_add_self :
    Real.goldenRatio⁻¹ ^ 2 + Real.goldenRatio⁻¹ = 1 := by
  rw [inv_goldenRatio_eq]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * hsq

private lemma one_sub_inv_goldenRatio : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
  linarith [inv_goldenRatio_sq_add_self]

private lemma one_add_inv_goldenRatio : 1 + Real.goldenRatio⁻¹ = Real.goldenRatio := by
  rw [inv_goldenRatio_eq, Real.goldenRatio]
  ring

/-- Duplication identity for the dilogarithm on the closed unit disk:
$\mathrm{Li}_2(z) + \mathrm{Li}_2(-z) = \frac{1}{2}\mathrm{Li}_2(z^2)$ for $\|z\| \le 1$. -/
theorem polylog_two_sq_add_polylog_two_neg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    TauCeti.Polylog.polylog 2 z + TauCeti.Polylog.polylog 2 (-z) =
      (1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (z ^ 2) := by
  let a : ℕ → ℂ := fun n ↦
    z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) + (-z) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  have hz_neg : ‖-z‖ ≤ 1 := by simpa using hz
  have hz_sq : ‖z ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  have hadd : HasSum a (TauCeti.Polylog.polylog 2 z + TauCeti.Polylog.polylog 2 (-z)) :=
    (TauCeti.Polylog.hasSum_polylog_two hz).add (TauCeti.Polylog.hasSum_polylog_two hz_neg)
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) 0 := by
    have h0 : (fun k : ℕ ↦ a (2 * k)) = fun _ ↦ 0 := by
      funext k
      dsimp only [a]
      simp only [pow_succ, pow_mul]
      ring
    rw [h0]
    exact hasSum_zero
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1))
      ((1 / 2 : ℂ) * TauCeti.Polylog.polylog 2 (z ^ 2)) := by
    have hbase := (TauCeti.Polylog.hasSum_polylog_two hz_sq).mul_left (1 / 2 : ℂ)
    refine hbase.congr_fun fun k ↦ ?_
    dsimp only [a]
    have hpow1 : z ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    have hpow2 : (-z) ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_sq]
    have hden : ((2 * k + 1 : ℕ) + 1 : ℂ) = 2 * (k + 1 : ℂ) := by push_cast; ring
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [hpow1, hpow2, hden]
    field_simp [hk]
    ring
  have heq := hadd.unique (heven.even_add_odd hodd)
  simpa only [zero_add] using heq

/-- Landen's transformation for the dilogarithm on $[0, 1)$:
$\mathrm{Li}_2(x) + \mathrm{Li}_2\!\left(\frac{x}{x - 1}\right) + \frac{1}{2}\log^2(1 - x) = 0$.
-/
theorem landen_polylog_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    TauCeti.Polylog.polylog 2 (x : ℂ) +
        TauCeti.Polylog.polylog 2 ((x / (x - 1) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (Complex.log ((1 - x : ℝ) : ℂ)) ^ 2 = 0 := by
  let g : ℝ → ℂ := fun t ↦
    TauCeti.Polylog.polylog 2 (t : ℂ) +
      TauCeti.Polylog.polylog 2 ((t / (t - 1) : ℝ) : ℂ) +
      (1 / 2 : ℂ) * (Complex.log ((1 - t : ℝ) : ℂ)) ^ 2
  change g x = 0
  have hg0 : g 0 = 0 := by simp [g]
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · exact hg0
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have htm1 : t - 1 ≠ 0 := by linarith [ht.2]
    have hw1_slit : 1 - (t : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith [ht.2])
    have hw1_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hd1 : HasDerivAt (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 (s : ℂ))
        (-Complex.log (1 - (t : ℂ)) / (t : ℂ)) t := by
      have h :=
        ((TauCeti.Polylog.hasDerivAt_polylog_two hw1_slit hw1_ne).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt t (hasDerivAt_id t).ofReal_comp
      simpa [Function.comp_def, smul_eq_mul] using h
    let w : ℝ → ℝ := fun s ↦ s / (s - 1)
    have hw_deriv : HasDerivAt w (-(1 / (t - 1) ^ 2)) t := by
      have h := (hasDerivAt_id t).div ((hasDerivAt_id t).sub (hasDerivAt_const t (1 : ℝ))) htm1
      refine h.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]
      field_simp [htm1]
      ring
    have hw_slit : 1 - ((w t : ℝ) : ℂ) ∈ Complex.slitPlane := by
      left
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, w]
      have heq : 1 - t / (t - 1) = 1 / (1 - t) := by field_simp [htm1, ht1]; ring
      rw [heq]
      exact div_pos one_pos (by linarith [ht.2])
    have hw_ne : ((w t : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr ?_
      exact div_ne_zero ht0 htm1
    have hd2 : HasDerivAt (fun s : ℝ ↦ TauCeti.Polylog.polylog 2 ((w s : ℝ) : ℂ))
        ((-Complex.log (1 - ((w t : ℝ) : ℂ)) / ((w t : ℝ) : ℂ)) *
          ((-(1 / (t - 1) ^ 2) : ℝ) : ℂ)) t := by
      have h := ((TauCeti.Polylog.hasDerivAt_polylog_two hw_slit hw_ne).hasFDerivAt.restrictScalars
        ℝ).comp_hasDerivAt t hw_deriv.ofReal_comp
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
    have hsub_deriv : HasDerivAt (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ)) (-1 : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).ofReal_comp
    have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Complex.log ((1 - s : ℝ) : ℂ))
        ((-1 : ℂ) / ((1 - t : ℝ) : ℂ)) t :=
      HasDerivAt.clog_real hsub_deriv (by simpa using hw1_slit)
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℂ) * (Complex.log ((1 - s : ℝ) : ℂ)) ^ 2)
        ((1 / 2 : ℂ) * (2 * Complex.log ((1 - t : ℝ) : ℂ) ^ (2 - 1) *
          ((-1 : ℂ) / ((1 - t : ℝ) : ℂ)))) t :=
      (hlog_deriv.pow 2).const_mul (1 / 2 : ℂ)
    refine ((hd1.add hd2).add hd3).congr_deriv ?_
    have h1w : 1 - ((w t : ℝ) : ℂ) = (((1 - t : ℝ)⁻¹ : ℝ) : ℂ) := by
      have heq : 1 - w t = (1 - t)⁻¹ := by
        dsimp only [w]
        field_simp [htm1, ht1]
        ring
      rw [← heq]
      push_cast
      rfl
    have hlog1 : Complex.log (1 - (t : ℂ)) = (Real.log (1 - t) : ℂ) := by
      rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log (by linarith [ht.2])]
    have hlog2 : Complex.log (1 - ((w t : ℝ) : ℂ)) = (-Real.log (1 - t) : ℂ) := by
      rw [h1w, ← Complex.ofReal_log (inv_nonneg.mpr (by linarith [ht.2])), Real.log_inv]
      push_cast
      rfl
    have hlog3 : Complex.log ((1 - t : ℝ) : ℂ) = (Real.log (1 - t) : ℂ) :=
      (Complex.ofReal_log (by linarith [ht.2])).symm
    rw [hlog1, hlog2, hlog3]
    dsimp only [w]
    push_cast
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have h1tC : (1 - (t : ℂ)) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne ht.2.ne.symm)
    rw [show (t : ℂ) - 1 = -(1 - (t : ℂ)) by ring]
    field_simp [htC, h1tC]
    ring
  have hconst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, g t = g x := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hg_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hg_deriv u hu).deriv) ht ⟨hx_pos, hx1⟩
  have hcont_g0 : ContinuousAt g 0 := by
    have hp0 : ContinuousAt (TauCeti.Polylog.polylog 2) 0 :=
      TauCeti.Polylog.continuousOn_polylog_two_closedBall.continuousAt
        (Metric.closedBall_mem_nhds 0 zero_lt_one)
    have h1 : ContinuousAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 (t : ℂ)) 0 := by
      have hp0' : ContinuousAt (TauCeti.Polylog.polylog 2) ((0 : ℝ) : ℂ) := by simpa using hp0
      exact hp0'.comp Complex.continuous_ofReal.continuousAt
    have hw0 : ContinuousAt (fun t : ℝ ↦ ((t / (t - 1) : ℝ) : ℂ)) 0 := by
      have hw_r : ContinuousAt (fun t : ℝ ↦ t / (t - 1)) 0 :=
        continuousAt_id.div (continuousAt_id.sub continuousAt_const) (by norm_num)
      exact Complex.continuous_ofReal.continuousAt.comp hw_r
    have h2 : ContinuousAt (fun t : ℝ ↦ TauCeti.Polylog.polylog 2 ((t / (t - 1) : ℝ) : ℂ)) 0 := by
      have hp_w : ContinuousAt (TauCeti.Polylog.polylog 2) ((((0 : ℝ) / (0 - 1) : ℝ) : ℂ)) := by
        simpa using hp0
      exact ContinuousAt.comp (f := fun t : ℝ ↦ ((t / (t - 1) : ℝ) : ℂ))
        (g := TauCeti.Polylog.polylog 2) hp_w hw0
    have hlog0 : ContinuousAt (fun t : ℝ ↦ Complex.log ((1 - t : ℝ) : ℂ)) 0 :=
      (Complex.differentiableAt_log (by simp [Complex.mem_slitPlane_iff])).continuousAt.comp
        (by fun_prop)
    exact (h1.add h2).add (continuousAt_const.mul (hlog0.pow 2))
  have hlim_val : Tendsto g (𝓝[>] 0) (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact (hconst t ht).symm
  have hlim_zero : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hcont_g0.tendsto.mono_left nhdsWithin_le_nhds
  exact (tendsto_nhds_unique hlim_val hlim_zero).trans hg0

/-- Golden-ratio dilogarithm evaluation:
$\mathrm{Li}_2(\varphi^{-1}) = \frac{\pi^2}{10} - \log^2 \varphi$. -/
theorem polylog_two_inv_goldenRatio :
    TauCeti.Polylog.polylog 2 ((Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 10 - (Real.log Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
  have hrefl :=
    TauCeti.Polylog.polylog_two_add_polylog_two_one_sub (z := ((Real.goldenRatio⁻¹ : ℝ) : ℂ))
      (Or.inl (by rw [Complex.ofReal_re]; exact h0))
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith))
  have h1sub : (1 : ℂ) - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← one_sub_inv_goldenRatio]; push_cast; rfl
  rw [h1sub, ← Complex.ofReal_log h0.le, ← Complex.ofReal_log (sq_nonneg Real.goldenRatio⁻¹),
    Real.log_pow, Real.log_inv, Nat.cast_ofNat] at hrefl
  have hlanden := landen_polylog_two (sq_nonneg Real.goldenRatio⁻¹) (by nlinarith)
  have harg_landen : ((Real.goldenRatio⁻¹ ^ 2 / (Real.goldenRatio⁻¹ ^ 2 - 1) : ℝ) : ℂ) =
      ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    congr 1
    have hneg : Real.goldenRatio⁻¹ ^ 2 - 1 = -Real.goldenRatio⁻¹ := by
      linarith [inv_goldenRatio_sq_add_self]
    rw [hneg, div_neg, sq, mul_div_cancel_right₀ _ h0.ne']
  have h1sub_sq : ((1 - Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    congr 1; linarith [inv_goldenRatio_sq_add_self]
  rw [harg_landen, h1sub_sq, ← Complex.ofReal_log h0.le, Real.log_inv] at hlanden
  have hdup := polylog_two_sq_add_polylog_two_neg (z := ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1.le)
  have hneg_cast : -((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hsq_cast : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ^ 2 = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hneg_cast, hsq_cast] at hdup
  push_cast at hrefl hlanden hdup ⊢
  linear_combination (3 / 5 : ℂ) * hrefl - (2 / 5 : ℂ) * hlanden + (2 / 5 : ℂ) * hdup

/-- Squared golden-ratio dilogarithm evaluation:
$\mathrm{Li}_2(\varphi^{-2}) = \frac{\pi^2}{15} - \log^2 \varphi$. -/
theorem polylog_two_inv_goldenRatio_sq :
    TauCeti.Polylog.polylog 2 ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) =
      ((Real.pi ^ 2 / 15 - (Real.log Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
  have hrefl :=
    TauCeti.Polylog.polylog_two_add_polylog_two_one_sub (z := ((Real.goldenRatio⁻¹ : ℝ) : ℂ))
      (Or.inl (by rw [Complex.ofReal_re]; exact h0))
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith))
  have h1sub : (1 : ℂ) - ((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [← one_sub_inv_goldenRatio]; push_cast; rfl
  rw [h1sub, ← Complex.ofReal_log h0.le, ← Complex.ofReal_log (sq_nonneg Real.goldenRatio⁻¹),
    Real.log_pow, Real.log_inv, Nat.cast_ofNat, polylog_two_inv_goldenRatio] at hrefl
  push_cast at hrefl ⊢
  linear_combination hrefl

/-- Negative golden-ratio dilogarithm evaluation:
$\mathrm{Li}_2(-\varphi^{-1}) = -\frac{\pi^2}{15} + \frac{1}{2}\log^2 \varphi$. -/
theorem polylog_two_neg_inv_goldenRatio :
    TauCeti.Polylog.polylog 2 ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) =
      ((-Real.pi ^ 2 / 15 + (1 / 2 : ℝ) * (Real.log Real.goldenRatio) ^ 2 : ℝ) : ℂ) := by
  have h0 : 0 < Real.goldenRatio⁻¹ := inv_goldenRatio_pos
  have h1 : Real.goldenRatio⁻¹ < 1 := inv_goldenRatio_lt_one
  have hdup := polylog_two_sq_add_polylog_two_neg (z := ((Real.goldenRatio⁻¹ : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1.le)
  have hneg_cast : -((Real.goldenRatio⁻¹ : ℝ) : ℂ) = ((-Real.goldenRatio⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have hsq_cast : ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ^ 2 = ((Real.goldenRatio⁻¹ ^ 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hneg_cast, hsq_cast, polylog_two_inv_goldenRatio, polylog_two_inv_goldenRatio_sq] at hdup
  push_cast at hdup ⊢
  linear_combination hdup

end DilogarithmIdentities

/-! ### 3. Closed-Form Evaluations of ${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid \pm 1/4)$ -/

section Evaluations

private lemma hasSum_centralBinomHalf_arcsin {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    HasSum (fun k : ℕ ↦ Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (Real.arcsin s) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ Real.centralBinomHalf k * t ^ (2 * k)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc 0 s)) := fun k ↦
    (continuous_const.mul (continuous_pow (2 * k))).integrableOn_Ioc
  have hnorm_eq : ∀ k : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) s, ‖F k t‖ =
        Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    intro k
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) s, ‖F k t‖ = Real.centralBinomHalf k * t ^ (2 * k) := by
      intro t _
      exact Real.norm_of_nonneg (mul_nonneg (Real.centralBinomHalf_pos k).le
        ((even_two_mul k).pow_nonneg t))
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hs0, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) s, ‖F k t‖) := by
    simp_rw [hnorm_eq]
    refine (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).of_nonneg_of_le
      (fun k ↦ div_nonneg (mul_nonneg (Real.centralBinomHalf_pos k).le (pow_nonneg hs0 _))
        (by positivity))
      (fun k ↦ ?_)
    have hc : Real.centralBinomHalf k ≤ 1 := Real.centralBinomHalf_le_one k
    have hpow : s ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ k := by
      calc s ^ (2 * k + 1) = (s ^ 2) ^ k * s := by rw [pow_succ, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg s) (by nlinarith) k)
              (by linarith) hs0 (by positivity)
        _ = (1 / 4 : ℝ) ^ k := mul_one _
    have hden : 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
        ≤ 1 * (1 / 4 : ℝ) ^ k / 1 := div_le_div₀ (by positivity)
            (mul_le_mul hc hpow (pow_nonneg hs0 _) zero_le_one) zero_lt_one hden
      _ = (1 / 4 : ℝ) ^ k := by ring
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hterm : (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) s, F k t) =
      fun k : ℕ ↦ Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    funext k
    rw [← intervalIntegral.integral_of_le hs0]
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have htsum : ∫ t in Set.Ioc (0 : ℝ) s, ∑' k : ℕ, F k t = Real.arcsin s := by
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) s, ∑' k : ℕ, F k t = 1 / Real.sqrt (1 - t ^ 2) := by
      intro t ht
      have ht_abs : |t ^ 2| < 1 := by
        rw [abs_of_nonneg (sq_nonneg t)]
        nlinarith [ht.1, ht.2]
      have hs_t := Real.hasSum_centralBinomHalf_mul_pow ht_abs
      have htsum_t : ∑' k : ℕ, F k t = (1 - t ^ 2) ^ (-1 / 2 : ℝ) := by
        simpa [F, ← pow_mul] using hs_t.tsum_eq
      rw [htsum_t, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (by nlinarith [ht.1, ht.2]), ← Real.sqrt_eq_rpow, one_div]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hs0]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt Real.arcsin (1 / Real.sqrt (1 - t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hs0] at ht
      exact Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2])
    have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / Real.sqrt (1 - t ^ 2)) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hs0]
      refine continuousOn_const.div (ContinuousOn.sqrt (by fun_prop)) fun t ht ↦ ?_
      exact (Real.sqrt_pos.mpr (by nlinarith [ht.1, ht.2])).ne'
    simpa [Real.arcsin_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rwa [hterm, htsum] at hsum_int

private lemma half_mul_threeF2_one_fourth_eq_integral :
    (1 / 2 : ℝ) *
        Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (1 / 4 : ℝ) =
      ∫ s in (0 : ℝ)..(1 / 2), Real.arcsin s / s := by
  let G : ℕ → ℝ → ℝ := fun k s ↦ Real.centralBinomHalf k * s ^ (2 * k) / (2 * (k : ℝ) + 1)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Set.Ioc 0 (1 / 2))) := fun k ↦
    (((continuous_const.mul (continuous_pow (2 * k))).div_const _)).integrableOn_Ioc
  have hnorm_eq : ∀ k : ℕ,
      ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ‖G k s‖ =
        (1 / 2 : ℝ) *
          (Real.centralBinomHalf k * (1 / 2 : ℝ) ^ (2 * k) / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have hcongr : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ‖G k s‖ = G k s := fun s hs ↦
      Real.norm_of_nonneg (div_nonneg
        (mul_nonneg (Real.centralBinomHalf_pos k).le (pow_nonneg hs.1.le _)) (by positivity))
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [G]
    have hrew : (fun s : ℝ ↦ Real.centralBinomHalf k * s ^ (2 * k) / (2 * (k : ℝ) + 1)) =
        fun s : ℝ ↦ (Real.centralBinomHalf k / (2 * (k : ℝ) + 1)) * s ^ (2 * k) := by
      funext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [h2k]
  have hseries := (hasSum_threeF2_half_series (t := 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ‖G k s‖) := by
    simp_rw [hnorm_eq]
    exact hseries.summable
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hterm : (fun k : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) (1 / 2), G k s) =
      fun k : ℕ ↦ (1 / 2 : ℝ) *
        (Real.centralBinomHalf k * (1 / 2 : ℝ) ^ (2 * k) / (2 * (k : ℝ) + 1) ^ 2) := by
    funext k
    rw [← hnorm_eq k]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    exact (Real.norm_of_nonneg (div_nonneg
      (mul_nonneg (Real.centralBinomHalf_pos k).le (pow_nonneg hs.1.le _)) (by positivity))).symm
  have htsum : ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ, G k s =
      ∫ s in (0 : ℝ)..(1 / 2), Real.arcsin s / s := by
    have hcongr : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ, G k s = Real.arcsin s / s := by
      intro s hs
      have hdiv := (hasSum_centralBinomHalf_arcsin hs.1.le hs.2).div_const s
      have heq : (fun k : ℕ ↦ Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1) / s) =
          fun k : ℕ ↦ G k s := by
        funext k
        dsimp only [G]
        rw [pow_succ]
        field_simp [hs.1.ne']
      rw [heq] at hdiv
      exact hdiv.tsum_eq
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hterm, htsum] at hsum_int
  have h14 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [h14] at hseries
  exact hseries.unique hsum_int

private lemma arcsin_div_le_pi_div_two {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    Real.arcsin s / s ≤ Real.pi / 2 := by
  have hu0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.mpr hs0.le
  have hsin_low := Real.mul_le_sin hu0 (Real.arcsin_le_pi_div_two s)
  rw [Real.sin_arcsin (by linarith) (by linarith), div_mul_eq_mul_div,
    div_le_iff₀ Real.pi_pos] at hsin_low
  rw [div_le_iff₀ hs0]
  linarith

private lemma intervalIntegrable_arcsin_div :
    IntervalIntegrable (fun s : ℝ ↦ Real.arcsin s / s) volume 0 (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.arcsin s / s) (Set.Ioc 0 (1 / 2)) :=
    Real.continuous_arcsin.continuousOn.div continuousOn_id fun _ hs ↦ hs.1.ne'
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    (Real.pi / 2) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.arcsin_nonneg.mpr hs.1.le) hs.1.le)]
  exact arcsin_div_le_pi_div_two hs.1 hs.2

private lemma integral_eps_arcsin_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∫ s in ε..(1 / 2), Real.arcsin s / s =
      -Real.arcsin ε * Real.log (2 * ε) -
        (2 : ℝ)⁻¹ * ∫ θ in (2 * Real.arcsin ε)..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)| := by
  let δ : ℝ := Real.arcsin ε
  have hδ0 : 0 < δ := Real.arcsin_pos.mpr hε0
  have hpi6 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  have hδ_lt : δ < Real.pi / 6 := by
    rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith) hε1 (by norm_num)
  have hsin_δ : Real.sin δ = ε := Real.sin_arcsin (by linarith) (by linarith)
  have hsin_pi6 : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
  have hsin_pos : ∀ u ∈ Set.uIcc δ (Real.pi / 6), 0 < Real.sin u := by
    intro u hu
    rw [Set.uIcc_of_le hδ_lt.le] at hu
    exact Real.sin_pos_of_pos_of_lt_pi (hδ0.trans_le hu.1)
      (hu.2.trans_lt (by linarith [Real.pi_pos]))
  have hsub : ∫ s in ε..(1 / 2), Real.arcsin s / s =
      ∫ u in δ..(Real.pi / 6), u * (Real.cos u / Real.sin u) := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := δ) (b := Real.pi / 6)
      (f := Real.sin) (f' := Real.cos) (g := fun s ↦ Real.arcsin s / s)
      (fun u _ ↦ Real.hasDerivAt_sin u) Real.continuous_cos.continuousOn ?_
    · rw [hsin_δ, hsin_pi6] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hδ_lt.le] at hu
      have harc : Real.arcsin (Real.sin u) = u :=
        Real.arcsin_sin (by linarith [Real.pi_pos, hδ0, hu.1])
          (by linarith [Real.pi_pos, hu.2])
      dsimp only [Function.comp_apply]
      rw [harc]
      ring
    · refine Real.continuous_arcsin.continuousOn.div continuousOn_id ?_
      rintro s ⟨u, hu, rfl⟩
      exact (hsin_pos u hu).ne'
  have hibp : ∫ u in δ..(Real.pi / 6), u * (Real.cos u / Real.sin u) =
      -δ * Real.log (2 * ε) - ∫ u in δ..(Real.pi / 6), Real.log |2 * Real.sin u| := by
    have hu_deriv : ∀ u ∈ Set.uIcc δ (Real.pi / 6), HasDerivAt (fun x : ℝ ↦ x) 1 u :=
      fun u _ ↦ hasDerivAt_id u
    have hv_deriv : ∀ u ∈ Set.uIcc δ (Real.pi / 6),
        HasDerivAt (fun x : ℝ ↦ Real.log (2 * Real.sin x)) (Real.cos u / Real.sin u) u := by
      intro u hu
      have hs0 : Real.sin u ≠ 0 := (hsin_pos u hu).ne'
      have h2s : 2 * Real.sin u ≠ 0 := mul_ne_zero two_ne_zero hs0
      refine (((Real.hasDerivAt_sin u).const_mul 2).log h2s).congr_deriv ?_
      field_simp [hs0]
    have hv'_int :
        IntervalIntegrable (fun u : ℝ ↦ Real.cos u / Real.sin u) volume δ (Real.pi / 6) :=
      ContinuousOn.intervalIntegrable (Real.continuous_cos.continuousOn.div
        Real.continuous_sin.continuousOn fun u hu ↦ (hsin_pos u hu).ne')
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      intervalIntegrable_const hv'_int
    rw [hparts, hsin_pi6, hsin_δ]
    have hlog1 : Real.log (2 * (1 / 2 : ℝ)) = 0 := by norm_num
    have hcongr : ∫ u in δ..(Real.pi / 6), 1 * Real.log (2 * Real.sin u) =
        ∫ u in δ..(Real.pi / 6), Real.log |2 * Real.sin u| := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [one_mul, abs_of_pos (mul_pos two_pos (hsin_pos u hu))]
    rw [hlog1, mul_zero, zero_sub, hcongr]
    ring
  have hscale : ∫ u in δ..(Real.pi / 6), Real.log |2 * Real.sin u| =
      (2 : ℝ)⁻¹ * ∫ θ in (2 * δ)..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)| := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Real.log |2 * Real.sin (θ / 2)|) (c := (2 : ℝ)) (a := δ) (b := Real.pi / 6)
    have heq : (fun u : ℝ ↦ Real.log |2 * Real.sin (2 * u / 2)|) =
        fun u : ℝ ↦ Real.log |2 * Real.sin u| := by
      funext u; ring_nf
    rw [heq, show 2 * (Real.pi / 6) = Real.pi / 3 by ring, smul_eq_mul] at hcomp
    exact hcomp two_ne_zero
  rw [hsub, hibp, hscale]

/-- Closed-form evaluation at $1/4$ in terms of the Clausen function:
${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid 1/4) = \mathrm{Cl}_2(\pi / 3)$. -/
theorem threeF2_half_one_fourth_eq_clausen :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (1 / 4 : ℝ) =
      Real.multipleClausen [2] (Real.pi / 3) := by
  have h_lhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arcsin s / s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..(1 / 2), Real.arcsin s / s)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arcsin s / s)
        (Set.uIcc 0 (1 / 2)) := by
      have hprim := (intervalIntegral.continuousOn_primitive_interval'
        intervalIntegrable_arcsin_div (Set.right_mem_uIcc (a := (0 : ℝ)) (b := 1 / 2))).neg
      exact hprim.congr fun ε _ ↦ by
        dsimp only [Pi.neg_apply]
        exact intervalIntegral.integral_symm (1 / 2) ε
    have hcw := hcont 0 (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1 / 2))
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hcw
    have ht_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc 0 (1 / 2)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε using
        ⟨hε.1.le, hε.2.le⟩
    exact hcw.tendsto.comp ht_zero
  have h_term1 : Tendsto (fun ε : ℝ ↦ -Real.arcsin ε * Real.log (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦ (Real.pi / 4) * |(2 * ε) * Real.log (2 * ε)|)
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (Real.pi / 4) * |(2 * x) * Real.log (2 * x)|) 0 :=
        continuousAt_const.mul (continuous_abs.continuousAt.comp
          (Real.continuous_mul_log.continuousAt.comp (continuousAt_const.mul continuousAt_id)))
      simpa [mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hmul
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.arcsin_pos.mpr hε.1),
      abs_mul, abs_of_pos (mul_pos two_pos hε.1)]
    have harc := arcsin_div_le_pi_div_two hε.1 hε.2.le
    rw [div_le_iff₀ hε.1] at harc
    calc Real.arcsin ε * |Real.log (2 * ε)|
        ≤ (Real.pi / 2 * ε) * |Real.log (2 * ε)| :=
          mul_le_mul_of_nonneg_right harc (abs_nonneg _)
      _ = Real.pi / 4 * ((2 * ε) * |Real.log (2 * ε)|) := by ring
  have h_term2 : Tendsto
      (fun ε : ℝ ↦ (2 : ℝ)⁻¹ *
        ∫ θ in (2 * Real.arcsin ε)..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)|)
      (𝓝[>] 0)
      (𝓝 ((2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)|)) := by
    have hint_ls : IntervalIntegrable (fun θ : ℝ ↦ Real.log |2 * Real.sin (θ / 2)|)
        volume 0 (Real.pi / 3) := by
      simpa using Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 (Real.pi / 3)
    have hcont : ContinuousOn
        (fun x : ℝ ↦ ∫ θ in x..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)|)
        (Set.uIcc 0 (Real.pi / 3)) := by
      have hprim := (intervalIntegral.continuousOn_primitive_interval'
        hint_ls (Set.right_mem_uIcc (a := (0 : ℝ)) (b := Real.pi / 3))).neg
      exact hprim.congr fun x _ ↦ by
        dsimp only [Pi.neg_apply]
        exact intervalIntegral.integral_symm (Real.pi / 3) x
    have hcw : ContinuousWithinAt
        (fun x : ℝ ↦ ∫ θ in x..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)|)
        (Set.uIcc 0 (Real.pi / 3)) 0 :=
      hcont 0 (Set.left_mem_uIcc (a := (0 : ℝ)) (b := Real.pi / 3))
    have ht_arg : Tendsto (fun ε : ℝ ↦ 2 * Real.arcsin ε) (𝓝[>] 0)
        (𝓝[Set.uIcc 0 (Real.pi / 3)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : ContinuousAt (fun ε : ℝ ↦ 2 * Real.arcsin ε) 0 :=
          continuousAt_const.mul Real.continuous_arcsin.continuousAt
        simpa [Real.arcsin_zero] using h0.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 3)]
        have hpi6 : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])]
        have h1 : Real.arcsin ε ≤ Real.pi / 6 := hpi6 ▸ Real.arcsin_le_arcsin hε.2.le
        exact ⟨mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr hε.1.le), by linarith⟩
    exact tendsto_const_nhds.mul (hcw.tendsto.comp ht_arg)
  have h_rhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arcsin s / s) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * Real.multipleClausen [2] (Real.pi / 3))) := by
    have hsub := h_term1.sub h_term2
    have heq : 0 - (2 : ℝ)⁻¹ * ∫ θ in (0 : ℝ)..(Real.pi / 3), Real.log |2 * Real.sin (θ / 2)| =
        (1 / 2 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) := by
      rw [← logSine_two_eq_multipleClausen, Real.logSine_def]
      have hpow : (fun θ : ℝ ↦ θ ^ 0 * Real.log |2 * Real.sin (θ / 2)| ^ (2 - 1 - 0)) =
          fun θ : ℝ ↦ Real.log |2 * Real.sin (θ / 2)| := by
        funext θ; simp
      rw [hpow]
      ring
    rw [heq] at hsub
    refine hsub.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    exact (integral_eps_arcsin_div hε.1 hε.2).symm
  have hint_eq := tendsto_nhds_unique h_lhs h_rhs
  have hhalf := half_mul_threeF2_one_fourth_eq_integral.trans hint_eq
  linarith

/-- Closed-form evaluation at $1/4$ in terms of the trigamma function:
${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid 1/4) = \frac{1}{2\sqrt{3}}\psi'(1/3) -
\frac{\pi^2}{3\sqrt{3}}$. -/
theorem threeF2_half_one_fourth_eq :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (1 / 4 : ℝ) =
      (1 / (2 * Real.sqrt 3)) * Real.polygamma 1 (1 / 3) - Real.pi ^ 2 / (3 * Real.sqrt 3) := by
  rw [threeF2_half_one_fourth_eq_clausen, clausen_two_pi_div_three_eq_polygamma]
  ring

private lemma hasSum_centralBinomHalf_arsinh {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    HasSum
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1))
      (Real.arsinh s) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * t ^ (2 * k)
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioc 0 s)) := fun k ↦
    (continuous_const.mul (continuous_pow (2 * k))).integrableOn_Ioc
  have hnorm_eq : ∀ k : ℕ,
      ∫ t in Set.Ioc (0 : ℝ) s, ‖F k t‖ =
        Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    intro k
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) s, ‖F k t‖ = Real.centralBinomHalf k * t ^ (2 * k) := by
      intro t _
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.abs_centralBinomHalf, abs_of_nonneg ((even_two_mul k).pow_nonneg t)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hs0, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) s, ‖F k t‖) := by
    simp_rw [hnorm_eq]
    refine (summable_geometric_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).of_nonneg_of_le
      (fun k ↦ div_nonneg (mul_nonneg (Real.centralBinomHalf_pos k).le (pow_nonneg hs0 _))
        (by positivity))
      (fun k ↦ ?_)
    have hc : Real.centralBinomHalf k ≤ 1 := Real.centralBinomHalf_le_one k
    have hpow : s ^ (2 * k + 1) ≤ (1 / 4 : ℝ) ^ k := by
      calc s ^ (2 * k + 1) = (s ^ 2) ^ k * s := by rw [pow_succ, pow_mul]
        _ ≤ (1 / 4 : ℝ) ^ k * 1 :=
            mul_le_mul (pow_le_pow_left₀ (sq_nonneg s) (by nlinarith) k)
              (by linarith) hs0 (by positivity)
        _ = (1 / 4 : ℝ) ^ k := mul_one _
    have hden : 1 ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc Real.centralBinomHalf k * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
        ≤ 1 * (1 / 4 : ℝ) ^ k / 1 := div_le_div₀ (by positivity)
            (mul_le_mul hc hpow (pow_nonneg hs0 _) zero_le_one) zero_lt_one hden
      _ = (1 / 4 : ℝ) ^ k := by ring
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hterm : (fun k : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) s, F k t) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * s ^ (2 * k + 1) /
        (2 * (k : ℝ) + 1) := by
    funext k
    rw [← intervalIntegral.integral_of_le hs0]
    dsimp only [F]
    have hrew : (fun t : ℝ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * t ^ (2 * k)) =
        fun t : ℝ ↦ ((-1 : ℝ) ^ k * Real.centralBinomHalf k) * t ^ (2 * k) := rfl
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    ring
  have htsum : ∫ t in Set.Ioc (0 : ℝ) s, ∑' k : ℕ, F k t = Real.arsinh s := by
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) s, ∑' k : ℕ, F k t = (Real.sqrt (1 + t ^ 2))⁻¹ := by
      intro t ht
      have ht_abs : |-(t ^ 2)| < 1 := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg t)]
        nlinarith [ht.1, ht.2]
      have hs_t := Real.hasSum_centralBinomHalf_mul_pow ht_abs
      have hcongr_k : (fun k : ℕ ↦ Real.centralBinomHalf k * (-(t ^ 2)) ^ k) =
          fun k : ℕ ↦ F k t := by
        funext k
        dsimp only [F]
        rw [neg_eq_neg_one_mul (t ^ 2), mul_pow, ← pow_mul]
        ring
      rw [hcongr_k] at hs_t
      rw [hs_t.tsum_eq, show 1 - -(t ^ 2) = 1 + t ^ 2 by ring,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le hs0]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) s,
        HasDerivAt Real.arsinh (Real.sqrt (1 + t ^ 2))⁻¹ t := fun t _ ↦ Real.hasDerivAt_arsinh t
    have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2))⁻¹) volume 0 s :=
      (Continuous.inv₀ (Continuous.sqrt (by fun_prop))
        (fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable 0 s
    simpa [Real.arsinh_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rwa [hterm, htsum] at hsum_int

private lemma half_mul_threeF2_neg_one_fourth_eq_integral :
    (1 / 2 : ℝ) *
        Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(1 / 4 : ℝ)) =
      ∫ s in (0 : ℝ)..(1 / 2), Real.arsinh s / s := by
  let G : ℕ → ℝ → ℝ := fun k s ↦
    (-1 : ℝ) ^ k * Real.centralBinomHalf k * s ^ (2 * k) / (2 * (k : ℝ) + 1)
  have hG_int : ∀ k : ℕ, Integrable (G k) (volume.restrict (Set.Ioc 0 (1 / 2))) := fun k ↦
    (((continuous_const.mul (continuous_pow (2 * k))).div_const _)).integrableOn_Ioc
  have hnorm_eq : ∀ k : ℕ,
      ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ‖G k s‖ =
        (1 / 2 : ℝ) *
          (Real.centralBinomHalf k * (1 / 2 : ℝ) ^ (2 * k) / (2 * (k : ℝ) + 1) ^ 2) := by
    intro k
    have hcongr : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ‖G k s‖ = Real.centralBinomHalf k * s ^ (2 * k) / (2 * (k : ℝ) + 1) := by
      intro s _
      dsimp only [G]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, Real.abs_centralBinomHalf, abs_of_nonneg ((even_two_mul k).pow_nonneg s),
        abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1)]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hrew : (fun s : ℝ ↦ Real.centralBinomHalf k * s ^ (2 * k) / (2 * (k : ℝ) + 1)) =
        fun s : ℝ ↦ (Real.centralBinomHalf k / (2 * (k : ℝ) + 1)) * s ^ (2 * k) := by
      funext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [h2k]
  have hseries := (hasSum_threeF2_half_series (t := 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
  have hsum_norm : Summable (fun k : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ‖G k s‖) := by
    simp_rw [hnorm_eq]
    exact hseries.summable
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hsum_norm
  have hterm : (fun k : ℕ ↦ ∫ s in Set.Ioc (0 : ℝ) (1 / 2), G k s) =
      fun k : ℕ ↦ (1 / 2 : ℝ) *
        ((-1 : ℝ) ^ k * Real.centralBinomHalf k * (1 / 2 : ℝ) ^ (2 * k) /
          (2 * (k : ℝ) + 1) ^ 2) := by
    funext k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    dsimp only [G]
    have hrew : (fun s : ℝ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * s ^ (2 * k) /
          (2 * (k : ℝ) + 1)) =
        fun s : ℝ ↦ ((-1 : ℝ) ^ k * Real.centralBinomHalf k / (2 * (k : ℝ) + 1)) *
          s ^ (2 * k) := by
      funext s; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    push_cast
    have h2k : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [h2k]
  have htsum : ∫ s in Set.Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ, G k s =
      ∫ s in (0 : ℝ)..(1 / 2), Real.arsinh s / s := by
    have hcongr : ∀ s ∈ Set.Ioc (0 : ℝ) (1 / 2), ∑' k : ℕ, G k s = Real.arsinh s / s := by
      intro s hs
      have hdiv := (hasSum_centralBinomHalf_arsinh hs.1.le hs.2).div_const s
      have heq : (fun k : ℕ ↦ (-1 : ℝ) ^ k * Real.centralBinomHalf k * s ^ (2 * k + 1) /
            (2 * (k : ℝ) + 1) / s) = fun k : ℕ ↦ G k s := by
        funext k
        dsimp only [G]
        rw [pow_succ]
        field_simp [hs.1.ne']
      rw [heq] at hdiv
      exact hdiv.tsum_eq
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [hterm, htsum] at hsum_int
  have halt := (hasSum_threeF2_half_alt_series (t := 1 / 2) (by norm_num)).mul_left (1 / 2 : ℝ)
  have h14 : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
  rw [h14] at halt
  exact halt.unique hsum_int

private lemma intervalIntegrable_arsinh_div :
    IntervalIntegrable (fun s : ℝ ↦ Real.arsinh s / s) volume 0 (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.arsinh s / s) (Set.Ioc 0 (1 / 2)) :=
    Real.continuous_arsinh.continuousOn.div continuousOn_id fun _ hs ↦ hs.1.ne'
  refine IntegrableOn.of_bound measure_Ioc_lt_top (hcont.aestronglyMeasurable measurableSet_Ioc)
    1 ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with s hs
  have hle : Real.arsinh s ≤ s := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arsinh (fun x ↦ (Real.sqrt (1 + x ^ 2))⁻¹)
      hs.1 Real.continuous_arsinh.continuousOn (fun x _ ↦ Real.hasDerivAt_arsinh x)
    rw [Real.arsinh_zero, sub_zero, sub_zero, eq_div_iff hs.1.ne'] at hc
    have hsqrt : (Real.sqrt (1 + c ^ 2))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
    nlinarith [hs.1]
  have hnn : 0 ≤ Real.arsinh s / s :=
    div_nonneg (Real.arsinh_nonneg_iff.mpr hs.1.le) hs.1.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (div_le_one hs.1).mpr hle

private noncomputable def dilogAntideriv (u : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (Real.log u) ^ 2 -
    (TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)).re +
    Real.log u * Real.log (1 + u) +
    (TauCeti.Polylog.polylog 2 ((-u : ℝ) : ℂ)).re

private lemma hasDerivAt_dilogAntideriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt dilogAntideriv ((-Real.log u) * (1 / u + 1 / (1 - u) - 1 / (1 + u))) u := by
  have hu_ne : u ≠ 0 := hu0.ne'
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  have h1pu_pos : 0 < 1 + u := by linarith
  have h1pu_ne : 1 + u ≠ 0 := h1pu_pos.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ -(1 / 2 : ℝ) * (Real.log x) ^ 2)
      (-(1 / 2 : ℝ) * (2 * Real.log u ^ (2 - 1) * u⁻¹)) u :=
    ((Real.hasDerivAt_log hu_ne).pow 2).const_mul (-(1 / 2 : ℝ))
  have hw1_slit : 1 - ((1 - u : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
  have hw1_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u_ne
  have hd_w1 : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1 : ℂ) u := by
    simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).ofReal_comp
  have hp_w1 : HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 ((1 - x : ℝ) : ℂ))
      ((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)) u := by
    have h := ((TauCeti.Polylog.hasDerivAt_polylog_two hw1_slit hw1_ne).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt u hd_w1
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
  have h2 : HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 ((1 - x : ℝ) : ℂ)).re)
      (((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)).re) u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hp_w1
  have hlog_1pu : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) ((1 + u)⁻¹) u := by
    have h := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1pu_ne
    simpa using h
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.log x * Real.log (1 + x))
      (u⁻¹ * Real.log (1 + u) + Real.log u * (1 + u)⁻¹) u :=
    (Real.hasDerivAt_log hu_ne).mul hlog_1pu
  have hw2_slit : 1 - ((-u : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; linarith)
  have hw2_ne : ((-u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hu_ne)
  have hd_w2 : HasDerivAt (fun x : ℝ ↦ ((-x : ℝ) : ℂ)) (-1 : ℂ) u := by
    simpa using (hasDerivAt_id u).neg.ofReal_comp
  have hp_w2 : HasDerivAt (fun x : ℝ ↦ TauCeti.Polylog.polylog 2 ((-x : ℝ) : ℂ))
      ((-Complex.log (1 - ((-u : ℝ) : ℂ)) / ((-u : ℝ) : ℂ)) * (-1 : ℂ)) u := by
    have h := ((TauCeti.Polylog.hasDerivAt_polylog_two hw2_slit hw2_ne).hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt u hd_w2
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using h
  have h4 : HasDerivAt (fun x : ℝ ↦ (TauCeti.Polylog.polylog 2 ((-x : ℝ) : ℂ)).re)
      (((-Complex.log (1 - ((-u : ℝ) : ℂ)) / ((-u : ℝ) : ℂ)) * (-1 : ℂ)).re) u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hp_w2
  refine (((h1.sub h2).add h3).add h4).congr_deriv ?_
  have hr2 : ((-Complex.log (1 - ((1 - u : ℝ) : ℂ)) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ)).re =
      Real.log u / (1 - u) := by
    rw [show 1 - ((1 - u : ℝ) : ℂ) = (u : ℂ) by push_cast; ring, ← Complex.ofReal_log hu0.le]
    have hrew : (-((Real.log u : ℝ) : ℂ) / ((1 - u : ℝ) : ℂ)) * (-1 : ℂ) =
        ((Real.log u / (1 - u) : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr h1u_ne]
    rw [hrew, Complex.ofReal_re]
  have hr4 : ((-Complex.log (1 - ((-u : ℝ) : ℂ)) / ((-u : ℝ) : ℂ)) * (-1 : ℂ)).re =
      -Real.log (1 + u) / u := by
    rw [show 1 - ((-u : ℝ) : ℂ) = ((1 + u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_log h1pu_pos.le]
    have hrew : (-((Real.log (1 + u) : ℝ) : ℂ) / ((-u : ℝ) : ℂ)) * (-1 : ℂ) =
        ((-Real.log (1 + u) / u : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hu_ne]
    rw [hrew, Complex.ofReal_re]
  rw [hr2, hr4]
  field_simp [hu_ne, h1u_ne, h1pu_ne]
  ring

private lemma sqrt_one_add_sq_sub_pos (s : ℝ) : 0 < Real.sqrt (1 + s ^ 2) - s := by
  have hsq : s < Real.sqrt (1 + s ^ 2) := by
    rcases le_or_gt 0 s with hs | hs
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · exact hs.trans_le (Real.sqrt_nonneg _)
  linarith

private lemma sqrt_one_add_sq_sub_lt_one {s : ℝ} (hs : 0 < s) : Real.sqrt (1 + s ^ 2) - s < 1 := by
  have hlt : Real.sqrt (1 + s ^ 2) < 1 + s := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

private lemma sqrt_one_add_sq_sub_half :
    Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) - 1 / 2 = Real.goldenRatio⁻¹ := by
  rw [inv_goldenRatio_eq, show (1 + (1 / 2 : ℝ) ^ 2) =
    5 / 4 by norm_num, Real.sqrt_div (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

private lemma hasDerivAt_neg_dilogAntideriv_comp {s : ℝ} (hs0 : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ -dilogAntideriv (Real.sqrt (1 + x ^ 2) - x))
      (Real.arsinh s / s) s := by
  let ψ : ℝ → ℝ := fun x ↦ Real.sqrt (1 + x ^ 2) - x
  let r : ℝ := Real.sqrt (1 + s ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hu0 : 0 < ψ s := sqrt_one_add_sq_sub_pos s
  have hu1 : ψ s < 1 := sqrt_one_add_sq_sub_lt_one hs0
  have hψ_deriv : HasDerivAt ψ (-(ψ s) / r) s := by
    have hr_deriv : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 + x ^ 2)) ((2 * s) / (2 * r)) s := by
      have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
        simpa using ((hasDerivAt_id s).pow 2).const_add (1 : ℝ)
      exact HasDerivAt.sqrt hsq (by positivity)
    refine (hr_deriv.sub (hasDerivAt_id s)).congr_deriv ?_
    dsimp only [ψ, r]
    field_simp [hr_ne]
    ring
  have hd := ((hasDerivAt_dilogAntideriv hu0 hu1).comp s hψ_deriv).neg
  refine hd.congr_deriv ?_
  have hprod : (r - s) * (r + s) = 1 := by
    dsimp only [r]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
  have hinv : (ψ s)⁻¹ = s + r := by
    dsimp only [ψ]
    exact inv_eq_of_mul_eq_one_right (by linarith [hprod])
  have harsinh : Real.arsinh s = -Real.log (ψ s) := by
    rw [Real.arsinh, ← hinv, Real.log_inv]
  have h1u : 1 - ψ s ≠ 0 := by linarith
  have h1pu : 1 + ψ s ≠ 0 := by linarith
  have hsq_id : 1 - ψ s ^ 2 = 2 * s * ψ s := by
    dsimp only [ψ]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
  have hsq_ne : 1 - ψ s ^ 2 ≠ 0 := by rw [hsq_id]; positivity
  have hadd_id : 1 + ψ s ^ 2 = 2 * r * ψ s := by
    dsimp only [ψ, r]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
  have hfrac : 1 / ψ s + 1 / (1 - ψ s) - 1 / (1 + ψ s) =
      (1 + ψ s ^ 2) / (ψ s * (1 - ψ s ^ 2)) := by
    field_simp [hu0.ne', h1u, h1pu, hsq_ne]
    ring
  rw [hfrac, hadd_id, hsq_id, ← harsinh]
  field_simp [hu0.ne', hs0.ne', hr_ne]

private lemma continuousAt_dilogAntideriv_one : ContinuousAt dilogAntideriv 1 := by
  have h1 : ContinuousAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * (Real.log u) ^ 2) 1 :=
    continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).pow 2)
  have h2 : ContinuousAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)).re) 1 := by
    have hp0 : ContinuousAt (TauCeti.Polylog.polylog 2) 0 :=
      TauCeti.Polylog.continuousOn_polylog_two_closedBall.continuousAt
        (Metric.closedBall_mem_nhds 0 zero_lt_one)
    have hcomp : ContinuousAt (fun u : ℝ ↦ TauCeti.Polylog.polylog 2 ((1 - u : ℝ) : ℂ)) 1 := by
      have hp' : ContinuousAt (TauCeti.Polylog.polylog 2) ((1 - (1 : ℝ) : ℝ) : ℂ) := by
        simpa using hp0
      exact ContinuousAt.comp (f := fun u : ℝ ↦ ((1 - u : ℝ) : ℂ))
        (g := TauCeti.Polylog.polylog 2) hp' (by fun_prop)
    exact Complex.continuous_re.continuousAt.comp hcomp
  have h3 : ContinuousAt (fun u : ℝ ↦ Real.log u * Real.log (1 + u)) 1 :=
    (Real.continuousAt_log one_ne_zero).mul
      ((Real.continuousAt_log (by norm_num : (1 + 1 : ℝ) ≠ 0)).comp
        (continuousAt_const.add continuousAt_id))
  have h4 : ContinuousAt (fun u : ℝ ↦ (TauCeti.Polylog.polylog 2 ((-u : ℝ) : ℂ)).re) 1 := by
    have hopen : IsOpen {z : ℂ | 1 - z ∈ Complex.slitPlane} :=
      Complex.isOpen_slitPlane.preimage (continuous_const.sub continuous_id)
    have hp_neg1 : ContinuousAt (TauCeti.Polylog.polylog 2) (-1) :=
      TauCeti.Polylog.continuousOn_polylog_two_slit.continuousAt
        (hopen.mem_nhds (Or.inl (by norm_num)))
    have hcomp : ContinuousAt (fun u : ℝ ↦ TauCeti.Polylog.polylog 2 ((-u : ℝ) : ℂ)) 1 := by
      have hp' : ContinuousAt (TauCeti.Polylog.polylog 2) ((-(1 : ℝ) : ℝ) : ℂ) := by
        simpa using hp_neg1
      exact ContinuousAt.comp (f := fun u : ℝ ↦ ((-u : ℝ) : ℂ))
        (g := TauCeti.Polylog.polylog 2) hp' (by fun_prop)
    exact Complex.continuous_re.continuousAt.comp hcomp
  exact ((h1.sub h2).add h3).add h4

private lemma dilogAntideriv_one : dilogAntideriv 1 = -(Real.pi ^ 2 / 12) := by
  dsimp only [dilogAntideriv]
  rw [Real.log_one, sub_self, Complex.ofReal_zero, TauCeti.Polylog.polylog_zero,
    Complex.zero_re, show ((-1 : ℝ) : ℂ) = (-1 : ℂ) by push_cast; rfl,
    TauCeti.Polylog.polylog_two_neg_one]
  have hre : (-(Real.pi ^ 2 / 12 : ℂ)).re = -(Real.pi ^ 2 / 12) := by
    have : -(Real.pi ^ 2 / 12 : ℂ) = ((-(Real.pi ^ 2 / 12) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hre]
  ring

private lemma dilogAntideriv_inv_goldenRatio :
    dilogAntideriv Real.goldenRatio⁻¹ = -(2 * Real.pi ^ 2 / 15) := by
  dsimp only [dilogAntideriv]
  rw [one_sub_inv_goldenRatio, one_add_inv_goldenRatio, Real.log_inv,
    polylog_two_inv_goldenRatio_sq, polylog_two_neg_inv_goldenRatio,
    Complex.ofReal_re, Complex.ofReal_re]
  ring

/-- Closed-form evaluation at $-1/4$:
${}_3F_2(1/2, 1/2, 1/2; 3/2, 3/2 \mid -1/4) = \frac{\pi^2}{10}$. -/
theorem threeF2_half_neg_one_fourth_eq :
    Hypergeometric.generalized ![1 / 2, 1 / 2, 1 / 2] ![3 / 2, 3 / 2] (-(1 / 4 : ℝ)) =
      Real.pi ^ 2 / 10 := by
  have h_lhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arsinh s / s)
      (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..(1 / 2), Real.arsinh s / s)) := by
    have hcont : ContinuousOn (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arsinh s / s)
        (Set.uIcc 0 (1 / 2)) := by
      have hprim := (intervalIntegral.continuousOn_primitive_interval'
        intervalIntegrable_arsinh_div (Set.right_mem_uIcc (a := (0 : ℝ)) (b := 1 / 2))).neg
      exact hprim.congr fun ε _ ↦ by
        dsimp only [Pi.neg_apply]
        exact intervalIntegral.integral_symm (1 / 2) ε
    have hcw := hcont 0 (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1 / 2))
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hcw
    have ht_zero : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc 0 (1 / 2)] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε using
        ⟨hε.1.le, hε.2.le⟩
    exact hcw.tendsto.comp ht_zero
  have h_rhs : Tendsto (fun ε : ℝ ↦ ∫ s in ε..(1 / 2), Real.arsinh s / s)
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 20)) := by
    have hlim_ψ : Tendsto (fun ε : ℝ ↦ Real.sqrt (1 + ε ^ 2) - ε) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ Real.sqrt (1 + ε ^ 2) - ε) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_F : Tendsto (fun ε : ℝ ↦ dilogAntideriv (Real.sqrt (1 + ε ^ 2) - ε) -
        dilogAntideriv Real.goldenRatio⁻¹) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 20)) := by
      have ht := ((continuousAt_dilogAntideriv_one.tendsto.comp hlim_ψ).sub_const
        (dilogAntideriv Real.goldenRatio⁻¹))
      have hval : -(Real.pi ^ 2 / 12) - dilogAntideriv Real.goldenRatio⁻¹ = Real.pi ^ 2 / 20 := by
        rw [dilogAntideriv_inv_goldenRatio]
        ring
      rw [dilogAntideriv_one, hval] at ht
      exact ht
    refine hlim_F.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
    have hderiv : ∀ s ∈ Set.uIcc ε (1 / 2),
        HasDerivAt (fun x : ℝ ↦ -dilogAntideriv (Real.sqrt (1 + x ^ 2) - x))
          (Real.arsinh s / s) s := by
      intro s hs
      rw [Set.uIcc_of_le hε.2.le] at hs
      exact hasDerivAt_neg_dilogAntideriv_comp (hε.1.trans_le hs.1)
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.arsinh s / s) volume ε (1 / 2) :=
      intervalIntegrable_arsinh_div.mono_set (by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), Set.uIcc_of_le hε.2.le]
        exact Set.Icc_subset_Icc hε.1.le le_rfl)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [sqrt_one_add_sq_sub_half] at hftc
    linarith
  have hint_eq := tendsto_nhds_unique h_lhs h_rhs
  have hhalf := half_mul_threeF2_neg_one_fourth_eq_integral.trans hint_eq
  linarith

end Evaluations

end Papers.arxiv_2303_07664

end
