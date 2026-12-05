module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2309_14890.MonomialRevival
public import Papers.arxiv_2309_14890.StepSeries
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# General Integral-Polynomial Dispersive Relations (Section 3.3)

Formalizes Section 3.3 of `arXiv:2309.14890` (`fkoqy.tex:978-1007`),
including estimate `(3.27)`–`(3.28)`, the repaired rational-time velocity identity for
integral-polynomial dispersion relations, counterexamples to printed formulas, and a disproof of
the $C^{N-1}$ smoothness claim at $t_k^0 = (2k - 1)\pi/2$.

## Main declarations

* `Papers.«arxiv-2309.14890».polyII`, `Papers.«arxiv-2309.14890».polyLeadII`,
  `Papers.«arxiv-2309.14890».polyPartialC`, `Papers.«arxiv-2309.14890».polyLiteralPartialC`:
  polynomial dispersive velocity series $\mathrm{II}(t, x)$ `(3.26)`, leading-monomial series
  `(3.28)` (`\label{se-II}`), repaired boundary Taylor coefficients $\bar{C}_j$ with $i^j$, and
  literal printed coefficients omitting $i^j$.
* `Papers.«arxiv-2309.14890».polyII_sub_polyLeadII_norm_le`: uniform $O(|k|^{-(N+2)})$ remainder
  estimate `(3.27)` replacing $P(k)$ by $c_N k^N$ in the denominator.
* `Papers.«arxiv-2309.14890».polyLeadII_rational_eq_repaired`: repaired rational-time velocity
  identity at $t^* = \pi p / q$ including the $1/c_N$ leading factor, Taylor shift boundary
  corrections, and $i^j$ factors in $\bar{C}_j$.
* `Papers.«arxiv-2309.14890».fkoqy_998_counterexample`,
  `Papers.«arxiv-2309.14890».fkoqy_1002_counterexample`,
  `Papers.«arxiv-2309.14890».stepDatum_integralPoly_not_contDiff_one`: counterexamples to
  unnumbered displays `fkoqy.tex:998` and `fkoqy.tex:1002`, and disproof of `fkoqy.tex:1006` at
  $P(k) = k^2 + 1$.

## Source correspondence

* Section 3.3 (`\label{sol-ge-eq-Pk}` `(3.26)`, `\label{se-II}` `(3.28)`,
  `fkoqy.tex:978-1007`): `polyII`, `polyLeadII`, `polyII_sub_polyLeadII_norm_le`,
  `polyLeadII_rational_eq_repaired`.

## Source notes

1. In the unnumbered displays at `fkoqy.tex:998` and `fkoqy.tex:1002`, commuting $\partial_x^{-N}$
   past spatial shifts omits the Taylor boundary corrections and omits the $1/c_N$ factor on the
   first term, while $\bar{C}_j$ omits $i^j$. Both discrepancies are witnessed by
   `fkoqy_998_counterexample` and `fkoqy_1002_counterexample`, and repaired in
   `polyLeadII_rational_eq_repaired`.
2. `fkoqy.tex:1006`: $u(t_k^0, \cdot) \in C^{N-1}$ fails for the integral polynomial
   $P(k) = k^2 + 1$ ($N = 2$) and $f = g = \sigma$ at every $t_k^0 = (2k - 1)\pi/2$, where
   $\cos(((2n+1)^2 + 1) t_k^0) = -1 \neq 0$ and $\sin(((2n+1)^2 + 1) t_k^0) = 0$, so
   $u(t_k^0, x) = -\sigma(x)$ retains jump discontinuities
   (`stepDatum_integralPoly_not_contDiff_one`).
All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real ENNReal

local instance instFactTwoPiPosGD : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 0. Shared Polynomial Tail, Summability, and Convergence Helpers -/

private lemma natAbs_cast_eq_abs (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma polynomial_eval_sub_leading_le (P : Polynomial ℝ) {k : ℤ} (hk : k ≠ 0) :
    |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
      (∑ m ∈ Finset.range P.natDegree, |P.coeff m|) * (k.natAbs : ℝ) ^ (P.natDegree - 1) := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← natAbs_cast_eq_abs]; exact_mod_cast Int.natAbs_pos.mpr hk
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff,
    add_sub_cancel_right]
  calc
    |∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m|
      ≤ ∑ m ∈ Finset.range P.natDegree, |P.coeff m * (k : ℝ) ^ m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range P.natDegree, |P.coeff m| * (k.natAbs : ℝ) ^ (P.natDegree - 1) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_pow, ← natAbs_cast_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by rwa [natAbs_cast_eq_abs]) (Nat.le_pred_of_lt
            (Finset.mem_range.mp hm))) (abs_nonneg _)
    _ = (∑ m ∈ Finset.range P.natDegree, |P.coeff m|) * (k.natAbs : ℝ) ^ (P.natDegree - 1) :=
        (Finset.sum_mul _ _ _).symm

private lemma exists_bound_polynomial_eval (P : Polynomial ℝ) (hN : 1 ≤ P.natDegree) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℤ, K ≤ k.natAbs →
      (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree ≤ |P.eval (k : ℝ)| := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc_pos : 0 < |P.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  let A : ℝ := ∑ m ∈ Finset.range P.natDegree, |P.coeff m|
  let K : ℕ := Nat.ceil (2 * A / |P.leadingCoeff|) + 1
  refine ⟨K, by omega, fun k hkK ↦ ?_⟩
  have hk0 : k ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hkR : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk0)
  have hK_le : 2 * A / |P.leadingCoeff| ≤ (k.natAbs : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : Nat.ceil (2 * A / |P.leadingCoeff|) ≤ k.natAbs))
  have hA_le : A ≤ (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) := by
    have h1 := (div_le_iff₀ hc_pos).mp hK_le
    linarith
  have hsub := polynomial_eval_sub_leading_le P hk0
  have hpow :
      (k.natAbs : ℝ) ^ P.natDegree = (k.natAbs : ℝ) ^ (P.natDegree - 1) * (k.natAbs : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hrem : |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
      (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree := by
    calc
      |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree|
        ≤ A * (k.natAbs : ℝ) ^ (P.natDegree - 1) := hsub
      _ ≤ ((|P.leadingCoeff| / 2) * (k.natAbs : ℝ)) * (k.natAbs : ℝ) ^ (P.natDegree - 1) :=
          mul_le_mul_of_nonneg_right hA_le (by positivity)
      _ = (|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree := by rw [hpow]; ring
  have hlead : |P.leadingCoeff * (k : ℝ) ^ P.natDegree| =
      |P.leadingCoeff| * (k.natAbs : ℝ) ^ P.natDegree := by
    rw [abs_mul, abs_pow, ← natAbs_cast_eq_abs]
  have htri := abs_sub_abs_le_abs_sub (P.leadingCoeff * (k : ℝ) ^ P.natDegree) (P.eval (k : ℝ))
  rw [abs_sub_comm, hlead] at htri
  linarith

private lemma summable_inv_natAbs_pow {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m) := by
  refine (Real.summable_one_div_int_pow.mpr one_lt_two).of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    rw [natAbs_cast_eq_abs]
    calc
      1 / |(k : ℝ)| ^ m ≤ 1 / |(k : ℝ)| ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by rwa [← natAbs_cast_eq_abs]) hm)
      _ = 1 / (k : ℝ) ^ 2 := by rw [sq_abs]

private lemma norm_cexp_I_mul (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma summable_fourier_div_bound {a : ℤ → ℂ} {C : ℝ}
    (ha : ∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ C / (k.natAbs : ℝ)) {m : ℕ} (hm : 1 ≤ m)
    {d : ℤ → ℝ} {c : ℝ} (hc : 0 < c) (K : ℕ)
    (hd : ∀ k : ℤ, K ≤ k.natAbs → c * (k.natAbs : ℝ) ^ m ≤ |d k|)
    (s : ℤ → ℝ) (hs : ∀ k : ℤ, |s k| ≤ 1) (x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
      a k * (s k : ℂ) / (d k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  let K' : ℕ := max K 1
  let B : ℝ := max (max C 0 / c)
    ((Finset.Icc (-(K' : ℤ)) K').sup' ⟨0, by simp⟩ fun k ↦
      if k = 0 ∨ d k = 0 then 0 else (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1))
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine Summable.of_norm_bounded ((summable_inv_natAbs_pow (m := 2) le_rfl).mul_left B) fun k ↦ ?_
  by_cases h0 : k = 0 ∨ d k = 0
  · simp only [h0, ↓reduceIte, norm_zero]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hk, ↓reduceIte]; positivity
  · push Not at h0
    have hk : k ≠ 0 := h0.1
    have hdk : d k ≠ 0 := h0.2
    simp only [hk, hdk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_cexp_I_mul, mul_one]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    have hnum : ‖a k‖ * |s k| / |d k| ≤ ‖a k‖ / |d k| :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hs k)) (abs_nonneg _)
    have hbd_k : ‖a k‖ / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := by
      by_cases hkK : K' ≤ k.natAbs
      · have hd_le := hd k (le_trans (le_max_left _ _) hkK)
        have hd_pos : 0 < |d k| := abs_pos.mpr hdk
        have ha_le : ‖a k‖ ≤ max C 0 / (k.natAbs : ℝ) :=
          (ha k hk).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
        calc
          ‖a k‖ / |d k| ≤ (max C 0 / (k.natAbs : ℝ)) / (c * (k.natAbs : ℝ) ^ m) :=
            div_le_div₀ (by positivity) ha_le (by positivity) hd_le
          _ = (max C 0 / c) / (k.natAbs : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
          _ ≤ B / (k.natAbs : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hmem : k ∈ Finset.Icc (-(K' : ℤ)) K' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup := Finset.le_sup' (f := fun j : ℤ ↦
          if j = 0 ∨ d j = 0 then 0 else (‖a j‖ / |d j|) * (j.natAbs : ℝ) ^ (m + 1)) hmem
        simp only [hk, hdk, or_self, ↓reduceIte] at hsup
        have hsupB : (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1) ≤ B := hsup.trans (le_max_right _ _)
        exact (le_div_iff₀ (by positivity)).mpr hsupB
    calc
      ‖a k‖ * |s k| / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := hnum.trans hbd_k
      _ ≤ B / (k.natAbs : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ hk1 (by omega : 2 ≤ m + 1))
      _ = B * (1 / (k.natAbs : ℝ) ^ 2) := by rw [mul_one_div]

private lemma one_le_tsum_inv_natAbs_pow {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m := by
  have hs := summable_inv_natAbs_pow hm
  have h1 := Summable.le_tsum hs (1 : ℤ) fun k _ ↦ by split_ifs <;> positivity
  simpa using h1

private lemma absorb_constant_into_tsum_inv_natAbs_pow {m : ℕ} (hm : 2 ≤ m)
    {f : ℤ → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hf : Summable f)
    (hsum : ∑' k : ℤ, ‖f k‖ ≤ A + B * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m) :
    ‖∑' k : ℤ, f k‖ ≤ (A + B) * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m := by
  have hS := one_le_tsum_inv_natAbs_pow hm
  calc
    ‖∑' k : ℤ, f k‖ ≤ ∑' k : ℤ, ‖f k‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ A + B * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m := hsum
    _ ≤ A * (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m) +
          B * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m :=
        add_le_add_left (le_mul_of_one_le_right hA hS) _
    _ = (A + B) * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m := by ring

/-! ### 1. Section 3.3: Integral Polynomial Dispersion Relation -/

/-- Bidirectional velocity solution component $\mathrm{II}(t, x)$ for a polynomial dispersion
relation $P(k)$ (`fkoqy.tex:981`). -/
def polyII (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        ((P.eval (k : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem polyII_def :
    polyII = fun (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            ((P.eval (k : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem polyII_apply (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    polyII P g t x = ∑' k : ℤ, if k = 0 ∨ P.eval (k : ℝ) = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.eval (k : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

/-- Absolute summability of `polyII P g t x` for `2 ≤ P.natDegree` and bounded-variation `g`. -/
theorem summable_polyII_term {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.eval (k : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  obtain ⟨C, _, hC⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨K, _, hK⟩ := exists_bound_polynomial_eval P (by omega)
  have hc_pos : 0 < |P.leadingCoeff| / 2 :=
    half_pos (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0))
  exact summable_fourier_div_bound hC (by omega : 1 ≤ P.natDegree) hc_pos K hK
    (fun k ↦ Real.sin (P.eval (k : ℝ) * t)) (fun k ↦ Real.abs_sin_le_one _) x

/-- Leading-order monomial-denominator series `\eqref{se-II}` (`fkoqy.tex:994`). -/
def polyLeadII (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem polyLeadII_def :
    polyLeadII = fun (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem polyLeadII_apply (P : Polynomial ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    polyLeadII P g t x = ∑' k : ℤ, if k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

/-- Absolute summability of `polyLeadII P g t x` for `2 ≤ P.natDegree` and BV `g`. -/
theorem summable_polyLeadII_term {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨C, _, hC⟩ := periodicFourierCoeff_le_div_natAbs hbv
  let d : ℤ → ℝ := fun k ↦ P.leadingCoeff * (k : ℝ) ^ P.natDegree
  have hd_zero (k : ℤ) : k = 0 ∨ d k = 0 ↔ k = 0 := by
    refine ⟨fun h ↦ h.elim id fun hd0 ↦ ?_, Or.inl⟩
    have hpow : (k : ℝ) ^ P.natDegree = 0 := (mul_eq_zero.mp hd0).resolve_left hc0
    by_contra hk0
    exact (pow_ne_zero _ (Int.cast_ne_zero.mpr hk0)) hpow
  have hrew : (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
        periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) / (d k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext k; simp_rw [hd_zero k]; split_ifs <;> simp [d]
  rw [hrew]
  exact summable_fourier_div_bound hC (by omega : 1 ≤ P.natDegree) (abs_pos.mpr hc0) 0
    (fun k _ ↦ by dsimp [d]; rw [abs_mul, abs_pow, ← natAbs_cast_eq_abs])
    (fun k ↦ Real.sin (P.eval (k : ℝ) * t)) (fun k ↦ Real.abs_sin_le_one _) x

/-- Repaired Taylor boundary coefficient $\bar{C}_j$ with the restored factor $i^j$
(`fkoqy.tex:1002`). -/
def polyPartialC (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  (Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
    ∑' k : ℤ, if k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        (k : ℂ) ^ (P.natDegree - j)

theorem polyPartialC_def :
    polyPartialC = fun (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) ↦
      (Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
        ∑' k : ℤ, if k = 0 then 0 else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            (k : ℂ) ^ (P.natDegree - j) := by rfl

@[simp]
theorem polyPartialC_apply (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) :
    polyPartialC P g t j =
      (Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
        ∑' k : ℤ, if k = 0 then 0 else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            (k : ℂ) ^ (P.natDegree - j) := by rfl

/-- Literal printed coefficient $\bar{C}_j$ from `fkoqy.tex:1002` omitting $i^j$. -/
def polyLiteralPartialC (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  (1 / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
    ∑' k : ℤ, if k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        (k : ℂ) ^ (P.natDegree - j)

theorem polyLiteralPartialC_def :
    polyLiteralPartialC = fun (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) ↦
      (1 / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
        ∑' k : ℤ, if k = 0 then 0 else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            (k : ℂ) ^ (P.natDegree - j) := by rfl

@[simp]
theorem polyLiteralPartialC_apply (P : Polynomial ℝ) (g : ℝ → ℂ) (t : ℝ) (j : ℕ) :
    polyLiteralPartialC P g t j =
      (1 / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
        ∑' k : ℤ, if k = 0 then 0 else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            (k : ℂ) ^ (P.natDegree - j) := by rfl

/-- Absolute summability of `polyPartialC P g t j` for `j < P.natDegree` and BV `g`. -/
theorem summable_polyPartialC_term {P : Polynomial ℝ} {j : ℕ} (hj : j < P.natDegree) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        (k : ℂ) ^ (P.natDegree - j)) := by
  obtain ⟨C, _, hC⟩ := periodicFourierCoeff_le_div_natAbs hbv
  let d : ℤ → ℝ := fun k ↦ (k : ℝ) ^ (P.natDegree - j)
  have hd_zero (k : ℤ) : k = 0 ∨ d k = 0 ↔ k = 0 := by
    refine ⟨fun h ↦ h.elim id fun hd0 ↦ ?_, Or.inl⟩
    by_contra hk0
    exact (pow_ne_zero _ (Int.cast_ne_zero.mpr hk0)) hd0
  have hrew : (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        (k : ℂ) ^ (P.natDegree - j)) =
      fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
        periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) / (d k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) := by
    ext k; simp_rw [hd_zero k]; split_ifs <;> simp [d]
  rw [hrew]
  exact summable_fourier_div_bound hC (by omega : 1 ≤ P.natDegree - j) one_pos 0
    (fun k _ ↦ by dsimp [d]; rw [abs_pow, ← natAbs_cast_eq_abs, one_mul])
    (fun k ↦ Real.sin (P.eval (k : ℝ) * t)) (fun k ↦ Real.abs_sin_le_one _) 0

/-- Intermediate termwise estimate in `(3.27)` (`fkoqy.tex:989`) when $P(k) \neq 0$ for $k \neq 0$.
-/
theorem polyII_sub_polyLeadII_term_le {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree)
    (hP_ne : ∀ k : ℤ, k ≠ 0 → P.eval (k : ℝ) ≠ 0) (g : ℝ → ℂ) (t x : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ‖(periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.eval (k : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖ ≤
      (|∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m| /
          |P.leadingCoeff * P.eval (k : ℝ) * (k : ℝ) ^ P.natDegree|) *
        ‖periodicFourierCoeff g k‖ := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hcC : (P.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  have hPkC : ((P.eval (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP_ne k hk)
  have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hsub_eq :
      (periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
          ((P.eval (k : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
        periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
          ((((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree - ((P.eval (k : ℝ) : ℝ) : ℂ))) /
            ((P.leadingCoeff : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ) * (k : ℂ) ^ P.natDegree)) := by
    field_simp [hPkC, hcC, hkC]
  have hrem : (P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree - ((P.eval (k : ℝ) : ℝ) : ℂ) =
      -((∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m : ℝ) : ℂ) := by
    have he := Polynomial.eval_eq_sum_range (p := P) (k : ℝ)
    rw [Finset.sum_range_succ] at he
    change P.eval (k : ℝ) =
      (∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m) +
        P.leadingCoeff * (k : ℝ) ^ P.natDegree at he
    have hR : P.leadingCoeff * (k : ℝ) ^ P.natDegree - P.eval (k : ℝ) =
        -(∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m) := by linarith
    exact_mod_cast hR
  rw [hsub_eq, hrem, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_cexp_I_mul, mul_one,
    show ((P.leadingCoeff : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ) * (k : ℂ) ^ P.natDegree) =
      ((P.leadingCoeff * P.eval (k : ℝ) * (k : ℝ) ^ P.natDegree : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs]
  calc
    ‖periodicFourierCoeff g k‖ * |Real.sin (P.eval (k : ℝ) * t)| *
        (|∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m| /
          |P.leadingCoeff * P.eval (k : ℝ) * (k : ℝ) ^ P.natDegree|)
      ≤ ‖periodicFourierCoeff g k‖ * 1 *
          (|∑ m ∈ Finset.range P.natDegree, P.coeff m * (k : ℝ) ^ m| /
            |P.leadingCoeff * P.eval (k : ℝ) * (k : ℝ) ^ P.natDegree|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (norm_nonneg _)) (by positivity)
    _ = _ := by ring

/-- **Estimate `(3.27)` (`fkoqy.tex:989-990`)**: replacing $P(k)$ in the denominator of `polyII` by
its leading monomial $c_N k^N$ yields an $O(|k|^{-(N+2)})$ remainder, uniform in
$t, x \in \mathbb{R}$. -/
theorem polyII_sub_polyLeadII_norm_le {P : Polynomial ℝ} (hN : 2 ≤ P.natDegree) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      ‖polyII P g t x - polyLeadII P g t x‖ ≤
        C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  obtain ⟨Cg, hCg, hbd_g⟩ := periodicFourierCoeff_le_div_natAbs hbv
  obtain ⟨K, hK1, hK⟩ := exists_bound_polynomial_eval P (by omega)
  let A : ℝ := ∑ m ∈ Finset.range P.natDegree, |P.coeff m|
  let C_tail : ℝ := 2 * Cg * A / |P.leadingCoeff| ^ 2
  let finBound : ℤ → ℝ := fun k ↦
    if k = 0 ∨ P.eval (k : ℝ) = 0 then 0
    else (‖periodicFourierCoeff g k‖ * |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
      (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree)) *
      (k.natAbs : ℝ) ^ (P.natDegree + 2)
  let C : ℝ := max C_tail ((Finset.Icc (-(K : ℤ)) K).sup' ⟨0, by simp⟩ finBound)
  have hC : 0 ≤ C := le_trans (by dsimp [C_tail, A]; positivity) (le_max_left _ _)
  refine ⟨C, hC, fun t x ↦ ?_⟩
  rw [polyII_apply, polyLeadII_apply,
    ← (summable_polyII_term hN hbv t x).tsum_sub (summable_polyLeadII_term hN hbv t x)]
  have hterm (k : ℤ) :
      ‖(if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
              ((P.eval (k : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (if k = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
              ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖ ≤
        C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hPk : P.eval (k : ℝ) = 0
      · have h1 : (if k = 0 ∨ P.eval (k : ℝ) = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                ((P.eval (k : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) = 0 :=
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hPk) h
        have h2 : (if k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) = 0 := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hPk, zero_mul, Real.sin_zero,
            Complex.ofReal_zero, mul_zero, zero_div, zero_mul]
        have h3 : (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) =
            1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hk
        rw [h1, h2, h3, sub_self, norm_zero]
        exact mul_nonneg hC (by positivity)
      · simp only [hk, hPk, or_self, ↓reduceIte]
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hPkC : ((P.eval (k : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPk
        have hcC : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
        have heq :
            periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                ((P.eval (k : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
              periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                  ((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
              periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
                (((P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree - ((P.eval (k : ℝ) : ℝ) : ℂ)) /
                  ((P.leadingCoeff : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ) * (k : ℂ) ^ P.natDegree)) := by
          field_simp [hPkC, hcC, hkC]
        rw [heq, norm_mul, norm_mul, norm_mul, norm_div, norm_cexp_I_mul, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          show (P.leadingCoeff : ℂ) * (k : ℂ) ^ P.natDegree - ((P.eval (k : ℝ) : ℝ) : ℂ) =
            ((P.leadingCoeff * (k : ℝ) ^ P.natDegree - P.eval (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          show (P.leadingCoeff : ℂ) * ((P.eval (k : ℝ) : ℝ) : ℂ) * (k : ℂ) ^ P.natDegree =
            ((P.leadingCoeff * P.eval (k : ℝ) * (k : ℝ) ^ P.natDegree : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
          abs_mul, abs_mul, abs_pow, ← natAbs_cast_eq_abs]
        have hsin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (P.eval (k : ℝ) * t))
          (norm_nonneg (periodicFourierCoeff g k))
        have hstep1 :
            ‖periodicFourierCoeff g k‖ * |Real.sin (P.eval (k : ℝ) * t)| *
                (|P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                  (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree)) ≤
              ‖periodicFourierCoeff g k‖ *
                  |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree) := by
          calc
            ‖periodicFourierCoeff g k‖ * |Real.sin (P.eval (k : ℝ) * t)| *
                (|P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                  (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree))
              ≤ ‖periodicFourierCoeff g k‖ * 1 *
                  (|P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                    (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree)) :=
                mul_le_mul_of_nonneg_right hsin (by positivity)
            _ = _ := by ring
        refine hstep1.trans ?_
        have hkn_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
        by_cases hkK : K ≤ k.natAbs
        · have hbdP := hK k hkK
          have hsub := polynomial_eval_sub_leading_le P hk
          have hg_k := hbd_g k hk
          have hden_le : (|P.leadingCoeff| ^ 2 / 2) * (k.natAbs : ℝ) ^ (2 * P.natDegree) ≤
              |P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree := by
            calc
              (|P.leadingCoeff| ^ 2 / 2) * (k.natAbs : ℝ) ^ (2 * P.natDegree)
                = |P.leadingCoeff| * ((|P.leadingCoeff| / 2) * (k.natAbs : ℝ) ^ P.natDegree) *
                    (k.natAbs : ℝ) ^ P.natDegree := by rw [two_mul, pow_add]; ring
              _ ≤ |P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbdP (abs_nonneg _))
                    (by positivity)
          have hnum_le : ‖periodicFourierCoeff g k‖ *
                |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| ≤
              (Cg * A) * (k.natAbs : ℝ) ^ (P.natDegree - 1) / (k.natAbs : ℝ) := by
            calc
              ‖periodicFourierCoeff g k‖ *
                  |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree|
                ≤ (Cg / (k.natAbs : ℝ)) * (A * (k.natAbs : ℝ) ^ (P.natDegree - 1)) :=
                  mul_le_mul hg_k hsub (abs_nonneg _) (by positivity)
              _ = (Cg * A) * (k.natAbs : ℝ) ^ (P.natDegree - 1) / (k.natAbs : ℝ) := by ring
          calc
            ‖periodicFourierCoeff g k‖ *
                  |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree)
              ≤ ((Cg * A) * (k.natAbs : ℝ) ^ (P.natDegree - 1) / (k.natAbs : ℝ)) /
                  ((|P.leadingCoeff| ^ 2 / 2) * (k.natAbs : ℝ) ^ (2 * P.natDegree)) :=
                div_le_div₀ (by dsimp [A]; positivity) hnum_le (by positivity) hden_le
            _ = C_tail * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                have hpow_eq :
                    (k.natAbs : ℝ) ^ (P.natDegree - 1) * (k.natAbs : ℝ) ^ (P.natDegree + 2) =
                      (k.natAbs : ℝ) * (k.natAbs : ℝ) ^ (2 * P.natDegree) := by
                  rw [← pow_add, ← pow_succ']
                  congr 1; omega
                dsimp [C_tail, A]
                field_simp [hkn_pos.ne', abs_ne_zero.mpr hc0]
                rw [mul_assoc, hpow_eq, ← mul_assoc]
            _ ≤ C * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · have hmem : k ∈ Finset.Icc (-(K : ℤ)) K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsup := Finset.le_sup' (f := finBound) hmem
          simp only [finBound, hk, hPk, or_self, ↓reduceIte] at hsup
          calc
            ‖periodicFourierCoeff g k‖ *
                  |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree)
              = (‖periodicFourierCoeff g k‖ *
                    |P.eval (k : ℝ) - P.leadingCoeff * (k : ℝ) ^ P.natDegree| /
                  (|P.leadingCoeff| * |P.eval (k : ℝ)| * (k.natAbs : ℝ) ^ P.natDegree) *
                    (k.natAbs : ℝ) ^ (P.natDegree + 2)) *
                  (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) := by
                field_simp [hkn_pos.ne']
            _ ≤ C * (1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) :=
                mul_le_mul_of_nonneg_right (hsup.trans (le_max_right _ _)) (by positivity)
  have hs_diff := (summable_polyII_term hN hbv t x).sub (summable_polyLeadII_term hN hbv t x)
  have hs_rhs := (summable_inv_natAbs_pow (m := P.natDegree + 2) (by omega)).mul_left C
  calc
    ‖∑' k : ℤ, _‖ ≤ ∑' k : ℤ, ‖_‖ := norm_tsum_le_tsum_norm hs_diff.norm
    _ ≤ ∑' k : ℤ, C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2)) :=
        hs_diff.norm.tsum_le_tsum hterm hs_rhs
    _ = C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ (P.natDegree + 2) :=
        tsum_mul_left

/-! ### 2. Repaired `fkoqy.tex:998` & `1002`, Counterexamples, and Disproof of `fkoqy.tex:1006` -/

private lemma coeFn_finset_sum_Lp' {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : α → ℂ) =ᵐ[μ]
      fun a ↦ ∑ i ∈ s, ((f i : Lp ℂ p μ) : α → ℂ) a := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ p μ] with a ha; simpa using ha
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]

private lemma tendsto_finset_sum'' {ι β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → ℕ → β} {l : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | @insert a s ha ih =>
      have hfun : (fun M : ℕ ↦ ∑ i ∈ insert a s, f i M) =
          fun M : ℕ ↦ f a M + ∑ i ∈ s, f i M := by
        ext M
        exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_Icc_neg_atTop' :
    Tendsto (fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) atTop atTop := by
  rw [tendsto_atTop]
  refine fun s ↦ eventually_atTop.mpr ⟨s.sup Int.natAbs, fun M hM k hk ↦ ?_⟩
  have hk_le : k.natAbs ≤ M := le_trans (Finset.le_sup (f := Int.natAbs) hk) hM
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma tendsto_integral_norm_sub_symmFourierPartialSum' {h : ℝ → ℂ}
    (hbv : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi))) :
    Tendsto (fun M : ℕ ↦
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖) atTop (𝓝 0) := by
  have hint : IntervalIntegrable h volume 0 (2 * Real.pi) :=
    hbv.intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])
  have haesm := ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
    hint).aestronglyMeasurable
  let C : ℝ := ‖h 0‖ + (eVariationOn h (Set.Icc 0 (2 * Real.pi))).toReal
  have hmemLp_Ioc : MemLp h 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) := by
    refine MemLp.of_bound haesm C ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall fun y hy ↦ ?_))
    have hdist := hbv.dist_le ⟨hy.1.le, hy.2⟩ ⟨le_rfl, Real.two_pi_pos.le⟩
    rw [dist_eq_norm] at hdist; linarith [norm_le_norm_sub_add (h y) (h 0)]
  let hLift : AddCircle (2 * Real.pi) → ℂ := AddCircle.liftIoc (2 * Real.pi) 0 h
  have hL2 : MemLp hLift 2 AddCircle.haarAddCircle :=
    ((by simpa [zero_add] using hmemLp_Ioc :
      MemLp h 2 (volume.restrict (Set.Ioc 0 (0 + 2 * Real.pi)))).memLp_liftIoc).haarAddCircle
  let H : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := hL2.toLp
  have hcoeff (k : ℤ) : fourierCoeff H k = periodicFourierCoeff h k := by
    rw [fourierCoeff_congr_ae hL2.coeFn_toLp, fourierCoeff_liftIoc_eq,
      periodicFourierCoeff_eq_fourierCoeffOn]; congr 1; simp [zero_add]
  let S_Lp : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    fun M ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, fourierCoeff H k • fourierLp 2 k
  have hL2_conv : Tendsto (fun M : ℕ ↦ ‖H - S_Lp M‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp
      ((hasSum_fourier_series_L2 H).comp tendsto_Icc_neg_atTop')).congr
      fun M ↦ by dsimp [Function.comp_apply, S_Lp]; rw [norm_sub_rev]
  have hS_ae (M : ℕ) : (S_Lp M : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun b ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k * fourier k b := by
    have hall : ∀ᵐ b ∂AddCircle.haarAddCircle, ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((fourierCoeff H k • fourierLp (T := 2 * Real.pi) 2 k :
          Lp ℂ 2 AddCircle.haarAddCircle) : AddCircle (2 * Real.pi) → ℂ) b =
          periodicFourierCoeff h k * fourier k b :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ by
        filter_upwards [Lp.coeFn_smul (fourierCoeff H k) (fourierLp 2 k),
          coeFn_fourierLp (T := 2 * Real.pi) 2 k] with b hb1 hb2
        rw [hb1, Pi.smul_apply, smul_eq_mul, hb2, hcoeff k]
    filter_upwards [coeFn_finset_sum_Lp' (Finset.Icc (-(M : ℤ)) M)
      (fun k ↦ fourierCoeff H k • fourierLp (T := 2 * Real.pi) 2 k), hall] with b hb1 hb2
    rw [hb1]
    exact Finset.sum_congr rfl fun k hk ↦ hb2 k hk
  have hbound (M : ℕ) :
      ∫ y in (0 : ℝ)..(2 * Real.pi),
          ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖ ≤
        (2 * Real.pi) * ‖H - S_Lp M‖ := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have heq_on : Set.EqOn
        (fun y : ℝ ↦ ‖h y - symmFourierPartialSum (periodicFourierCoeff h) M y‖)
        (fun y : ℝ ↦ ‖hLift (y : AddCircle (2 * Real.pi)) -
          ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            periodicFourierCoeff h k * fourier k (y : AddCircle (2 * Real.pi))‖)
        (Set.Ioc 0 (2 * Real.pi)) := fun y hy ↦ by
      dsimp only [hLift]
      rw [← AddCircle.liftIoc_coe_apply (p := 2 * Real.pi) (a := 0) (f := h)
        (by simpa [zero_add] using hy), symmFourierPartialSum_apply]
      simp_rw [fourier_two_pi_apply]
    rw [setIntegral_congr_fun measurableSet_Ioc heq_on]
    have hpre := AddCircle.integral_preimage (2 * Real.pi) 0
      (fun b : AddCircle (2 * Real.pi) ↦ ‖hLift b - ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        periodicFourierCoeff h k * fourier k b‖)
    rw [zero_add] at hpre
    rw [hpre, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
      ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
    let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) := H - S_Lp M
    have hae_sub : (fun b : AddCircle (2 * Real.pi) ↦
        ‖hLift b - ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k * fourier k b‖)
        =ᵐ[AddCircle.haarAddCircle] fun b ↦ ‖(F : AddCircle (2 * Real.pi) → ℂ) b‖ := by
      filter_upwards [hL2.coeFn_toLp, hS_ae M, Lp.coeFn_sub H (S_Lp M)] with b hb1 hb2 hb3
      dsimp only [F]; rw [hb3, Pi.sub_apply, ← hb1, ← hb2]
    rw [integral_congr_ae hae_sub,
      integral_norm_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.memLp F).aestronglyMeasurable, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp F).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  exact squeeze_zero
    (fun M ↦ intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ norm_nonneg _)
    hbound (by simpa using hL2_conv.const_mul (2 * Real.pi))

private lemma integral_periodic_nat_mul' {φ : ℝ → ℝ} (hper : Function.Periodic φ (2 * Real.pi))
    (hint : ∀ a b : ℝ, IntervalIntegrable φ volume a b) (a : ℝ) (n : ℕ) :
    ∫ y in a..(a + (n : ℝ) * (2 * Real.pi)), φ y =
      (n : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi), φ y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc,
        ← intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _), ih,
        show ∫ y in (a + (n : ℝ) * (2 * Real.pi))..
          (a + (n : ℝ) * (2 * Real.pi) + 2 * Real.pi), φ y =
          ∫ y in (0 : ℝ)..(2 * Real.pi), φ y by
          simpa [zero_add] using hper.intervalIntegral_add_eq (a + (n : ℝ) * (2 * Real.pi)) 0]
      ring

private lemma intervalIntegrable_iteratedAntideriv' {g : ℝ → ℂ}
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) :
    ∀ (M : ℕ) (a b : ℝ), IntervalIntegrable (iteratedAntideriv M g) volume a b
  | 0, a, b => by
      simpa only [show iteratedAntideriv 0 g = g from funext (iteratedAntideriv_zero g)] using
        hg a b
  | M + 1, a, b =>
      (by simpa only [show iteratedAntideriv (M + 1) g =
          fun x ↦ ∫ y in (0 : ℝ)..x, iteratedAntideriv M g y from
            funext (iteratedAntideriv_succ M g)] using
          intervalIntegral.continuous_primitive
            (intervalIntegrable_iteratedAntideriv' hg M) 0 :
        Continuous (iteratedAntideriv (M + 1) g)).intervalIntegrable a b

private lemma iteratedAntideriv_const_mul' (g : ℝ → ℂ) (c : ℂ) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ c * g y) x = c * iteratedAntideriv M g x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y, intervalIntegral.integral_const_mul]

private lemma iteratedAntideriv_sub' {f g : ℝ → ℂ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b)
    (hg : ∀ a b : ℝ, IntervalIntegrable g volume a b) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ f y - g y) x =
      iteratedAntideriv M f x - iteratedAntideriv M g x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_sub (intervalIntegrable_iteratedAntideriv' hf M 0 x)
          (intervalIntegrable_iteratedAntideriv' hg M 0 x)]

private lemma iteratedAntideriv_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ∀ a b : ℝ, IntervalIntegrable (f i) volume a b) (M : ℕ) (x : ℝ) :
    iteratedAntideriv M (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, iteratedAntideriv M (f i) x := by
  induction M generalizing x with
  | zero => simp only [iteratedAntideriv_zero]
  | succ M ih =>
      simp only [iteratedAntideriv_succ]
      rw [intervalIntegral.integral_congr fun y _ ↦ ih y,
        intervalIntegral.integral_finsetSum fun i hi ↦
          intervalIntegrable_iteratedAntideriv' (hf i hi) M 0 x]

private lemma continuous_finset_sum' {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | @insert i s hi ih =>
      have hfun : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
        ext a
        exact Finset.sum_insert hi
      rw [hfun]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_iteratedAntideriv_symmFourierPartialSum' {h : ℝ → ℂ}
    (hper : Function.Periodic h (2 * Real.pi))
    (hbv : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi))) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    Tendsto (fun M : ℕ ↦ iteratedAntideriv m (symmFourierPartialSum (periodicFourierCoeff h) M) x)
      atTop (𝓝 (iteratedAntideriv m h x)) := by
  have hint_h : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b ↦
    (AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
      (min a b) (max a b)).intervalIntegrable subset_rfl
  let S : ℕ → ℝ → ℂ := fun M ↦ symmFourierPartialSum (periodicFourierCoeff h) M
  have hint_S (M : ℕ) : ∀ a b : ℝ, IntervalIntegrable (S M) volume a b := by
    have hcont : Continuous (S M) := by
      rw [show S M = fun y : ℝ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          periodicFourierCoeff h k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) from
        funext (symmFourierPartialSum_apply _ M)]
      exact continuous_finset_sum' _ fun k _ ↦ by fun_prop
    exact fun a b ↦ hcont.intervalIntegrable a b
  have hS_per (M : ℕ) : Function.Periodic (S M) (2 * Real.pi) := fun y ↦ by
    simp only [S, symmFourierPartialSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show Complex.I * (k : ℂ) * ((y + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (y : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let K : ℕ := Nat.ceil (|x| / (2 * Real.pi)) + 1
  let a : ℝ := -(K : ℝ) * (2 * Real.pi)
  let b : ℝ := (K : ℝ) * (2 * Real.pi)
  have hx_abs : |x| ≤ b := (div_le_iff₀ Real.two_pi_pos).mp
    ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _))
  have hab : a ≤ b := by dsimp [a, b]; linarith [abs_nonneg x]
  have ha0 : a ≤ 0 := by dsimp [a]; linarith [abs_nonneg x, hx_abs]
  have h0b : 0 ≤ b := le_trans (abs_nonneg x) hx_abs
  have hxIcc : x ∈ Set.Icc a b := ⟨by linarith [neg_le_abs x, hx_abs], (le_abs_self x).trans hx_abs⟩
  let δ₀ : ℕ → ℝ := fun M ↦ ∫ y in a..b, ‖h y - S M y‖
  have hδ₀_eq (M : ℕ) :
      δ₀ M = ((2 * K : ℕ) : ℝ) * ∫ y in (0 : ℝ)..(2 * Real.pi), ‖h y - S M y‖ := by
    have hb_eq : b = a + ((2 * K : ℕ) : ℝ) * (2 * Real.pi) := by dsimp [a, b]; push_cast; ring
    dsimp only [δ₀]; rw [hb_eq]
    exact integral_periodic_nat_mul' (fun y ↦ by rw [hper y, hS_per M y])
      (fun u v ↦ ((hint_h u v).sub (hint_S M u v)).norm) a (2 * K)
  have hδ₀_tend : Tendsto δ₀ atTop (𝓝 0) := by
    have h0 := (tendsto_integral_norm_sub_symmFourierPartialSum' hbv).const_mul ((2 * K : ℕ) : ℝ)
    rw [mul_zero] at h0; exact h0.congr fun M ↦ (hδ₀_eq M).symm
  have hstep : ∀ k M : ℕ, ∀ y ∈ Set.Icc a b,
      ‖iteratedAntideriv (k + 1) h y - iteratedAntideriv (k + 1) (S M) y‖ ≤ (b - a) ^ k * δ₀ M := by
    intro k; induction k with
    | zero =>
        intro M y hy
        rw [pow_zero, one_mul, ← iteratedAntideriv_sub' hint_h (hint_S M), iteratedAntideriv_succ,
          show iteratedAntideriv 0 (fun z ↦ h z - S M z) = fun z ↦ h z - S M z from
            funext (iteratedAntideriv_zero _)]
        have hsub : Set.uIoc 0 y ⊆ Set.uIoc a b := by
          rw [Set.uIoc_of_le hab, Set.uIoc_eq_union]
          exact Set.union_subset (fun z hz ↦ ⟨ha0.trans_lt hz.1, hz.2.trans hy.2⟩)
            (fun z hz ↦ ⟨hy.1.trans_lt hz.1, hz.2.trans h0b⟩)
        calc
          ‖∫ z in (0 : ℝ)..y, (h z - S M z)‖ ≤ |∫ z in (0 : ℝ)..y, ‖h z - S M z‖| :=
            intervalIntegral.norm_integral_le_abs_integral_norm
          _ ≤ |∫ z in a..b, ‖h z - S M z‖| := intervalIntegral.abs_integral_mono_interval hsub
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (((hint_h a b).sub (hint_S M a b)).norm)
          _ = δ₀ M := abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
    | succ k ih =>
        intro M y hy
        rw [← iteratedAntideriv_sub' hint_h (hint_S M), iteratedAntideriv_succ]
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y)
          (f := iteratedAntideriv (k + 1) (fun t ↦ h t - S M t)) (C := (b - a) ^ k * δ₀ M)
          fun z hz ↦ by
            rw [iteratedAntideriv_sub' hint_h (hint_S M) (k + 1) z]
            rcases (Set.uIcc_eq_union (a := (0 : ℝ)) (b := y) ▸
              Set.uIoc_subset_uIcc hz) with hz1 | hz2
            · exact ih M z ⟨ha0.trans hz1.1, hz1.2.trans hy.2⟩
            · exact ih M z ⟨hy.1.trans hz2.1, hz2.2.trans h0b⟩
        have hy_len : |y - 0| ≤ b - a := by
          rw [sub_zero, abs_le]; constructor <;> linarith [hy.1, hy.2]
        have hnonneg : 0 ≤ (b - a) ^ k * δ₀ M := mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) k)
          (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
        calc
          ‖∫ z in (0 : ℝ)..y, iteratedAntideriv (k + 1) (fun t ↦ h t - S M t) z‖
            ≤ ((b - a) ^ k * δ₀ M) * |y - 0| := hle_int
          _ ≤ ((b - a) ^ k * δ₀ M) * (b - a) := mul_le_mul_of_nonneg_left hy_len hnonneg
          _ = (b - a) ^ (k + 1) * δ₀ M := by rw [pow_succ]; ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun M ↦ by simpa [norm_sub_rev] using hstep k M x hxIcc)
    (by simpa using hδ₀_tend.const_mul ((b - a) ^ k))

private lemma periodicFourierCoeff_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) (k : ℤ) :
    periodicFourierCoeff (fun x ↦ ∑ i ∈ s, f i x) k = ∑ i ∈ s, periodicFourierCoeff (f i) k := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume 0 (2 * Real.pi)) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume 0 (2 * Real.pi) := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ)).intervalIntegrable _ _
    | @insert a t ha iht =>
        simp_rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [periodicFourierCoeff_eq_integral]; simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [periodicFourierCoeff_add (hf a (Finset.mem_insert_self a s))
          (hint s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma boundedVariationOn_sub_const_periodic' {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (s : ℝ) :
    BoundedVariationOn (fun y ↦ g (y - s)) (Set.Icc 0 (2 * Real.pi)) := by
  have hbv_shift := AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
    (-s) (2 * Real.pi - s)
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y - s) (Set.Icc 0 (2 * Real.pi))
      (Set.Icc (-s) (2 * Real.pi - s)) := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ((eVariationOn.comp_le_of_monotoneOn g (fun y ↦ y - s)
    (fun _ _ _ _ h ↦ sub_le_sub_right h s) hmaps).trans_lt hbv_shift.lt_top).ne

/-- **Repaired `fkoqy.tex:998` & `1002`**: at rational time $t^* = \pi p / q$ ($0 < q$), for an
integral polynomial $P$ of degree $N \ge 2$ and $2\pi$-periodic bounded-variation $g$ with
$\langle g \rangle = 0$, `polyLeadII P g (π * p / q) x` equals $(i^N / c_N)$ times the shifted
$N$-fold antiderivative combination with degree-$(N-1)$ Taylor boundary corrections plus
$\sum_{j < N} \bar{C}_j x^j$ (with the restored $i^j$ factor in `polyPartialC`). -/
theorem polyLeadII_rational_eq_repaired {P : Polynomial ℝ} (hP : IsIntegralPolynomial P)
    (hN : 2 ≤ P.natDegree) (p : ℤ) {q : ℕ} (hq : 0 < q) {g : ℝ → ℂ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (hmean : periodicMean g = 0)
    (x : ℝ) :
    polyLeadII P g (Real.pi * (p : ℝ) / (q : ℝ)) x =
      (Complex.I ^ P.natDegree / (P.leadingCoeff : ℂ)) *
          ∑ j ∈ Finset.range (2 * q),
            sinRevivalCoeff P p q j *
              (iteratedAntideriv P.natDegree g (x - Real.pi * (j : ℝ) / (q : ℝ)) -
                ∑ r ∈ Finset.range P.natDegree,
                  iteratedAntideriv (P.natDegree - r) g (-(Real.pi * (j : ℝ) / (q : ℝ))) *
                    (x : ℂ) ^ r / (r.factorial : ℂ)) +
        ∑ j ∈ Finset.range P.natDegree,
          polyPartialC P g (Real.pi * (p : ℝ) / (q : ℝ)) j * (x : ℂ) ^ j := by
  have hP0 : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hN; omega
  have hcC : (P.leadingCoeff : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
  let N : ℕ := P.natDegree
  let t : ℝ := Real.pi * (p : ℝ) / (q : ℝ)
  let b : ℕ → ℂ := sinRevivalCoeff P p q
  let h : ℝ → ℂ := fun y ↦ ∑ j ∈ Finset.range (2 * q), b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))
  have hper_h : Function.Periodic h (2 * Real.pi) := fun y ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [show y + 2 * Real.pi - Real.pi * (j : ℝ) / (q : ℝ) =
      (y - Real.pi * (j : ℝ) / (q : ℝ)) + 2 * Real.pi by ring, hper]
  have hbv_j (j : ℕ) : BoundedVariationOn (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ)))
      (Set.Icc 0 (2 * Real.pi)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖b j‖₊) fun z₁ z₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, coe_nnNorm]).comp_boundedVariationOn
      (boundedVariationOn_sub_const_periodic' hper hbv _)
  have hbv_h : BoundedVariationOn h (Set.Icc 0 (2 * Real.pi)) := by
    have hsum : ∀ s : Finset ℕ, BoundedVariationOn
        (fun y ↦ ∑ j ∈ s, b j * g (y - Real.pi * (j : ℝ) / (q : ℝ)))
        (Set.Icc 0 (2 * Real.pi)) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]; rw [BoundedVariationOn,
            eVariationOn.constant_on fun _ ⟨_, _, hy⟩ _ ⟨_, _, hz⟩ ↦ hy ▸ hz ▸ rfl]
          exact ENNReal.zero_ne_top
      | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hbv_j a).add ih
    exact hsum (Finset.range (2 * q))
  have hcoeff_h (k : ℤ) : periodicFourierCoeff h k =
      periodicFourierCoeff g k * sinMultiplier P p q k := by
    rw [periodicFourierCoeff_finset_sum' _ _ fun j _ ↦
      (hbv_j j).intervalIntegrable (by rw [Set.uIcc_of_le Real.two_pi_pos.le])]
    have hterm (j : ℕ) :
        periodicFourierCoeff (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))) k =
          periodicFourierCoeff g k *
            (b j * Complex.exp (-Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ))) := by
      rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_sub_const hper]; push_cast
      rw [show -Complex.I * (k : ℂ) * ((Real.pi : ℂ) * (j : ℂ) / (q : ℂ)) =
        -Complex.I * (k : ℂ) * (Real.pi : ℂ) * (j : ℂ) / (q : ℂ) by ring]; ring
    simp_rw [hterm, ← Finset.mul_sum, b, sinRevivalCoeff_eq_idftCoeff]
    congr 1; exact sum_idftCoeff_mul_exp hq (sinMultiplier_periodic hP p hq) k
  have h_lhs : Tendsto (fun M : ℕ ↦ (Complex.I ^ N / (P.leadingCoeff : ℂ)) *
      iteratedAntideriv N (symmFourierPartialSum (periodicFourierCoeff h) M) x)
      atTop (𝓝 ((Complex.I ^ N / (P.leadingCoeff : ℂ)) * iteratedAntideriv N h x)) :=
    (tendsto_iteratedAntideriv_symmFourierPartialSum' hper_h hbv_h (by omega : 1 ≤ N) x).const_mul _
  have h_part (M : ℕ) :
      (Complex.I ^ N / (P.leadingCoeff : ℂ)) *
          iteratedAntideriv N (symmFourierPartialSum (periodicFourierCoeff h) M) x =
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                ((P.leadingCoeff : ℂ) * (k : ℂ) ^ N) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
          ∑ j ∈ Finset.range N, ((Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 then (0 : ℂ) else
              periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
                (k : ℂ) ^ (N - j)) * (x : ℂ) ^ j := by
    rw [show symmFourierPartialSum (periodicFourierCoeff h) M = fun y : ℝ ↦
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, periodicFourierCoeff h k *
          Complex.exp (Complex.I * (k : ℂ) * (y : ℂ)) from
        funext (symmFourierPartialSum_apply _ M),
      iteratedAntideriv_finset_sum' _ _ (fun _ _ u v ↦
        (by fun_prop : Continuous _).intervalIntegrable u v), Finset.mul_sum]
    have hsplit (k : ℤ) :
        (Complex.I ^ N / (P.leadingCoeff : ℂ)) * iteratedAntideriv N
            (fun y ↦ periodicFourierCoeff h k * Complex.exp (Complex.I * (k : ℂ) * (y : ℂ))) x =
          (if k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
              ((P.leadingCoeff : ℂ) * (k : ℂ) ^ N) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
          ∑ j ∈ Finset.range N, ((Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
            (if k = 0 then (0 : ℂ) else periodicFourierCoeff g k *
              (Real.sin (P.eval (k : ℝ) * t) : ℂ) / (k : ℂ) ^ (N - j))) * (x : ℂ) ^ j := by
      rw [iteratedAntideriv_const_mul']
      by_cases hk : k = 0
      · subst hk
        have h0 : periodicFourierCoeff h 0 = 0 := by
          rw [hcoeff_h 0, periodicFourierCoeff_zero_eq_periodicMean, hmean, zero_mul]
        simp [h0]
      · simp only [hk, ↓reduceIte, hcoeff_h k, sinMultiplier_apply]
        rw [show P.eval (k : ℝ) * (Real.pi * (p : ℝ) / (q : ℝ)) = P.eval (k : ℝ) * t from rfl,
          iteratedAntideriv_exp N hk x, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
        congr 1
        · rw [mul_pow]; field_simp [Complex.I_ne_zero, hkC, hcC]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hIN : Complex.I ^ N = Complex.I ^ j * Complex.I ^ (N - j) := by
            rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]
          have hfj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [mul_pow, hIN]; field_simp [Complex.I_ne_zero, hkC, hfj, hcC]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_rhs1 : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      if k = 0 then (0 : ℂ) else periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
        ((P.leadingCoeff : ℂ) * (k : ℂ) ^ N) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
      atTop (𝓝 (polyLeadII P g t x)) :=
    ((summable_polyLeadII_term hN hbv t x).hasSum.comp tendsto_Icc_neg_atTop').congr fun _ ↦ rfl
  have h_rhs2 : Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range N,
      ((Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ))) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (P.eval (k : ℝ) * t) : ℂ) /
            (k : ℂ) ^ (N - j)) * (x : ℂ) ^ j)
      atTop (𝓝 (∑ j ∈ Finset.range N, polyPartialC P g t j * (x : ℂ) ^ j)) :=
    tendsto_finset_sum'' _ fun j hj ↦ by
      have hinner := ((summable_polyPartialC_term (Finset.mem_range.mp hj) hbv t).hasSum.comp
        tendsto_Icc_neg_atTop').congr fun _ ↦ rfl
      simpa [polyPartialC_apply] using
        (hinner.const_mul (Complex.I ^ j / ((j.factorial : ℂ) * (P.leadingCoeff : ℂ)))).mul_const
          ((x : ℂ) ^ j)
  have heq_limit := tendsto_nhds_unique (h_lhs.congr h_part) (h_rhs1.sub h_rhs2)
  have hint_g : ∀ u v : ℝ, IntervalIntegrable g volume u v := fun u v ↦
    (AddCircle.boundedVariationOn_Icc_of_periodic Real.two_pi_pos hper hbv
      (min u v) (max u v)).intervalIntegrable subset_rfl
  have h_expand : iteratedAntideriv N h x =
      ∑ j ∈ Finset.range (2 * q), b j *
        (iteratedAntideriv N g (x - Real.pi * (j : ℝ) / (q : ℝ)) -
          ∑ r ∈ Finset.range N, iteratedAntideriv (N - r) g (-(Real.pi * (j : ℝ) / (q : ℝ))) *
            (x : ℂ) ^ r / (r.factorial : ℂ)) := by
    dsimp only [h]
    have hshift_int (j : ℕ) (hj : j ∈ Finset.range (2 * q)) (u v : ℝ) :
        IntervalIntegrable (fun y ↦ b j * g (y - Real.pi * (j : ℝ) / (q : ℝ))) volume u v := by
      have hi := (hint_g (u - Real.pi * (j : ℝ) / (q : ℝ))
        (v - Real.pi * (j : ℝ) / (q : ℝ))).comp_sub_right (Real.pi * (j : ℝ) / (q : ℝ))
      simp only [sub_add_cancel] at hi; exact hi.const_mul (b j)
    rw [iteratedAntideriv_finset_sum' _ _ hshift_int]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [iteratedAntideriv_const_mul', iteratedAntideriv_shift_sub hint_g N]
  rw [← h_expand]; dsimp only [N, t] at heq_limit ⊢; linear_combination -heq_limit

/-- **Counterexample refuting `fkoqy.tex:998`**: at $P(k) = k^2$, $g(x) = \cos x + \cos(4x)$, and
$t = \pi/2$ ($p = 1, q = 2$), the printed identity omitting Taylor shift corrections fails
everywhere (with both `polyPartialC` and `polyLiteralPartialC`), and admits no weights `b : ℕ → ℂ`
on $[3\pi/2, 2\pi)$. -/
theorem fkoqy_998_counterexample :
    let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2
    let g : ℝ → ℂ := fun x ↦ ((Real.cos x + Real.cos (4 * x) : ℝ) : ℂ)
    (∀ x : ℝ, polyLeadII P g (Real.pi / 2) x = Complex.cos (x : ℂ)) ∧
    (∀ j < 2, polyLiteralPartialC P g (Real.pi / 2) j = polyPartialC P g (Real.pi / 2) j) ∧
    (∀ x : ℝ,
      (Complex.I ^ 2 / (P.leadingCoeff : ℂ) * ∑ j ∈ Finset.range 4,
          sinRevivalCoeff P 1 2 j * iteratedAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, polyLiteralPartialC P g (Real.pi / 2) j * (x : ℂ) ^ j ≠
        polyLeadII P g (Real.pi / 2) x) ∧
    (¬ ∃ b : ℕ → ℂ, ∀ x ∈ Set.Ico (3 * Real.pi / 2) (2 * Real.pi),
      (Complex.I ^ 2 / (P.leadingCoeff : ℂ) * ∑ j ∈ Finset.range 4,
          b j * iteratedAntideriv 2 g (x - Real.pi * (j : ℝ) / 2)) +
        ∑ j ∈ Finset.range 2, polyLiteralPartialC P g (Real.pi / 2) j * (x : ℂ) ^ j =
        polyLeadII P g (Real.pi / 2) x) := by
  dsimp only
  let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2
  let g : ℝ → ℂ := fun x ↦ ((Real.cos x + Real.cos (4 * x) : ℝ) : ℂ)
  have hdeg : P.natDegree = 2 := Polynomial.natDegree_X_pow 2
  have hlc : P.leadingCoeff = 1 := Polynomial.leadingCoeff_X_pow 2
  have hlead_eq : ∀ x, polyLeadII P g (Real.pi / 2) x = monomialII 2 g (Real.pi / 2) x :=
    fun x ↦ by
      simp only [polyLeadII_apply, monomialII_apply, P, hdeg, hlc, Complex.ofReal_one, one_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
  have hC_eq : ∀ j : ℕ, polyPartialC P g (Real.pi / 2) j = monomialPartialC 2 g (Real.pi / 2) j :=
    fun j ↦ by
      simp only [polyPartialC_apply, monomialPartialC_apply, P, hdeg, hlc, Complex.ofReal_one,
        mul_one, Polynomial.eval_pow, Polynomial.eval_X]
  obtain ⟨_, _, _, _, _, hII, _, hC1, _, _, hfail, _, hnot, _⟩ := thm_ge_eq_counterexample
  have hlit_eq :
      ∀ j < 2, polyLiteralPartialC P g (Real.pi / 2) j = polyPartialC P g (Real.pi / 2) j := by
    intro j hj
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · simp only [polyLiteralPartialC_apply, polyPartialC_apply, pow_zero]
    · have h0 : polyPartialC P g (Real.pi / 2) 1 = 0 := (hC_eq 1).trans hC1
      rw [polyPartialC_apply] at h0
      have hne : Complex.I ^ 1 / ((Nat.factorial 1 : ℂ) * (P.leadingCoeff : ℂ)) ≠ 0 := by
        simp [P]
      have hsum0 := (mul_eq_zero.mp h0).resolve_left hne
      rw [polyLiteralPartialC_apply, polyPartialC_apply, hsum0, mul_zero, mul_zero]
  have hsum_eq (x : ℝ) :
      ∑ j ∈ Finset.range 2, polyLiteralPartialC P g (Real.pi / 2) j * (x : ℂ) ^ j =
        ∑ j ∈ Finset.range 2, monomialPartialC 2 g (Real.pi / 2) j * (x : ℂ) ^ j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hlit_eq j (Finset.mem_range.mp hj), hC_eq j]
  have hdiv1 : Complex.I ^ 2 / (P.leadingCoeff : ℂ) = Complex.I ^ 2 := by simp [P]
  refine ⟨fun x ↦ (hlead_eq x).trans (hII x), hlit_eq, fun x h ↦ hfail x ?_,
    fun ⟨b, hb⟩ ↦ hnot ⟨b, fun x hx ↦ ?_⟩⟩
  · rw [hdiv1, hsum_eq x, hlead_eq x] at h
    exact h
  · have h := hb x hx
    rw [hdiv1, hsum_eq x, hlead_eq x] at h
    exact h

private lemma periodicFourierCoeff_cexp_int' (n k : ℤ) :
    periodicFourierCoeff (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) k =
      if k = n then 1 else 0 := by
  rw [periodicFourierCoeff_eq_integral]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  by_cases hkn : k = n
  · subst hkn; simp only [↓reduceIte]
    have h1 : (fun x : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) = fun _ ↦ (1 : ℂ) := by
      ext x; rw [← Complex.exp_add, show Complex.I * (k : ℂ) * (x : ℂ) +
        -Complex.I * (k : ℂ) * (x : ℂ) = 0 by ring, Complex.exp_zero]
    rw [h1, intervalIntegral.integral_const, sub_zero, Complex.real_smul, one_div]
    push_cast; field_simp [hpi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    let a : ℂ := Complex.I * ((n - k : ℤ) : ℂ)
    have ha : a ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hkn)))
    have hrew : (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) := by
      ext x; rw [← Complex.exp_add]; congr 1; dsimp [a]; push_cast; ring
    have hexp2 : Complex.exp (a * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show a * ((2 * Real.pi : ℝ) : ℂ) =
        ((n - k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by dsimp [a]; push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I (n - k)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp (a * (t : ℂ)) / a) (Complex.exp (a * (x : ℂ))) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ a * (t : ℂ)) a x := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a
      have hd2 := (hd1.cexp).div_const a
      simpa [mul_div_cancel_right₀ _ ha] using hd2
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (a * (x : ℂ)) := by fun_prop
    rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi)), Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, hexp2, sub_self]
    simp

/-- **Counterexample refuting printed $\bar{C}_j$ in `fkoqy.tex:1002` (and `fkoqy.tex:998`)**:
at $P(k) = k^2$, $g(x) = \sin x$, and $t = \pi / 2$, the literal printed coefficient
$\bar{C}_1^{\mathrm{lit}} = -i$ differs from the repaired coefficient $\bar{C}_1 = 1$
(missing the factor $i^1$), causing the printed identity at $x = 1$ to differ from the true sum
by $(1 + i) \neq 0$. -/
theorem fkoqy_1002_counterexample :
    let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2
    let g : ℝ → ℂ := fun x ↦ (Real.sin x : ℂ)
    Function.Periodic g (2 * Real.pi) ∧
    BoundedVariationOn g (Set.Icc 0 (2 * Real.pi)) ∧
    periodicMean g = 0 ∧
    polyLiteralPartialC P g (Real.pi / 2) 1 = -Complex.I ∧
    polyPartialC P g (Real.pi / 2) 1 = 1 ∧
    polyLiteralPartialC P g (Real.pi / 2) 1 ≠ polyPartialC P g (Real.pi / 2) 1 ∧
    (Complex.I ^ 2 / (P.leadingCoeff : ℂ) * ∑ j ∈ Finset.range 4,
        sinRevivalCoeff P 1 2 j *
          (iteratedAntideriv 2 g (1 - Real.pi * (j : ℝ) / 2) -
            ∑ r ∈ Finset.range 2,
              iteratedAntideriv (2 - r) g (-(Real.pi * (j : ℝ) / 2)) *
                ((1 : ℝ) : ℂ) ^ r / (r.factorial : ℂ))) +
      ∑ j ∈ Finset.range 2, polyLiteralPartialC P g (Real.pi / 2) j * ((1 : ℝ) : ℂ) ^ j ≠
      polyLeadII P g (Real.pi / 2) 1 := by
  dsimp only
  let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2
  let g : ℝ → ℂ := fun x ↦ (Real.sin x : ℂ)
  have hper_g : Function.Periodic g (2 * Real.pi) := fun x ↦ by
    simp only [g, Real.sin_add_two_pi]
  have hbv_g : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi)) := by
    have hlip : LipschitzWith 1 Real.sin :=
      lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (Real.hasDerivAt_sin x).differentiableAt)
        fun x ↦ by
          rw [(Real.hasDerivAt_sin x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
          exact Real.abs_cos_le_one x
    have hbv_id : BoundedVariationOn id (Set.Icc 0 (2 * Real.pi)) := by
      rw [BoundedVariationOn, eVariationOn_id_Icc]; exact ENNReal.ofReal_ne_top
    exact (Complex.isometry_ofReal.lipschitzWith.comp hlip).comp_boundedVariationOn hbv_id
  have hcoeff_g (k : ℤ) : periodicFourierCoeff g k =
      (-Complex.I / 2 : ℂ) * (if k = 1 then 1 else 0) +
        (Complex.I / 2 : ℂ) * (if k = -1 then 1 else 0) := by
    have hg_split : g = fun x : ℝ ↦
        (-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ)) +
          (Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (x : ℂ)) := by
      ext x
      rw [show Complex.I * ((1 : ℤ) : ℂ) * (x : ℂ) = (x : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * ((-1 : ℤ) : ℂ) * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_sin]
      dsimp only [g]
      linear_combination (Real.sin x : ℂ) * Complex.I_sq
    rw [hg_split, periodicFourierCoeff_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      periodicFourierCoeff_const_mul, periodicFourierCoeff_const_mul,
      periodicFourierCoeff_cexp_int' 1 k, periodicFourierCoeff_cexp_int' (-1) k]
  have hmean_g : periodicMean g = 0 := by
    rw [← periodicFourierCoeff_zero_eq_periodicMean, hcoeff_g 0]; norm_num
  have hsum2 (F : ℤ → ℂ) (hF : ∀ k : ℤ, k = 0 ∨ periodicFourierCoeff g k = 0 → F k = 0) :
      (∑' k : ℤ, F k) = F (-1) + F 1 := by
    rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ)) fun k hk ↦ hF k (Or.inr (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hcoeff_g k]; simp [hk.1, hk.2]))]
    simp only [Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
  have hC1_rep : polyPartialC P g (Real.pi / 2) 1 = 1 := by
    rw [polyPartialC_apply, hsum2 _ fun k hk ↦ by
      rcases hk with rfl | h0
      · simp
      · split_ifs <;> simp [h0]]
    simp only [P, Polynomial.natDegree_X_pow, Polynomial.leadingCoeff_X_pow, Nat.reduceSub,
      pow_one, Nat.factorial_one, Nat.cast_one, Complex.ofReal_one, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      neg_sq, one_pow, one_mul, Real.sin_pi_div_two, hcoeff_g]
    norm_num
    linear_combination -Complex.I_sq
  have hC1_lit : polyLiteralPartialC P g (Real.pi / 2) 1 = -Complex.I := by
    rw [polyLiteralPartialC_apply, hsum2 _ fun k hk ↦ by
      rcases hk with rfl | h0
      · simp
      · split_ifs <;> simp [h0]]
    simp only [P, Polynomial.natDegree_X_pow, Polynomial.leadingCoeff_X_pow, Nat.reduceSub,
      pow_one, Nat.factorial_one, Nat.cast_one, Complex.ofReal_one, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X, Int.reduceNeg, Int.cast_neg, Int.cast_one,
      neg_sq, one_pow, one_mul, Real.sin_pi_div_two, hcoeff_g]
    norm_num
    ring
  have hC0_eq : polyLiteralPartialC P g (Real.pi / 2) 0 = polyPartialC P g (Real.pi / 2) 0 := by
    simp only [polyLiteralPartialC_apply, polyPartialC_apply, pow_zero]
  have hne : polyLiteralPartialC P g (Real.pi / 2) 1 ≠ polyPartialC P g (Real.pi / 2) 1 := by
    rw [hC1_lit, hC1_rep]
    intro h
    have him := congr_arg Complex.im h
    norm_num at him
  have hrep := polyLeadII_rational_eq_repaired (isIntegralPolynomial_X_pow 2)
    (by simp [P] : 2 ≤ P.natDegree) 1 (by decide : 0 < 2) hper_g hbv_g hmean_g 1
  dsimp only [P, g] at hrep hC0_eq hC1_lit hC1_rep ⊢
  simp only [Int.cast_one, Nat.cast_ofNat, Polynomial.natDegree_X_pow, mul_one,
    show 2 * 2 = 4 from rfl] at hrep
  refine ⟨hper_g, hbv_g, hmean_g, hC1_lit, hC1_rep, hne, fun hbad ↦ ?_⟩
  rw [← hbad] at hrep
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hC0_eq, hC1_lit, hC1_rep, Complex.ofReal_one, pow_zero, pow_one, mul_one] at hrep
  have hdiff : (1 : ℂ) + Complex.I = 0 := by linear_combination -hrep
  have him := congr_arg Complex.im hdiff
  norm_num at him

/-- **Disproof of `fkoqy.tex:1006` (`ContDiff ℝ (N - 1)` at $t_k^0 = (2k - 1)\pi/2$)**:
for the integral polynomial $P(k) = k^2 + 1$ ($N = 2$, $N - 1 = 1$) and initial data
$f = g = \sigma$, at every $t_k^0 = (2k - 1)\pi/2$ ($k \in \mathbb{Z}$), the bidirectional
solution Fourier series converges everywhere to `-dirichletMidpoint` of $\sigma$,
which takes constant value $+1$ on $(0, \pi)$ and $-1$ on $(-\pi, 0)$ and hence is neither
continuous at $0$ nor $C^1$. -/
theorem stepDatum_integralPoly_not_contDiff_one (k : ℤ) :
    let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2 + 1
    let t₀ : ℝ := (2 * (k : ℝ) - 1) * Real.pi / 2
    let coeff : ℤ → ℂ := fun m ↦
      periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m *
          (Real.cos (P.eval (m : ℝ) * t₀) : ℂ) +
        (if m = 0 ∨ P.eval (m : ℝ) = 0 then 0 else
          periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m *
            (Real.sin (P.eval (m : ℝ) * t₀) : ℂ) / ((P.eval (m : ℝ) : ℝ) : ℂ))
    IsIntegralPolynomial P ∧
    P.natDegree = 2 ∧
    (∀ x : ℝ, HasSymmFourierSum coeff x
      (-dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x)) ∧
    (∀ u : ℝ → ℂ, (∀ x : ℝ, HasSymmFourierSum coeff x (u x)) →
      ¬ ContinuousAt u 0 ∧ ¬ Continuous u ∧ ¬ ContDiff ℝ 1 u) := by
  dsimp only
  let P : Polynomial ℝ := (Polynomial.X : Polynomial ℝ) ^ 2 + 1
  let t₀ : ℝ := (2 * (k : ℝ) - 1) * Real.pi / 2
  let coeff : ℤ → ℂ := fun m ↦
    periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m *
        (Real.cos (P.eval (m : ℝ) * t₀) : ℂ) +
      (if m = 0 ∨ P.eval (m : ℝ) = 0 then 0 else
        periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m *
          (Real.sin (P.eval (m : ℝ) * t₀) : ℂ) / ((P.eval (m : ℝ) : ℝ) : ℂ))
  have hP_int : IsIntegralPolynomial P := by
    rw [isIntegralPolynomial_iff_exists]
    exact ⟨(Polynomial.X : Polynomial ℤ) ^ 2 + 1, by simp [P]⟩
  have hP_deg : P.natDegree = 2 := by
    dsimp only [P]
    compute_degree!
  have hcoeff_eq (m : ℤ) : coeff m = -periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m := by
    dsimp only [coeff]
    by_cases hm : Even m
    · have h0 : periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m = 0 := by
        rw [periodicFourierCoeff_stepDatum]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
      simp [h0]
    · obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hm
      let M : ℤ := (2 * j ^ 2 + 2 * j + 1) * (2 * k - 1)
      let Q : ℤ := j ^ 2 * (2 * k - 1) + j * (2 * k - 1) + k - 1
      have hMQ : M = 2 * Q + 1 := by dsimp [M, Q]; ring
      have harg : P.eval (((2 * j + 1 : ℤ) : ℝ)) * t₀ = (M : ℝ) * Real.pi := by
        simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        dsimp only [t₀, M]
        push_cast
        ring
      have hsin0 : Real.sin (P.eval (((2 * j + 1 : ℤ) : ℝ)) * t₀) = 0 := by
        rw [harg, Real.sin_int_mul_pi]
      have hcos1 : Real.cos (P.eval (((2 * j + 1 : ℤ) : ℝ)) * t₀) = -1 := by
        rw [harg, hMQ]
        rw [show ((2 * Q + 1 : ℤ) : ℝ) * Real.pi = Real.pi + (Q : ℝ) * (2 * Real.pi) by
          push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]
      rw [hsin0, hcos1]
      simp
  have hper_s : Function.Periodic (fun y ↦ (stepDatum y : ℂ)) (2 * Real.pi) :=
    fun y ↦ by simp [periodic_stepDatum y]
  have hsum (x : ℝ) :
      HasSymmFourierSum coeff x (-dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x) := by
    have h1 := (hasSymmFourierSum_periodicFourierCoeff hper_s
      boundedVariationOn_complex_stepDatum x).const_mul (-1 : ℂ)
    have hfun : (fun m : ℤ ↦ (-1 : ℂ) * periodicFourierCoeff (fun y ↦ (stepDatum y : ℂ)) m) =
        coeff := funext fun m ↦ by rw [hcoeff_eq m]; ring
    rw [hfun] at h1
    simpa using h1
  refine ⟨hP_int, hP_deg, hsum, fun u hu ↦ ?_⟩
  have hu_eq (x : ℝ) : u x = -dirichletMidpoint (fun y ↦ (stepDatum y : ℂ)) x :=
    (hu x).unique (hsum x)
  have hu_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : u x = 1 := by
    have hev : (fun y ↦ (stepDatum y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ (-1 : ℂ) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        simp [stepDatum_of_mem_Ico_zero_pi ⟨hy.1.le, hy.2⟩]
    have hcont : ContinuousAt (fun y ↦ (stepDatum y : ℂ)) x :=
      continuousAt_const.congr hev.symm
    rw [hu_eq x, dirichletMidpoint_of_continuousAt hcont,
      stepDatum_of_mem_Ico_zero_pi ⟨hx.1.le, hx.2⟩]
    norm_num
  have hu_neg {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) 0) : u x = -1 := by
    have hev : (fun y ↦ (stepDatum y : ℂ)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) :=
      Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        have hy2 : y + 2 * Real.pi ∈ Set.Ico Real.pi (2 * Real.pi) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        dsimp only
        rw [← periodic_stepDatum y, stepDatum_of_mem_Ico_pi_two_pi hy2]
        simp
    have hcont : ContinuousAt (fun y ↦ (stepDatum y : ℂ)) x :=
      continuousAt_const.congr hev.symm
    have hx2 : x + 2 * Real.pi ∈ Set.Ico Real.pi (2 * Real.pi) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hu_eq x, dirichletMidpoint_of_continuousAt hcont, ← periodic_stepDatum x,
      stepDatum_of_mem_Ico_pi_two_pi hx2]
    norm_num
  have hnot0 : ¬ ContinuousAt u 0 := by
    intro hcont0
    let a : ℕ → ℝ := fun n ↦ Real.pi / ((n : ℝ) + 2)
    let b : ℕ → ℝ := fun n ↦ -Real.pi / ((n : ℝ) + 2)
    have ha_lim : Tendsto a atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hb_lim : Tendsto b atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ha_val (n : ℕ) : u (a n) = 1 := hu_pos ⟨by dsimp [a]; positivity, by
      dsimp [a]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]⟩
    have hb_val (n : ℕ) : u (b n) = -1 := hu_neg ⟨by
      dsimp [b]
      rw [lt_div_iff₀ (by positivity)]
      nlinarith [Real.pi_pos], by
      dsimp [b]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by positivity)⟩
    have hu1 : u 0 = 1 := tendsto_nhds_unique (hcont0.tendsto.comp ha_lim)
      (tendsto_const_nhds.congr fun n ↦ (ha_val n).symm)
    have hu2 : u 0 = -1 := tendsto_nhds_unique (hcont0.tendsto.comp hb_lim)
      (tendsto_const_nhds.congr fun n ↦ (hb_val n).symm)
    have h12 : (1 : ℂ) = -1 := hu1.symm.trans hu2
    norm_num at h12
  exact ⟨hnot0, fun hc ↦ hnot0 hc.continuousAt, fun hcd ↦ hnot0 hcd.continuous.continuousAt⟩

end

end Papers.arxiv_2309_14890
