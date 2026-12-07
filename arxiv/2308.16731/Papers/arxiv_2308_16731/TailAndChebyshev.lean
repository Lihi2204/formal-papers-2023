module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierre-David Letourneau, Dalton Jones, Matthew Morse, M. Harper Langston, "An Efficient Framework
for Global Non-Convex Polynomial Optimization over the Hypercube", arXiv:2308.16731
(arXiv:2308.16731v2), https://arxiv.org/abs/2308.16731. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Probability.Moments.TruncatedIntervalMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2308_16731.Defs

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tail-Moment Truncation Lemma and Chebyshev Polynomial Moment Matrices

Formalization of the univariate tail-moment truncation bound, Curto–Fialkow flat moment
specialization, non-flat Hankel sharpness witness, and Hankel-plus-Toeplitz Chebyshev moment
matrices from Appendix B.2 of Letourneau, Jones, Morse, and Langston (`arXiv:2308.16731v2`):

1. **Tail-moment truncation lemma and non-flat Hankel sharpness**
   (`maxAbsPolyCoeff`, `abs_integral_poly_sub_setIntegral_Icc_le_sharp`,
   `abs_integral_poly_sub_setIntegral_Icc_le`,
   `exists_atomic_tail_truncation_of_isFlatMomentMatrix`,
   `hankelMatrix_nonflat_counterexample`):
   for any finite Borel measure `μ` on `ℝ` with `∫ x^(2 * L) dμ ≤ 1`, any polynomial `p` of degree
   at most `d < 2 * L`, and any `α > 0`, the tail integral outside `[-1 - α, 1 + α]` is bounded by
   `(max_{j ≤ d} |p_j|) / (α * (1 + α)^(2 * L - (d + 1)))` (hence also by `(d + 1)` times this
   quantity), specialized to Curto–Fialkow flat 1D moment matrices `momentMatrix L`, together with
   the explicit non-flat singular PSD Hankel witness `μ = (1, 0, 0, 0, 1)` at `L = 2` having no
   representing nonnegative Borel measure.
2. **Chebyshev polynomial basis moment matrices**
   (`chebyshevMomentMatrix`, `chebyshevMomentMatrix_integral_eq`,
   `chebyshevProduct_missing_half_counterexample`):
   the Hankel-plus-Toeplitz identity `[M_d^T(μ)]_{m,n} = (1 / 2) (μ_{m+n} + μ_{|m-n|})` from
   `T_m * T_n = (1 / 2) (T_{m+n} + T_{|m-n|})` (noting the omitted `1 / 2` factor in the displayed
   Chebyshev product identity of `\label{subsec:polybasis}`).

## Main declarations

* Tail-moment truncation & Curto–Fialkow specialization:
  - `Papers.«arxiv-2308.16731».maxAbsPolyCoeff`,
  - `Papers.«arxiv-2308.16731».maxAbsPolyCoeff_def`,
  - `Papers.«arxiv-2308.16731».abs_coeff_le_maxAbsPolyCoeff`,
  - `Papers.«arxiv-2308.16731».maxAbsPolyCoeff_nonneg`,
  - `Papers.«arxiv-2308.16731».abs_integral_poly_sub_setIntegral_Icc_le_sharp`,
  - `Papers.«arxiv-2308.16731».abs_integral_poly_sub_setIntegral_Icc_le`,
  - `Papers.«arxiv-2308.16731».exists_atomic_tail_truncation_of_isFlatMomentMatrix`,
  - `Papers.«arxiv-2308.16731».hankelMatrix_nonflat_counterexample`.
* Chebyshev polynomial moment matrices:
  - `Papers.«arxiv-2308.16731».chebyshevMomentMatrix`,
  - `Papers.«arxiv-2308.16731».chebyshevMomentMatrix_def`,
  - `Papers.«arxiv-2308.16731».chebyshevMomentMatrix_apply`,
  - `Papers.«arxiv-2308.16731».isSymm_chebyshevMomentMatrix`,
  - `Papers.«arxiv-2308.16731».chebyshevMomentMatrix_integral_eq`,
  - `Papers.«arxiv-2308.16731».chebyshevProduct_missing_half_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2308.16731v2`):
  - `\label{sec:algdetails}` (unnumbered Lemma under *Constraint simplification*):
    `abs_integral_poly_sub_setIntegral_Icc_le_sharp`, `abs_integral_poly_sub_setIntegral_Icc_le`,
    `exists_atomic_tail_truncation_of_isFlatMomentMatrix`, `hankelMatrix_nonflat_counterexample`.
  - `\label{subsec:polybasis}`:
    `chebyshevMomentMatrix`, `chebyshevMomentMatrix_integral_eq`,
    `chebyshevProduct_missing_half_counterexample`.

## Formalization Notes

* In `\label{sec:algdetails}` (unnumbered Lemma under *Constraint simplification*), `p ∈ P_{D,d}`
  denotes a univariate polynomial (`p ∈ P_{1,d}`), and singular non-flat positive semidefinite
  Hankel matrices `M_L(μ) ⪰ 0` (`MeasureTheory.truncMomentMatrix L μ 1` / `momentMatrixOneD L`) need
  not admit a representing Borel measure (`μ = (1, 0, 0, 0, 1)` for `L = 2`, formalized in
  `hankelMatrix_nonflat_counterexample`); whenever a representing finite Borel measure exists (e.g.
  under `IsFlatMomentMatrix L 1`), the tail bound holds even without the prefactor `d + 1`
  (`abs_integral_poly_sub_setIntegral_Icc_le_sharp`).
* In `\label{subsec:polybasis}`, the displayed Chebyshev product identity omits the prefactor
  `1 / 2` (`chebyshevProduct_missing_half_counterexample`).
-/

public section

open Matrix MeasureTheory Polynomial.Chebyshev Optimization.SumOfSquares
open scoped Polynomial

namespace Papers.arxiv_2308_16731

/-! ### Section 1: Tail-Moment Truncation Lemma & Non-Flat Hankel Sharpness -/

section TailMomentTruncation

/-- Maximum absolute coefficient `max_{0 ≤ j ≤ d} |p.coeff j|` of a polynomial up to degree `d`. -/
noncomputable def maxAbsPolyCoeff (d : ℕ) (p : ℝ[X]) : ℝ :=
  (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
    fun j ↦ |p.coeff j|

theorem maxAbsPolyCoeff_def (d : ℕ) (p : ℝ[X]) :
    maxAbsPolyCoeff d p =
      (Finset.range (d + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ d)⟩
        fun j ↦ |p.coeff j| := by
  rfl

/-- Every coefficient `p.coeff j` with `j ≤ d` has absolute value at most `maxAbsPolyCoeff d p`. -/
theorem abs_coeff_le_maxAbsPolyCoeff {d j : ℕ} (hj : j ≤ d) (p : ℝ[X]) :
    |p.coeff j| ≤ maxAbsPolyCoeff d p := by
  rw [maxAbsPolyCoeff_def]
  exact Finset.le_sup' (fun k ↦ |p.coeff k|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- `maxAbsPolyCoeff d p` is nonnegative for every `d` and `p`. -/
theorem maxAbsPolyCoeff_nonneg (d : ℕ) (p : ℝ[X]) :
    0 ≤ maxAbsPolyCoeff d p :=
  (abs_nonneg (p.coeff 0)).trans (abs_coeff_le_maxAbsPolyCoeff (Nat.zero_le d) p)

private lemma even_pow_nonneg (L : ℕ) (x : ℝ) : 0 ≤ x ^ (2 * L) := by
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg x) L

private lemma poly_eval_eq_sum_range_of_natDegree_le {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (x : ℝ) :
    p.eval x = ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]

private lemma integrable_pow_of_integrable_even_pow (L : ℕ)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ (2 * L)) μ) {j : ℕ} (hj : j ≤ 2 * L) :
    Integrable (fun x : ℝ ↦ x ^ j) μ := by
  refine Integrable.mono' (hint.add (integrable_const (1 : ℝ)))
    (continuous_pow j).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
  have hnn : 0 ≤ x ^ (2 * L) := even_pow_nonneg L x
  by_cases hx : |x| ≤ 1
  · have hle1 : |x| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
    linarith
  · push Not at hx
    have hge : |x| ^ j ≤ |x| ^ (2 * L) := pow_le_pow_right₀ hx.le hj
    have heven : |x| ^ (2 * L) = x ^ (2 * L) := by
      rw [← abs_pow, abs_of_nonneg hnn]
    linarith

private lemma integrable_finset_sum_real {α : Type*} {ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {μ : Measure α}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_poly_of_integrable_even_pow {d L : ℕ} (hdL : d < 2 * L)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ (2 * L)) μ) {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    Integrable (fun x : ℝ ↦ p.eval x) μ := by
  have hfun : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (d + 1), p.coeff j * x ^ j := by
    ext x; exact poly_eval_eq_sum_range_of_natDegree_le hp x
  rw [hfun]
  refine integrable_finset_sum_real _ fun j hj ↦ ?_
  have hjd : j ≤ 2 * L := by
    have := Finset.mem_range.mp hj
    omega
  exact (integrable_pow_of_integrable_even_pow L μ hint hjd).const_mul (p.coeff j)

private lemma sum_geometric_bound {d L : ℕ} (hdL : d < 2 * L) {α : ℝ} (hα : 0 < α) :
    ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (1 + α) ^ (2 * L - j) ≤
      1 / (α * (1 + α) ^ (2 * L - (d + 1))) := by
  have h1α_pos : 0 < 1 + α := by linarith
  have h1α_ne : 1 + α ≠ 0 := h1α_pos.ne'
  have hrew :
      ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (1 + α) ^ (2 * L - j) =
        (1 / (1 + α) ^ (2 * L)) * ∑ j ∈ Finset.range (d + 1), (1 + α) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 * L := by
      have := Finset.mem_range.mp hj
      omega
    have hpow : (1 + α) ^ (2 * L) = (1 + α) ^ (2 * L - j) * (1 + α) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj_le]
    rw [hpow]
    field_simp [h1α_ne]
  have hgeom : (∑ j ∈ Finset.range (d + 1), (1 + α) ^ j) * α = (1 + α) ^ (d + 1) - 1 := by
    have h := geom_sum_mul (1 + α) (d + 1)
    linarith
  have hsum_le : ∑ j ∈ Finset.range (d + 1), (1 + α) ^ j ≤ (1 + α) ^ (d + 1) / α := by
    rw [le_div_iff₀ hα]
    linarith
  calc ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (1 + α) ^ (2 * L - j)
      = (1 / (1 + α) ^ (2 * L)) * ∑ j ∈ Finset.range (d + 1), (1 + α) ^ j := hrew
    _ ≤ (1 / (1 + α) ^ (2 * L)) * ((1 + α) ^ (d + 1) / α) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 / (α * (1 + α) ^ (2 * L - (d + 1))) := by
        have hpow : (1 + α) ^ (2 * L) = (1 + α) ^ (2 * L - (d + 1)) * (1 + α) ^ (d + 1) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega : d + 1 ≤ 2 * L)]
        rw [hpow]
        field_simp [hα.ne', h1α_ne]

/-- **Sharp Tail-Moment Truncation Lemma**: for any finite Borel measure `μ` on `ℝ` with
`∫ x^(2 * L) dμ ≤ 1`, any polynomial `p` with `p.natDegree ≤ d < 2 * L`, and any `α > 0`,
`|∫ p(x) dμ - ∫_{[-1 - α, 1 + α]} p(x) dμ| ≤`
`maxAbsPolyCoeff d p / (α * (1 + α)^(2 * L - (d + 1)))`. -/
theorem abs_integral_poly_sub_setIntegral_Icc_le_sharp {d L : ℕ} (hdL : d < 2 * L)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ (2 * L)) μ)
    (hmom : ∫ x : ℝ, x ^ (2 * L) ∂μ ≤ 1)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) {α : ℝ} (hα : 0 < α) :
    |(∫ x : ℝ, p.eval x ∂μ) - ∫ x in Set.Icc (-1 - α) (1 + α), p.eval x ∂μ| ≤
      maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) := by
  have h1α_pos : 0 < 1 + α := by linarith
  let S : Set ℝ := Set.Icc (-1 - α) (1 + α)
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hp_int : Integrable (fun x : ℝ ↦ p.eval x) μ :=
    integrable_poly_of_integrable_even_pow hdL μ hint hp
  have hdiff_eq :
      (∫ x : ℝ, p.eval x ∂μ) - ∫ x in S, p.eval x ∂μ = ∫ x in Sᶜ, p.eval x ∂μ := by
    linarith [integral_add_compl hS_meas hp_int]
  rw [hdiff_eq]
  let Csum : ℝ := ∑ j ∈ Finset.range (d + 1), |p.coeff j| * (1 / (1 + α) ^ (2 * L - j))
  have hCsum_nn : 0 ≤ Csum :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (by positivity)
  have hpointwise : ∀ x ∈ Sᶜ, ‖p.eval x‖ ≤ Csum * x ^ (2 * L) := by
    intro x hx
    have hx_gt : 1 + α < |x| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or] at hx
      rcases hx with h1 | h2
      · push Not at h1
        rw [abs_of_neg (by linarith)]
        linarith
      · push Not at h2
        rw [abs_of_pos (by linarith)]
        exact h2
    have hx2L_eq : |x| ^ (2 * L) = x ^ (2 * L) := by
      rw [← abs_pow, abs_of_nonneg (even_pow_nonneg L x)]
    rw [Real.norm_eq_abs, poly_eval_eq_sum_range_of_natDegree_le hp x, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_le : j ≤ 2 * L := by
      have := Finset.mem_range.mp hj
      omega
    rw [abs_mul, abs_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (p.coeff j))
    rw [one_div_mul_eq_div, le_div_iff₀ (pow_pos h1α_pos (2 * L - j)), ← hx2L_eq]
    calc |x| ^ j * (1 + α) ^ (2 * L - j)
        ≤ |x| ^ j * |x| ^ (2 * L - j) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1α_pos.le hx_gt.le _) (by positivity)
      _ = |x| ^ (2 * L) := by rw [← pow_add, Nat.add_sub_of_le hj_le]
  have hnorm_int :
      ‖∫ x in Sᶜ, p.eval x ∂μ‖ ≤ Csum * ∫ x in Sᶜ, x ^ (2 * L) ∂μ := by
    have hle1 : ‖∫ x in Sᶜ, p.eval x ∂μ‖ ≤ ∫ x in Sᶜ, ‖p.eval x‖ ∂μ :=
      norm_integral_le_integral_norm _
    have hle2 : ∫ x in Sᶜ, ‖p.eval x‖ ∂μ ≤ ∫ x in Sᶜ, Csum * x ^ (2 * L) ∂μ :=
      integral_mono_ae hp_int.integrableOn.norm (hint.integrableOn.const_mul Csum)
        ((ae_restrict_iff' hS_meas.compl).mpr (Filter.Eventually.of_forall hpointwise))
    rw [integral_const_mul] at hle2
    exact hle1.trans hle2
  have hSc_le_all : ∫ x in Sᶜ, x ^ (2 * L) ∂μ ≤ ∫ x : ℝ, x ^ (2 * L) ∂μ := by
    have hsplit := integral_add_compl hS_meas hint
    have hS_nn : 0 ≤ ∫ x in S, x ^ (2 * L) ∂μ :=
      setIntegral_nonneg hS_meas fun x _ ↦ even_pow_nonneg L x
    linarith
  have hSc_le_one : ∫ x in Sᶜ, x ^ (2 * L) ∂μ ≤ 1 := hSc_le_all.trans hmom
  have hCsum_le :
      Csum ≤ maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) := by
    calc Csum
        ≤ ∑ j ∈ Finset.range (d + 1),
            maxAbsPolyCoeff d p * (1 / (1 + α) ^ (2 * L - j)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_right (abs_coeff_le_maxAbsPolyCoeff hjd p) (by positivity)
      _ = maxAbsPolyCoeff d p *
            ∑ j ∈ Finset.range (d + 1), (1 : ℝ) / (1 + α) ^ (2 * L - j) := by
          rw [← Finset.mul_sum]
      _ ≤ maxAbsPolyCoeff d p * (1 / (α * (1 + α) ^ (2 * L - (d + 1)))) :=
          mul_le_mul_of_nonneg_left (sum_geometric_bound hdL hα) (maxAbsPolyCoeff_nonneg d p)
      _ = maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) := by ring
  rw [← Real.norm_eq_abs]
  calc ‖∫ x in Sᶜ, p.eval x ∂μ‖
      ≤ Csum * ∫ x in Sᶜ, x ^ (2 * L) ∂μ := hnorm_int
    _ ≤ Csum * 1 := mul_le_mul_of_nonneg_left hSc_le_one hCsum_nn
    _ = Csum := mul_one Csum
    _ ≤ maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) := hCsum_le

/-- **Scaled Tail-Moment Truncation Lemma**: under the same hypotheses as
`abs_integral_poly_sub_setIntegral_Icc_le_sharp`, the weaker `(d + 1)`-scaled upper bound also
holds. -/
theorem abs_integral_poly_sub_setIntegral_Icc_le {d L : ℕ} (hdL : d < 2 * L)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hint : Integrable (fun x : ℝ ↦ x ^ (2 * L)) μ)
    (hmom : ∫ x : ℝ, x ^ (2 * L) ∂μ ≤ 1)
    {p : ℝ[X]} (hp : p.natDegree ≤ d) {α : ℝ} (hα : 0 < α) :
    |(∫ x : ℝ, p.eval x ∂μ) - ∫ x in Set.Icc (-1 - α) (1 + α), p.eval x ∂μ| ≤
      ((d : ℝ) + 1) * (maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1)))) := by
  refine (abs_integral_poly_sub_setIntegral_Icc_le_sharp hdL μ hint hmom hp hα).trans ?_
  have h1α_pos : 0 < 1 + α := by linarith
  have hnn : 0 ≤ maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) :=
    div_nonneg (maxAbsPolyCoeff_nonneg d p)
      (mul_nonneg hα.le (pow_nonneg h1α_pos.le _))
  have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  nlinarith

private noncomputable def weightedDiracSum {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (pts : ι → ℝ) : Measure ℝ :=
  s.sum fun i ↦ ENNReal.ofReal (w i) • Measure.dirac (pts i)

private lemma weightedDiracSum_Props {ι : Type*} (s : Finset ι) (w : ι → ℝ) (pts : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    IsFiniteMeasure (weightedDiracSum s w pts) ∧
      ∀ f : ℝ → ℝ, Integrable f (weightedDiracSum s w pts) ∧
        ∫ x : ℝ, f x ∂(weightedDiracSum s w pts) = ∑ i ∈ s, w i * f (pts i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [weightedDiracSum, Finset.sum_empty]
    exact ⟨by infer_instance, fun f ↦ ⟨integrable_zero_measure, by simp⟩⟩
  | insert a s ha ih =>
    obtain ⟨hfin_s, hint_s⟩ := ih fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hsum_eq : weightedDiracSum (insert a s) w pts =
        ENNReal.ofReal (w a) • Measure.dirac (pts a) + weightedDiracSum s w pts := by
      simp [weightedDiracSum, Finset.sum_insert ha]
    rw [hsum_eq]
    have hfin_a : IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac (pts a)) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have hfin_add :
        IsFiniteMeasure (ENNReal.ofReal (w a) • Measure.dirac (pts a) +
          weightedDiracSum s w pts) := by
      infer_instance
    refine ⟨hfin_add, fun f ↦ ?_⟩
    have hint_a : Integrable f (ENNReal.ofReal (w a) • Measure.dirac (pts a)) :=
      (integrable_dirac (a := pts a) (f := f) (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    refine ⟨hint_a.add_measure (hint_s f).1, ?_⟩
    rw [integral_add_measure hint_a (hint_s f).1, integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a s)), smul_eq_mul, (hint_s f).2,
      Finset.sum_insert ha]

/-- **Curto–Fialkow Flat Moment Specialization of the Tail-Moment Truncation Lemma**: if a 1D
Riesz functional `Λ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ` satisfies `(momentMatrix L Λ).PosSemidef`,
`IsFlatMomentMatrix L 1 Λ`, and `|Λ (X 0 ^ k)| ≤ 1` for all `k ≤ 2 * L`, then `Λ` admits a finite
atomic Borel measure `μ` on `ℝ` representing all moments up to `2 * L` and satisfying the tail
truncation bound for every polynomial `p` of degree `≤ d < 2 * L` and every `α > 0`. -/
theorem exists_atomic_tail_truncation_of_isFlatMomentMatrix {d L : ℕ} (hdL : d < 2 * L)
    {Λ : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ}
    (hPSD : (momentMatrix L Λ).PosSemidef)
    (hflat : IsFlatMomentMatrix L 1 Λ)
    (hbdd : ∀ k ≤ 2 * L, |Λ ((MvPolynomial.X 0) ^ k)| ≤ 1) :
    ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ),
      (∀ k ≤ 2 * L, ∫ x : ℝ, x ^ k ∂μ = Λ ((MvPolynomial.X 0) ^ k)) ∧
      ∀ (p : ℝ[X]), p.natDegree ≤ d → ∀ {α : ℝ}, 0 < α →
        (∑ j ∈ Finset.range (d + 1), p.coeff j * Λ ((MvPolynomial.X 0) ^ j)) =
          ∫ x : ℝ, p.eval x ∂μ ∧
        |(∑ j ∈ Finset.range (d + 1), p.coeff j * Λ ((MvPolynomial.X 0) ^ j)) -
            ∫ x in Set.Icc (-1 - α) (1 + α), p.eval x ∂μ| ≤
          maxAbsPolyCoeff d p / (α * (1 + α) ^ (2 * L - (d + 1))) := by
  obtain ⟨pts, w, _, _, hw_pos, _, _, hrep, _, _⟩ :=
    exists_atomic_rep_of_isFlatMomentMatrix hPSD hflat
  let r := (momentMatrix L Λ).rank
  let μ : Measure ℝ := weightedDiracSum (Finset.univ : Finset (Fin r)) w (fun i ↦ pts i 0)
  obtain ⟨hfin, hint_all⟩ := weightedDiracSum_Props (Finset.univ : Finset (Fin r)) w
    (fun i ↦ pts i 0) (fun i _ ↦ (hw_pos i).le)
  have hmom_eq : ∀ k ≤ 2 * L, ∫ x : ℝ, x ^ k ∂μ = Λ ((MvPolynomial.X 0) ^ k) := by
    intro k hk
    rw [(hint_all (fun x ↦ x ^ k)).2]
    have hdeg :
        ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ k).totalDegree ≤ 2 * L := by
      refine (MvPolynomial.totalDegree_pow _ k).trans ?_
      have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by
        simp [MvPolynomial.X]
      exact (Nat.mul_le_mul_left k hX).trans (by simpa using hk)
    rw [hrep _ hdeg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  refine ⟨μ, hfin, hmom_eq, fun p hp α hα ↦ ?_⟩
  have hpoly_int :
      ∑ j ∈ Finset.range (d + 1), p.coeff j * Λ ((MvPolynomial.X 0) ^ j) =
        ∫ x : ℝ, p.eval x ∂μ := by
    rw [(hint_all (fun x ↦ p.eval x)).2]
    calc ∑ j ∈ Finset.range (d + 1), p.coeff j * Λ ((MvPolynomial.X 0) ^ j)
        = ∑ j ∈ Finset.range (d + 1), p.coeff j * ∑ i : Fin r, w i * (pts i 0) ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ 2 * L := by
            have := Finset.mem_range.mp hj
            omega
          rw [← hmom_eq j hj_le, (hint_all (fun x ↦ x ^ j)).2]
      _ = ∑ i : Fin r, w i * ∑ j ∈ Finset.range (d + 1), p.coeff j * (pts i 0) ^ j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : Fin r, w i * p.eval (pts i 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [poly_eval_eq_sum_range_of_natDegree_le hp (pts i 0)]
  refine ⟨hpoly_int, ?_⟩
  rw [hpoly_int]
  have hint2L : Integrable (fun x : ℝ ↦ x ^ (2 * L)) μ := (hint_all _).1
  have hmom2L : ∫ x : ℝ, x ^ (2 * L) ∂μ ≤ 1 := by
    rw [hmom_eq (2 * L) le_rfl]
    exact (abs_le.mp (hbdd (2 * L) le_rfl)).2
  exact @abs_integral_poly_sub_setIntegral_Icc_le_sharp d L hdL μ hfin hint2L hmom2L p hp α hα

/-- **Non-flat PSD Hankel counterexample (`L = 2`)**: the 1D sequence `μ = (1, 0, 0, 0, 1)`
satisfies `(MeasureTheory.truncMomentMatrix 2 μ 1).PosSemidef`,
`(momentMatrixOneD 2 (fun k ↦ μ k.1)).PosSemidef`, and `|μ k| ≤ 1` for all `k ≤ 4`, yet no Borel
measure `ν` on `ℝ` (with integrable `x ^ 2` and `x ^ 4`) can satisfy `∫ x ^ k dν = μ k` for all
`k ≤ 4`. This witnesses why flatness or a representing-measure hypothesis is needed in the
truncated Gaussian-quadrature step of the tail-truncation lemma. -/
theorem hankelMatrix_nonflat_counterexample :
    let μ : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 4 then 1 else 0
    (MeasureTheory.truncMomentMatrix 2 μ 1).PosSemidef ∧
      (momentMatrixOneD 2 (fun k ↦ μ k.1)).PosSemidef ∧
      (∀ k ≤ 4, |μ k| ≤ 1) ∧
      ¬ ∃ (ν : Measure ℝ),
        Integrable (fun x : ℝ ↦ x ^ 2) ν ∧
        Integrable (fun x : ℝ ↦ x ^ 4) ν ∧
        (∀ k ≤ 4, ∫ x : ℝ, x ^ k ∂ν = μ k) := by
  intro μ
  have hmat_psd : (momentMatrixOneD 2 (fun k ↦ μ k.1)).PosSemidef := by
    have hH : (momentMatrixOneD 2 (fun k ↦ μ k.1)).IsHermitian :=
      isHermitian_momentMatrixOneD 2 (fun k ↦ μ k.1)
    refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
    change 0 ≤ ∑ i : Fin 3, v i * ∑ j : Fin 3, momentMatrixOneD 2 (fun k ↦ μ k.1) i j * v j
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, momentMatrixOneD_apply, Fin.isValue, μ]
    norm_num
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 2)]
  have htrunc_eq :
      MeasureTheory.truncMomentMatrix 2 μ 1 = momentMatrixOneD 2 (fun k ↦ μ k.1) := by
    ext i j
    rw [MeasureTheory.truncMomentMatrix_apply, momentMatrixOneD_apply]
    simp
  refine ⟨htrunc_eq ▸ hmat_psd, hmat_psd, ?_, ?_⟩
  · intro k _
    simp only [μ]
    split_ifs <;> norm_num
  · rintro ⟨ν, hint2, _, hmom⟩
    have h2 : ∫ x : ℝ, x ^ 2 ∂ν = 0 := by simpa [μ] using hmom 2 (by omega)
    have h4 : ∫ x : ℝ, x ^ 4 ∂ν = 1 := by simpa [μ] using hmom 4 (by omega)
    have hae2 : (fun x : ℝ ↦ x ^ 2) =ᶠ[ae ν] (fun _ ↦ (0 : ℝ)) :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg x)
        hint2).mp h2
    have hae4 : (fun x : ℝ ↦ x ^ 4) =ᶠ[ae ν] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hae2] with x hx
      change x ^ 2 = 0 at hx
      calc x ^ 4 = (x ^ 2) ^ 2 := by ring
        _ = 0 := by rw [hx]; norm_num
    have h4_zero : ∫ x : ℝ, x ^ 4 ∂ν = 0 := by
      rw [integral_congr_ae hae4, integral_zero]
    linarith

end TailMomentTruncation

/-! ### Section 2: Chebyshev Polynomial Basis Moment Matrices -/

section ChebyshevMoments

/-- Univariate Chebyshev-basis moment matrix `[M_d^T(μ)]_{m,n} = (1 / 2) (μ_{m+n} + μ_{|m-n|})`. -/
noncomputable def chebyshevMomentMatrix (d : ℕ) (μ : ℕ → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun m n ↦ (1 / 2 : ℝ) * (μ (m.val + n.val) + μ (Int.natAbs ((m.val : ℤ) - n.val)))

theorem chebyshevMomentMatrix_def (d : ℕ) (μ : ℕ → ℝ) :
    chebyshevMomentMatrix d μ =
      Matrix.of fun m n ↦
        (1 / 2 : ℝ) * (μ (m.val + n.val) + μ (Int.natAbs ((m.val : ℤ) - n.val))) := by
  rfl

@[simp, grind =]
theorem chebyshevMomentMatrix_apply (d : ℕ) (μ : ℕ → ℝ) (m n : Fin (d + 1)) :
    chebyshevMomentMatrix d μ m n =
      (1 / 2 : ℝ) * (μ (m.val + n.val) + μ (Int.natAbs ((m.val : ℤ) - n.val))) := by
  rfl

/-- Symmetry of the Hankel-plus-Toeplitz Chebyshev moment matrix `chebyshevMomentMatrix d μ`. -/
theorem isSymm_chebyshevMomentMatrix (d : ℕ) (μ : ℕ → ℝ) :
    (chebyshevMomentMatrix d μ).IsSymm := by
  ext m n
  simp only [transpose_apply, chebyshevMomentMatrix_apply, Nat.add_comm]
  have habs : Int.natAbs ((n.val : ℤ) - m.val) = Int.natAbs ((m.val : ℤ) - n.val) := by
    rw [← Int.natAbs_neg, neg_sub]
  rw [habs]

/-- **Integral identity for the Chebyshev moment matrix**: for any measure `ν` on `ℝ` under which
all Chebyshev polynomials up to degree `2 * d` are integrable, with 1D Chebyshev moments
`μ k = ∫ T_k(x) dν(x)`, the `(m, n)` entry `∫ T_m(x) T_n(x) dν(x)` equals
`chebyshevMomentMatrix d μ m n = (1 / 2) * (μ (m + n) + μ |m - n|)`. -/
theorem chebyshevMomentMatrix_integral_eq (d : ℕ) (ν : Measure ℝ)
    (hint : ∀ k ≤ 2 * d, Integrable (fun x : ℝ ↦ (T ℝ k).eval x) ν)
    (m n : Fin (d + 1)) :
    (∫ x : ℝ, (T ℝ m.val).eval x * (T ℝ n.val).eval x ∂ν) =
      chebyshevMomentMatrix d (fun k ↦ ∫ x : ℝ, (T ℝ k).eval x ∂ν) m n := by
  have hsum_le : m.val + n.val ≤ 2 * d := by omega
  have hdiff_le : Int.natAbs ((m.val : ℤ) - n.val) ≤ 2 * d := by omega
  have hpt : (fun x : ℝ ↦ (T ℝ m.val).eval x * (T ℝ n.val).eval x) =
      fun x : ℝ ↦ (1 / 2 : ℝ) *
        ((T ℝ ((m.val + n.val : ℕ) : ℤ)).eval x +
          (T ℝ (Int.natAbs ((m.val : ℤ) - n.val))).eval x) := by
    ext x
    simpa only [Nat.cast_add] using eval_T_mul_eval_T_nat_real m.val n.val x
  rw [hpt, integral_const_mul, integral_add (hint _ hsum_le) (hint _ hdiff_le),
    chebyshevMomentMatrix_apply]

/-- Concrete witness at `m = n = 1` and `x = 1` confirming that the factor `1 / 2` in
`T_m(x) * T_n(x) = (1 / 2) * (T_{m+n}(x) + T_{|m-n|}(x))` is essential: omitting `1 / 2` gives `2`
whereas `T_1(1) * T_1(1) = 1`. -/
theorem chebyshevProduct_missing_half_counterexample :
    (T ℝ 1).eval (1 : ℝ) * (T ℝ 1).eval (1 : ℝ) ≠
      (T ℝ (1 + 1)).eval (1 : ℝ) + (T ℝ (Int.natAbs ((1 : ℤ) - 1))).eval (1 : ℝ) := by
  change (T ℝ 1).eval 1 * (T ℝ 1).eval 1 ≠ (T ℝ 2).eval 1 + (T ℝ 0).eval 1
  rw [T_one, T_two, T_zero]
  norm_num

end ChebyshevMoments

end Papers.arxiv_2308_16731
