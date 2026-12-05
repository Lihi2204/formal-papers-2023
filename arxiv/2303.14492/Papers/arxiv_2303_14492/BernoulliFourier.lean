module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14492.FourierSeries

import PaperLib.NumberTheory.BernoulliPolynomial.LerchFourier
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2303_14492.LogSinFourier

/-!
# Trigonometric Fourier Expansions of $B_n$ and $\overline{B}_n$

This module formalizes the trigonometric Fourier series of the Bernoulli polynomials $B_n$ and
the conjugate Bernoulli functions $\overline{B}_n$, their pointwise partial-sum convergence on
$[0, 1)$ ($n \ge 2$) and $(0, 1)$ ($n = 1$), their $L^1([0, 1])$ Fourier coefficients, and the
exact linear-combination bridge between $\lambda B_n + \mu \overline{B}_n$ and
$\alpha \sum k^{-n}\cos(2\pi k x) + \beta \sum k^{-n}\sin(2\pi k x)$ used in Corollary
`\ref{coll2}` of `arXiv:2303.14492v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.conjugateBernoulliPartialSum`,
  `Papers.arxiv_2303_14492.conjugateBernoulliFun`: symmetric trigonometric partial sums and
  conjugate Bernoulli function $\overline{B}_n(x)$.
- `Papers.arxiv_2303_14492.tendsto_bernoulliTrigPartialSum`,
  `Papers.arxiv_2303_14492.bernoulliFun_eq_trigSeries`: trigonometric Fourier expansion of
  $B_n(x)$ on $[0, 1)$ ($n \ge 2$) and $(0, 1)$ ($n = 1$).
- `Papers.arxiv_2303_14492.tendsto_conjugateBernoulliPartialSum`,
  `Papers.arxiv_2303_14492.conjugateBernoulliFun_eq_tsum`,
  `Papers.arxiv_2303_14492.conjugateBernoulliFun_one_eq_neg_log_div_pi`: Fourier expansion
  and $n = 1$ evaluation of $\overline{B}_n(x)$.
- `Papers.arxiv_2303_14492.bernoulliFun_fourier_coeffs`,
  `Papers.arxiv_2303_14492.conjugateBernoulliFun_fourier_coeffs`: $L^1([0, 1])$ integrability
  and exact Fourier coefficients of $B_n$ and $\overline{B}_n$.
- `Papers.arxiv_2303_14492.bernoulli_comb_partialSum_eq`,
  `Papers.arxiv_2303_14492.tendsto_bernoulli_comb_partialSum`,
  `Papers.arxiv_2303_14492.fourier_coeffs_of_eq_bernoulli_comb`: exact correspondence between
  $(\alpha, \beta)$ cosine/sine series and $(\lambda, \mu)$ combinations of $B_n, \overline{B}_n$.

## Source correspondence

- Equation `\eqref{eq18}` (`main.tex:109-112`): `tendsto_bernoulliTrigPartialSum`,
  `bernoulliFun_eq_trigSeries`, `bernoulliFun_fourier_coeffs`.
- Equation `\eqref{eq19}` (`main.tex:113-116`): `conjugateBernoulliPartialSum`,
  `conjugateBernoulliFun`, `tendsto_conjugateBernoulliPartialSum`,
  `conjugateBernoulliFun_eq_tsum`, `conjugateBernoulliFun_one_eq_neg_log_div_pi`,
  `conjugateBernoulliFun_fourier_coeffs`.
- Trigonometric bridge for Corollary `\ref{coll2}` (`main.tex:506-531`):
  `bernoulli_comb_partialSum_eq`, `tendsto_bernoulli_comb_partialSum`,
  `fourier_coeffs_of_eq_bernoulli_comb`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2303_14492

/-- Symmetric partial sum of the conjugate Bernoulli series `\eqref{eq19}` (`main.tex:114`). -/
def conjugateBernoulliPartialSum (n N : ℕ) (x : ℝ) : ℝ :=
  (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
    ∑ k ∈ Finset.Icc 1 N,
      Real.sin (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n

theorem conjugateBernoulliPartialSum_def (n N : ℕ) :
    conjugateBernoulliPartialSum n N = fun x ↦
      (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        ∑ k ∈ Finset.Icc 1 N,
          Real.sin (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n := by
  rfl

@[simp]
theorem conjugateBernoulliPartialSum_apply (n N : ℕ) (x : ℝ) :
    conjugateBernoulliPartialSum n N x =
      (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        ∑ k ∈ Finset.Icc 1 N,
          Real.sin (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n := by
  rfl

/-- The conjugate Bernoulli function $\overline{B}_n(x)$ (`\eqref{eq19}`, `main.tex:114`),
defined as the limit of its symmetric trigonometric partial sums so that it agrees with the
absolutely convergent `tsum` for $n \ge 2$ and with $-\log(2\lvert\sin(\pi x)\rvert)/\pi$ on
$\mathbb{R} \setminus \mathbb{Z}$ for $n = 1$. -/
def conjugateBernoulliFun (n : ℕ) (x : ℝ) : ℝ :=
  limUnder Filter.atTop (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x)

theorem conjugateBernoulliFun_def (n : ℕ) :
    conjugateBernoulliFun n = fun x ↦
      limUnder Filter.atTop (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x) := by
  rfl

theorem conjugateBernoulliFun_apply (n : ℕ) (x : ℝ) :
    conjugateBernoulliFun n x =
      limUnder Filter.atTop (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x) := by
  rfl

private lemma cos_sub_two_mul_nat_pi_div_two (m : ℕ) (θ : ℝ) :
    Real.cos (θ - ((2 * m : ℕ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ m * Real.cos θ := by
  have h : θ - ((2 * m : ℕ) : ℝ) * Real.pi / 2 = θ - (m : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.cos_sub_nat_mul_pi]

private lemma cos_sub_two_mul_nat_add_one_pi_div_two (m : ℕ) (θ : ℝ) :
    Real.cos (θ - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2) = (-1 : ℝ) ^ m * Real.sin θ := by
  have h : θ - ((2 * m + 1 : ℕ) : ℝ) * Real.pi / 2 = (θ - (m : ℝ) * Real.pi) - Real.pi / 2 := by
    push_cast; ring
  rw [h, Real.cos_sub_pi_div_two, Real.sin_sub_nat_mul_pi]

private lemma summable_sin_shift_div_nat_pow {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    Summable (fun k : ℕ ↦
      Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
        ((k + 1 : ℕ) : ℝ) ^ n) := by
  have hinv : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ n) :=
    ((Real.summable_one_div_nat_pow (p := n)).mpr (by omega)).comp_injective
      (fun _ _ h ↦ by omega)
  refine Summable.of_norm_bounded hinv fun k ↦ ?_
  have hden : |((k + 1 : ℕ) : ℝ) ^ n| = ((k + 1 : ℕ) : ℝ) ^ n :=
    abs_of_pos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) n)
  rw [Real.norm_eq_abs, abs_div, hden]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg (Nat.cast_nonneg _) n)

private lemma tendsto_conjugateBernoulliPartialSum_one {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ conjugateBernoulliPartialSum 1 N x)
      Filter.atTop (nhds (-Real.log (2 * |Real.sin (Real.pi * x)|) / Real.pi)) := by
  have hlog := (logTwoAbsSin_fourier_series hx).const_mul (-1 / Real.pi)
  have htarget : (-1 / Real.pi) * Real.log (2 * |Real.sin (Real.pi * x)|) =
      -Real.log (2 * |Real.sin (Real.pi * x)|) / Real.pi := by ring
  rw [htarget] at hlog
  refine hlog.congr fun N ↦ ?_
  rw [conjugateBernoulliPartialSum_apply]
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul]
  rw [mul_neg, ← neg_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.sin_sub_pi_div_two]
  field_simp [Real.pi_ne_zero]

/-- Convergence of the symmetric trigonometric partial sums of the Bernoulli polynomial $B_n(x)$
(`\eqref{eq18}`, `main.tex:109-112`) for $x \in [0, 1)$ when $n \ge 2$ and for $x \in (0, 1)$
when $n = 1$. -/
theorem tendsto_bernoulliTrigPartialSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : if n = 1 then x ∈ Set.Ioo (0 : ℝ) 1 else x ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        ∑ k ∈ Finset.Icc 1 N,
          Real.cos (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n)
      Filter.atTop (nhds (bernoulliFun n x)) := by
  by_cases hn1 : n = 1
  · subst hn1
    simp only [↓reduceIte] at hx
    have hfract_ne : Int.fract x ≠ 0 := by
      rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩]; exact hx.1.ne'
    have hlerch := (Complex.reCLM.continuous.tendsto _).comp
      (Bernoulli.tendsto_lerchFourierSymmSum_of_fract_ne_zero hfract_ne)
    rw [Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩] at hlerch
    refine hlerch.congr fun N ↦ ?_
    rw [Function.comp_apply, Bernoulli.lerchFourierSymmSum_eq_sin_sum]
    simp only [Complex.reCLM_apply, Complex.ofReal_re, Nat.factorial_one, Nat.cast_one, pow_one,
      one_mul]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.cos_sub_pi_div_two]
    field_simp [Real.pi_ne_zero]
  · simp only [hn1, ↓reduceIte] at hx
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hbern_cancel : ∀ d m : ℕ,
        ((-2 * (d.factorial : ℝ) / (2 * Real.pi) ^ d) * (-1 : ℝ) ^ m) *
          ((-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ d / (2 * (d.factorial : ℝ)) *
            bernoulliFun d x) = bernoulliFun d x := by
      intro d m
      have hpi_ne : (2 * Real.pi) ^ d ≠ 0 :=
        pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      have hfac_ne : (d.factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1) = -1 := by
        rw [← pow_add, show m + (m + 1) = 2 * m + 1 by ring, pow_add, pow_mul]
        norm_num
      calc ((-2 * (d.factorial : ℝ) / (2 * Real.pi) ^ d) * (-1 : ℝ) ^ m) *
            ((-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ d / (2 * (d.factorial : ℝ)) *
              bernoulliFun d x)
        _ = -((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1)) *
              ((d.factorial : ℝ) / (d.factorial : ℝ)) *
              ((2 * Real.pi) ^ d / (2 * Real.pi) ^ d) * bernoulliFun d x := by ring
        _ = bernoulliFun d x := by rw [hsign, div_self hfac_ne, div_self hpi_ne]; ring
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm_ne : m ≠ 0 := by omega
      have hsub : n = 2 * m := by omega
      subst hsub
      have hzeta := hasSum_one_div_nat_pow_mul_cos hm_ne hx_Icc
      have hshift : HasSum (fun k : ℕ ↦
          1 / ((k + 1 : ℕ) : ℝ) ^ (2 * m) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))
          ((-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m) / (2 * (2 * m).factorial : ℝ) *
            bernoulliFun (2 * m) x) := by
        have hzeta' := (hasSum_nat_add_iff' 1).mpr hzeta
        simp only [Finset.sum_range_one, Nat.cast_zero,
          zero_pow (Nat.mul_ne_zero two_ne_zero hm_ne), div_zero, zero_mul, sub_zero] at hzeta'
        convert hzeta' using 1
        rw [← bernoulliPolyR_eval, bernoulliPolyR_def]
        ring
      let c : ℝ := (-2 * ((2 * m).factorial : ℝ) / (2 * Real.pi) ^ (2 * m)) * (-1 : ℝ) ^ m
      have hconv := (hshift.mul_left c).tendsto_sum_nat
      dsimp [c] at hconv
      rw [hbern_cancel (2 * m) m] at hconv
      refine hconv.congr fun N ↦ ?_
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cos_sub_two_mul_nat_pi_div_two]; ring
    · have hm_ne : m ≠ 0 := by omega
      subst hm
      have hzeta := hasSum_one_div_nat_pow_mul_sin hm_ne hx_Icc
      have hshift : HasSum (fun k : ℕ ↦
          1 / ((k + 1 : ℕ) : ℝ) ^ (2 * m + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))
          ((-1 : ℝ) ^ (m + 1) * (2 * Real.pi) ^ (2 * m + 1) / (2 * (2 * m + 1).factorial : ℝ) *
            bernoulliFun (2 * m + 1) x) := by
        have hzeta' := (hasSum_nat_add_iff' 1).mpr hzeta
        simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (Nat.succ_ne_zero (2 * m)),
          div_zero, zero_mul, sub_zero] at hzeta'
        convert hzeta' using 1
        rw [← bernoulliPolyR_eval, bernoulliPolyR_def]
        ring
      let c : ℝ := (-2 * ((2 * m + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * m + 1)) *
        (-1 : ℝ) ^ m
      have hconv := (hshift.mul_left c).tendsto_sum_nat
      dsimp [c] at hconv
      rw [hbern_cancel (2 * m + 1) m] at hconv
      refine hconv.congr fun N ↦ ?_
      rw [sum_Icc_one_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [cos_sub_two_mul_nat_add_one_pi_div_two]; ring

/-- Fourier series formula `\eqref{eq18}` (`main.tex:109-112`) for $B_n(x)$ ($n \ge 2$,
$x \in [0, 1)$). -/
theorem bernoulliFun_eq_trigSeries {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    bernoulliFun n x = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      ∑' k : ℕ, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
        ((k + 1 : ℕ) : ℝ) ^ n := by
  have hsum : Summable (fun k : ℕ ↦
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
        ((k + 1 : ℕ) : ℝ) ^ n) := by
    have hinv : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ n) :=
      ((Real.summable_one_div_nat_pow (p := n)).mpr (by omega)).comp_injective
        (fun _ _ h ↦ by omega)
    refine Summable.of_norm_bounded hinv fun k ↦ ?_
    have hden : |((k + 1 : ℕ) : ℝ) ^ n| = ((k + 1 : ℕ) : ℝ) ^ n :=
      abs_of_pos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) n)
    rw [Real.norm_eq_abs, abs_div, hden]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (pow_nonneg (Nat.cast_nonneg _) n)
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      ∑ k ∈ Finset.Icc 1 N,
        Real.cos (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n)
      Filter.atTop (nhds ((-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        ∑' k : ℕ, Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
          ((k + 1 : ℕ) : ℝ) ^ n)) := by
    simpa [sum_Icc_one_eq_sum_range] using
      (hsum.hasSum.tendsto_sum_nat).const_mul (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n)
  have hn1 : n ≠ 1 := by omega
  have hlim2 := tendsto_bernoulliTrigPartialSum (n := n) (by omega) (x := x) (by simp [hn1, hx])
  exact tendsto_nhds_unique hlim2 hlim1

/-- Convergence of the symmetric partial sums to `conjugateBernoulliFun n x` for $n \ge 2$ and for
$n = 1, x \notin \mathbb{Z}$. -/
theorem tendsto_conjugateBernoulliPartialSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : n = 1 → ∀ m : ℤ, x ≠ (m : ℝ)) :
    Filter.Tendsto (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x)
      Filter.atTop (nhds (conjugateBernoulliFun n x)) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hconv := tendsto_conjugateBernoulliPartialSum_one (hx rfl)
    rw [conjugateBernoulliFun_apply, hconv.limUnder_eq]
    exact hconv
  · have hconv : Filter.Tendsto (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x)
        Filter.atTop (nhds ((-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
          ∑' k : ℕ, Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
            ((k + 1 : ℕ) : ℝ) ^ n)) := by
      simpa [conjugateBernoulliPartialSum_apply, sum_Icc_one_eq_sum_range] using
        ((summable_sin_shift_div_nat_pow (by omega) x).hasSum.tendsto_sum_nat).const_mul
          (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n)
    rw [conjugateBernoulliFun_apply, hconv.limUnder_eq]
    exact hconv

/-- Series representation `\eqref{eq19}` (`main.tex:114`) of $\overline{B}_n(x)$ for $n \ge 2$. -/
theorem conjugateBernoulliFun_eq_tsum {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    conjugateBernoulliFun n x = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      ∑' k : ℕ, Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
        ((k + 1 : ℕ) : ℝ) ^ n := by
  have h1 : Filter.Tendsto (fun N : ℕ ↦ conjugateBernoulliPartialSum n N x)
      Filter.atTop (nhds ((-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        ∑' k : ℕ, Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - (n : ℝ) * Real.pi / 2) /
          ((k + 1 : ℕ) : ℝ) ^ n)) := by
    simpa [conjugateBernoulliPartialSum_apply, sum_Icc_one_eq_sum_range] using
      ((summable_sin_shift_div_nat_pow hn x).hasSum.tendsto_sum_nat).const_mul
        (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n)
  exact tendsto_nhds_unique (tendsto_conjugateBernoulliPartialSum (by omega) (fun h ↦ by omega)) h1

/-- Explicit evaluation $\overline{B}_1(x) = -\log(2\lvert\sin(\pi x)\rvert)/\pi$ for
$x \in \mathbb{R} \setminus \mathbb{Z}$. -/
theorem conjugateBernoulliFun_one_eq_neg_log_div_pi {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    conjugateBernoulliFun 1 x = -Real.log (2 * |Real.sin (Real.pi * x)|) / Real.pi :=
  tendsto_nhds_unique (tendsto_conjugateBernoulliPartialSum le_rfl (fun _ ↦ hx))
    (tendsto_conjugateBernoulliPartialSum_one hx)

/-- Exact partial-sum identity relating $\alpha \cos(2\pi k x) + \beta \sin(2\pi k x)$ and
$\lambda B_n + \mu \overline{B}_n$ via `\eqref{eq18}` and `\eqref{eq19}`. -/
theorem bernoulli_comb_partialSum_eq (n N : ℕ) (α β lam μ x : ℝ)
    (hα : α = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      (lam * Real.cos ((n : ℝ) * Real.pi / 2) - μ * Real.sin ((n : ℝ) * Real.pi / 2)))
    (hβ : β = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      (lam * Real.sin ((n : ℝ) * Real.pi / 2) + μ * Real.cos ((n : ℝ) * Real.pi / 2))) :
    ∑ k ∈ Finset.Icc 1 N,
        (α * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
         β * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)) =
      lam * ((-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) * ∑ k ∈ Finset.Icc 1 N,
        Real.cos (2 * Real.pi * (k : ℝ) * x - (n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n) +
      μ * conjugateBernoulliPartialSum n N x := by
  subst hα hβ
  rw [conjugateBernoulliPartialSum_apply, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.cos_sub, Real.sin_sub]
  ring

/-- Convergence of the trigonometric series with coefficients $(\alpha, \beta)$ to
$\lambda B_n(x) + \mu \overline{B}_n(x)$ on $[0, 1)$ ($n \ge 2$) and $(0, 1)$ ($n = 1$). -/
theorem tendsto_bernoulli_comb_partialSum {n : ℕ} (hn : 1 ≤ n) (α β lam μ : ℝ) {x : ℝ}
    (hx : if n = 1 then x ∈ Set.Ioo (0 : ℝ) 1 else x ∈ Set.Ico (0 : ℝ) 1)
    (hα : α = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      (lam * Real.cos ((n : ℝ) * Real.pi / 2) - μ * Real.sin ((n : ℝ) * Real.pi / 2)))
    (hβ : β = (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
      (lam * Real.sin ((n : ℝ) * Real.pi / 2) + μ * Real.cos ((n : ℝ) * Real.pi / 2))) :
    Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N,
        (α * (Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n) +
         β * (Real.sin (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) ^ n)))
      Filter.atTop (nhds (lam * bernoulliFun n x + μ * conjugateBernoulliFun n x)) := by
  have hx_nonint : n = 1 → ∀ m : ℤ, x ≠ (m : ℝ) := by
    intro hn1 m heq
    subst hn1
    simp only [↓reduceIte, Set.mem_Ioo] at hx
    rcases m with m | m
    · simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at heq
      rcases eq_or_ne m 0 with rfl | hm_pos
      · simp only [Nat.cast_zero] at heq; linarith [hx.1]
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_pos
        linarith [hx.2]
    · have : ((Int.negSucc m : ℤ) : ℝ) < 0 := by exact_mod_cast Int.negSucc_lt_zero m
      linarith [hx.1]
  have hb := (tendsto_bernoulliTrigPartialSum hn hx).const_mul lam
  have hcb := (tendsto_conjugateBernoulliPartialSum hn hx_nonint).const_mul μ
  refine (hb.add hcb).congr fun N ↦ ?_
  exact (bernoulli_comb_partialSum_eq n N α β lam μ x hα hβ).symm

private lemma cpow_I_neg_nat (n : ℕ) :
    Complex.I ^ (-((n : ℤ))) =
      ((Real.cos ((n : ℝ) * Real.pi / 2) : ℝ) : ℂ) -
        ((Real.sin ((n : ℝ) * Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  have hI : Complex.I = Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_ofReal_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have harg : (((-(n : ℤ) : ℤ) : ℂ)) * ((Real.pi / 2 : ℝ) * Complex.I) =
      ((-( (n : ℝ) * Real.pi / 2 ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  conv_lhs =>
    rw [hI, ← Complex.exp_int_mul, harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma bernoulliFun_fourier_coeffs_pair {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    2 * (∫ t in (0 : ℝ)..1, bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        Real.cos ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n ∧
    2 * (∫ t in (0 : ℝ)..1, bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
        Real.sin ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n := by
  have hpi_ne : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ^ n ≠ 0 :=
    pow_ne_zero n
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have hz := Bernoulli.integral_bernoulliFun_mul_exp (k := n) (by omega) (k : ℤ)
  have hk_ne : (k : ℤ) ≠ 0 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ (hk_ne h).elim)] at hz
  have hfn : (fun x : ℝ ↦ (bernoulliFun n x : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        ((bernoulliFun n x * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) -
        ((bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
    ext x
    have harg : -2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (x : ℂ) =
        ((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc_cont : Continuous (fun x : ℝ ↦ bernoulliFun n x * Real.cos (2 * Real.pi * (k : ℝ) * x)) :=
    (continuous_bernoulliFun n).mul (by fun_prop)
  have hs_cont : Continuous (fun x : ℝ ↦ bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x)) :=
    (continuous_bernoulliFun n).mul (by fun_prop)
  have hint_c : IntervalIntegrable
      (fun x : ℝ ↦ ((bernoulliFun n x * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ))
      volume 0 1 := (Complex.continuous_ofReal.comp hc_cont).intervalIntegrable 0 1
  have hint_s : IntervalIntegrable
      (fun x : ℝ ↦ ((bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) *
        Complex.I)
      volume 0 1 :=
    ((Complex.continuous_ofReal.comp hs_cont).mul continuous_const).intervalIntegrable 0 1
  have hint_eq : (∫ x : ℝ in (0 : ℝ)..1, (bernoulliFun n x : ℂ) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (x : ℂ))) =
      (((∫ x : ℝ in (0 : ℝ)..1, bernoulliFun n x * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) :
        ℂ) -
       ((∫ x : ℝ in (0 : ℝ)..1, bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x) : ℝ) :
        ℂ) * Complex.I) := by
    rw [hfn, intervalIntegral.integral_sub hint_c hint_s, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  rw [hint_eq] at hz
  let A : ℝ := -(n.factorial : ℝ) / ((2 * Real.pi) ^ n * (k : ℝ) ^ n)
  have hcoeff_ne : -(2 * (Real.pi : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr h2piI_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  have hcancel : (-(2 * (Real.pi : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)) *
      ((A : ℂ) * Complex.I ^ (-(n : ℤ))) = 1 / ((k : ℤ) : ℂ) ^ n := by
    have hIz : Complex.I ^ (n : ℤ) * Complex.I ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ Complex.I_ne_zero]; simp
    have h2pi_pow_ne : (2 * (Real.pi : ℂ)) ^ n ≠ 0 :=
      pow_ne_zero n (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hk_pow_ne : (k : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
    have hfacC_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcast_k : ((k : ℤ) : ℂ) = (k : ℂ) := by norm_cast
    rw [hcast_k]
    calc (-(2 * (Real.pi : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)) *
          ((A : ℂ) * Complex.I ^ (-(n : ℤ)))
      _ = -(2 * (Real.pi : ℂ)) ^ n * (n.factorial : ℂ)⁻¹ *
            (Complex.I ^ (n : ℤ) * Complex.I ^ (-(n : ℤ))) * (A : ℂ) := by
          rw [mul_pow, zpow_natCast]; ring
      _ = -(2 * (Real.pi : ℂ)) ^ n * (n.factorial : ℂ)⁻¹ * 1 *
            (-(n.factorial : ℂ) / ((2 * (Real.pi : ℂ)) ^ n * (k : ℂ) ^ n)) := by
          rw [hIz]; dsimp [A]; push_cast; rfl
      _ = 1 / (k : ℂ) ^ n := by
          field_simp [h2pi_pow_ne, hk_pow_ne, hfacC_ne]
  have hcmplx : ((∫ x : ℝ in (0 : ℝ)..1,
        bernoulliFun n x * Real.cos (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) -
      ((∫ x : ℝ in (0 : ℝ)..1,
        bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I =
      (A : ℂ) * Complex.I ^ (-(n : ℤ)) :=
    mul_left_cancel₀ hcoeff_ne (hz.trans hcancel.symm)
  rw [cpow_I_neg_nat] at hcmplx
  have hpi_pow_ne : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n hpi_ne
  have hk_pow_ne : (k : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  constructor
  · have hre := congrArg Complex.re hcmplx
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, mul_one] at hre
    rw [hre]; dsimp [A]; field_simp [hpi_pow_ne, hk_pow_ne]
  · have him := congrArg Complex.im hcmplx
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_sub] at him
    have him' : (∫ x : ℝ in (0 : ℝ)..1,
          bernoulliFun n x * Real.sin (2 * Real.pi * (k : ℝ) * x)) =
        A * Real.sin ((n : ℝ) * Real.pi / 2) := by linarith
    rw [him']; dsimp [A]; field_simp [hpi_pow_ne, hk_pow_ne]

/-- Fourier coefficients of `bernoulliFun n` on $[0, 1]$ for all $n \ge 1$. -/
theorem bernoulliFun_fourier_coeffs {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, bernoulliFun n t = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      2 * (∫ t in (0 : ℝ)..1, bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
          Real.cos ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n) ∧
    (∀ k : ℕ, 1 ≤ k →
      2 * (∫ t in (0 : ℝ)..1, bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
        (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
          Real.sin ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n) := by
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ^ n ≠ 0 :=
    pow_ne_zero n
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have h0 : ∫ t in (0 : ℝ)..1, bernoulliFun n t = 0 := by
    have hz := Bernoulli.integral_bernoulliFun_mul_exp (k := n) (by omega) 0
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, ↓reduceIte] at hz
    have hint_c : (∫ x : ℝ in (0 : ℝ)..1, (bernoulliFun n x : ℂ)) = 0 := by
      have hdiv : -(2 * (Real.pi : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) ≠ 0 :=
        div_ne_zero (neg_ne_zero.mpr h2piI_ne) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      exact (mul_eq_zero.mp hz).resolve_left hdiv
    have hre := congrArg Complex.re hint_c
    rw [intervalIntegral.integral_ofReal, Complex.ofReal_re, Complex.zero_re] at hre
    exact hre
  exact ⟨h0, fun _ hk ↦ (bernoulliFun_fourier_coeffs_pair hn hk).1,
    fun _ hk ↦ (bernoulliFun_fourier_coeffs_pair hn hk).2⟩

/-- $L^1([0, 1])$-integrability and Fourier coefficients of `conjugateBernoulliFun n` for all
$n \ge 1$. -/
theorem conjugateBernoulliFun_fourier_coeffs {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (conjugateBernoulliFun n) volume 0 1 ∧
    (∫ t in (0 : ℝ)..1, conjugateBernoulliFun n t = 0) ∧
    (∀ k : ℕ, 1 ≤ k →
      2 * (∫ t in (0 : ℝ)..1, conjugateBernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
          (-Real.sin ((n : ℝ) * Real.pi / 2)) / (k : ℝ) ^ n) ∧
    (∀ k : ℕ, 1 ≤ k →
      2 * (∫ t in (0 : ℝ)..1, conjugateBernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
        (-2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n) *
          Real.cos ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hae : ∀ᵐ t ∂volume,
        conjugateBernoulliFun 1 t = -Real.log (2 * |Real.sin (Real.pi * t)|) / Real.pi := by
      have hae_nonint : ∀ᵐ t ∂volume, ∀ m : ℤ, t ≠ (m : ℝ) := by
        rw [ae_iff]
        have hsub : {t : ℝ | ¬ ∀ m : ℤ, t ≠ (m : ℝ)} ⊆ Set.range (Int.cast : ℤ → ℝ) := by
          intro t ht
          simp only [Set.mem_ofPred_eq, not_forall, not_not] at ht
          rcases ht with ⟨m, rfl⟩
          exact ⟨m, rfl⟩
        exact measure_mono_null hsub ((Set.countable_range (Int.cast : ℤ → ℝ)).measure_zero volume)
      exact hae_nonint.mono fun t ht ↦ conjugateBernoulliFun_one_eq_neg_log_div_pi ht
    have hint_log : IntervalIntegrable
        (fun t : ℝ ↦ -Real.log (2 * |Real.sin (Real.pi * t)|) / Real.pi) volume 0 1 := by
      simpa [div_eq_mul_inv] using intervalIntegrable_logTwoAbsSin.neg.mul_const Real.pi⁻¹
    have hint_cb : IntervalIntegrable (conjugateBernoulliFun 1) volume 0 1 :=
      hint_log.congr_ae (ae_restrict_of_ae (hae.mono fun t ht ↦ ht.symm))
    refine ⟨hint_cb, ?_, ?_, ?_⟩
    · rw [intervalIntegral.integral_congr_ae (hae.mono fun t ht _ ↦ ht),
        intervalIntegral.integral_div, intervalIntegral.integral_neg, integral_logTwoAbsSin]
      simp
    · intro k hk
      have hae_cos : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          conjugateBernoulliFun 1 t * Real.cos (2 * Real.pi * (k : ℝ) * t) =
            (-1 / Real.pi) * (Real.log (2 * |Real.sin (Real.pi * t)|) *
              Real.cos (2 * Real.pi * (k : ℝ) * t)) :=
        hae.mono fun t ht _ ↦ by rw [ht]; ring
      rw [intervalIntegral.integral_congr_ae hae_cos, intervalIntegral.integral_const_mul,
        show 2 * ((-1 / Real.pi) * ∫ t in (0 : ℝ)..1,
          Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
          (-1 / Real.pi) * (2 * ∫ t in (0 : ℝ)..1,
            Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t)) by
          ring,
        two_mul_integral_logTwoAbsSin_mul_cos hk]
      simp only [Nat.factorial_one, Nat.cast_one, pow_one, one_mul, Real.sin_pi_div_two]
      field_simp [Real.pi_ne_zero]
    · intro k _
      have hae_sin : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
          conjugateBernoulliFun 1 t * Real.sin (2 * Real.pi * (k : ℝ) * t) =
            (-1 / Real.pi) * (Real.log (2 * |Real.sin (Real.pi * t)|) *
              Real.sin (2 * Real.pi * (k : ℝ) * t)) :=
        hae.mono fun t ht _ ↦ by rw [ht]; ring
      rw [intervalIntegral.integral_congr_ae hae_sin, intervalIntegral.integral_const_mul,
        integral_logTwoAbsSin_mul_sin k]
      simp [Real.cos_pi_div_two]
  · have hn2 : 2 ≤ n := by omega
    let cn : ℝ := -2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n
    let A : ℕ → ℝ := fun k ↦ cn * (-Real.sin ((n : ℝ) * Real.pi / 2)) / (k : ℝ) ^ n
    let B : ℕ → ℝ := fun k ↦ cn * Real.cos ((n : ℝ) * Real.pi / 2) / (k : ℝ) ^ n
    have hsum : Summable (fun k : ℕ ↦ |A (k + 1)| + |B (k + 1)|) := by
      have hinv : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ n) :=
        ((Real.summable_one_div_nat_pow (p := n)).mpr (by omega)).comp_injective
          (fun _ _ h ↦ by omega)
      have hp : Summable (fun k : ℕ ↦ (2 * |cn|) * (1 / ((k + 1 : ℕ) : ℝ) ^ n)) :=
        hinv.mul_left (2 * |cn|)
      refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hp
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n :=
        pow_pos (Nat.cast_pos.mpr (Nat.succ_pos k)) n
      dsimp [A, B]
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hk_pos]
      have h1 : |cn| * |Real.sin ((n : ℝ) * Real.pi / 2)| / ((k + 1 : ℕ) : ℝ) ^ n ≤
          |cn| / ((k + 1 : ℕ) : ℝ) ^ n :=
        div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg cn) (Real.abs_sin_le_one _)) hk_pos.le
      have h2 : |cn| * |Real.cos ((n : ℝ) * Real.pi / 2)| / ((k + 1 : ℕ) : ℝ) ^ n ≤
          |cn| / ((k + 1 : ℕ) : ℝ) ^ n :=
        div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg cn) (Real.abs_cos_le_one _)) hk_pos.le
      linarith [show (2 * |cn|) * (1 / ((k + 1 : ℕ) : ℝ) ^ n) =
        |cn| / ((k + 1 : ℕ) : ℝ) ^ n + |cn| / ((k + 1 : ℕ) : ℝ) ^ n by ring]
    have hfn : ∀ x : ℝ, conjugateBernoulliFun n x = 0 + ∑' k : ℕ,
        (A (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) +
         B (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)) := by
      intro x
      rw [zero_add, conjugateBernoulliFun_eq_tsum hn2 x, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [cn, A, B]
      rw [Real.sin_sub]
      ring
    have hexp := (hasTrigFourierExpansionOn_of_summable Set.univ hsum hfn)
    rcases (hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hexp with ⟨hint, ha₀, hA, hB, _⟩
    refine ⟨hint, ha₀.symm, ?_, ?_⟩
    · intro k hk; exact (hA k hk).symm
    · intro k hk; exact (hB k hk).symm

/-- Recovering the exact trigonometric Fourier coefficients of a function $f$ agreeing on
$(0, 1)$ with $\lambda B_n + \mu \overline{B}_n$. -/
theorem fourier_coeffs_of_eq_bernoulli_comb {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {a₀ : ℝ}
    {A B : ℕ → ℝ} {S : Set ℝ} (hf : HasTrigFourierExpansionOn S f a₀ A B)
    (lam μ : ℝ)
    (hcomb : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      f x = lam * bernoulliFun n x + μ * conjugateBernoulliFun n x) :
    let cn : ℝ := -2 * (n.factorial : ℝ) / (2 * Real.pi) ^ n
    let α : ℝ := cn * (lam * Real.cos ((n : ℝ) * Real.pi / 2) -
      μ * Real.sin ((n : ℝ) * Real.pi / 2))
    let β : ℝ := cn * (lam * Real.sin ((n : ℝ) * Real.pi / 2) +
      μ * Real.cos ((n : ℝ) * Real.pi / 2))
    a₀ = 0 ∧ (∀ k : ℕ, 1 ≤ k → A k = α / (k : ℝ) ^ n) ∧
      (∀ k : ℕ, 1 ≤ k → B k = β / (k : ℝ) ^ n) := by
  rcases (hasTrigFourierExpansionOn_iff _ _ _ _ _).mp hf with ⟨_, ha₀, hA, hB, _⟩
  rcases bernoulliFun_fourier_coeffs hn with ⟨hb0, hb_cos, hb_sin⟩
  rcases conjugateBernoulliFun_fourier_coeffs hn with ⟨hcb_int, hcb0, hcb_cos, hcb_sin⟩
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      f t = lam * bernoulliFun n t + μ * conjugateBernoulliFun n t := by
    have hae_ne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp [measure_singleton]
    refine hae_ne.mono fun t ht1 ht_mem ↦ ?_
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht_mem
    exact hcomb t ⟨ht_mem.1, lt_of_le_of_ne ht_mem.2 ht1⟩
  have hb_int : IntervalIntegrable (bernoulliFun n) volume 0 1 :=
    (continuous_bernoulliFun n).intervalIntegrable 0 1
  refine ⟨?_, ?_, ?_⟩
  · rw [ha₀, intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add (hb_int.const_mul lam) (hcb_int.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hb0, hcb0]
    ring
  · intro k hk
    have hae_cos : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        f t * Real.cos (2 * Real.pi * (k : ℝ) * t) =
          lam * (bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
          μ * (conjugateBernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) :=
      hae.mono fun t ht hm ↦ by rw [ht hm]; ring
    have hb_cos_int : IntervalIntegrable
        (fun t : ℝ ↦ bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
      ((continuous_bernoulliFun n).mul (by fun_prop)).intervalIntegrable 0 1
    have hcb_cos_int : IntervalIntegrable
        (fun t : ℝ ↦ conjugateBernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t))
        volume 0 1 :=
      hcb_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [hA k hk, intervalIntegral.integral_congr_ae hae_cos,
      intervalIntegral.integral_add (hb_cos_int.const_mul lam) (hcb_cos_int.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hlin : 2 * (lam * (∫ t in (0 : ℝ)..1,
          bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
        μ * (∫ t in (0 : ℝ)..1,
          conjugateBernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t))) =
        lam * (2 * ∫ t in (0 : ℝ)..1,
          bernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) +
        μ * (2 * ∫ t in (0 : ℝ)..1,
          conjugateBernoulliFun n t * Real.cos (2 * Real.pi * (k : ℝ) * t)) := by ring
    rw [hlin, hb_cos k hk, hcb_cos k hk]
    ring
  · intro k hk
    have hae_sin : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
        f t * Real.sin (2 * Real.pi * (k : ℝ) * t) =
          lam * (bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) +
          μ * (conjugateBernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) :=
      hae.mono fun t ht hm ↦ by rw [ht hm]; ring
    have hb_sin_int : IntervalIntegrable
        (fun t : ℝ ↦ bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) volume 0 1 :=
      ((continuous_bernoulliFun n).mul (by fun_prop)).intervalIntegrable 0 1
    have hcb_sin_int : IntervalIntegrable
        (fun t : ℝ ↦ conjugateBernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t))
        volume 0 1 :=
      hcb_int.mul_continuousOn (Continuous.continuousOn (by fun_prop))
    rw [hB k hk, intervalIntegral.integral_congr_ae hae_sin,
      intervalIntegral.integral_add (hb_sin_int.const_mul lam) (hcb_sin_int.const_mul μ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hlin : 2 * (lam * (∫ t in (0 : ℝ)..1,
          bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) +
        μ * (∫ t in (0 : ℝ)..1,
          conjugateBernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t))) =
        lam * (2 * ∫ t in (0 : ℝ)..1,
          bernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) +
        μ * (2 * ∫ t in (0 : ℝ)..1,
          conjugateBernoulliFun n t * Real.sin (2 * Real.pi * (k : ℝ) * t)) := by ring
    rw [hlin, hb_sin k hk, hcb_sin k hk]
    ring

end Papers.arxiv_2303_14492
