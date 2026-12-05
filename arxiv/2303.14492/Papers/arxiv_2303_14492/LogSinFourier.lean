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

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Fourier Series of $\log(2\lvert\sin(\pi x)\rvert)$

This module establishes the $1$-periodicity, $L^1([0, 1])$ integrability, exact Fourier
coefficients, and pointwise Fourier-series convergence on $\mathbb{R} \setminus \mathbb{Z}$ for
the function $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ used in the final example and the $n = 1$
conjugate Bernoulli expansion of `arXiv:2303.14492v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.periodic_logTwoAbsSin`: $1$-periodicity of
  $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$.
- `Papers.arxiv_2303_14492.logTwoAbsSin_fourier_series`: pointwise convergence of
  $-\sum_{k = 1}^N \cos(2\pi k x)/k$ to $\log(2\lvert\sin(\pi x)\rvert)$ on
  $\mathbb{R} \setminus \mathbb{Z}$.
- `Papers.arxiv_2303_14492.intervalIntegrable_logTwoAbsSin`,
  `Papers.arxiv_2303_14492.integral_logTwoAbsSin`,
  `Papers.arxiv_2303_14492.integral_logTwoAbsSin_mul_sin`,
  `Papers.arxiv_2303_14492.two_mul_integral_logTwoAbsSin_mul_cos`: exact $L^1([0, 1])$
  integrability and Fourier coefficients of $\log(2\lvert\sin(\pi x)\rvert)$.
- `Papers.arxiv_2303_14492.hasTrigFourierExpansionOn_logTwoAbsSin`: bundled
  `HasTrigFourierExpansionOn` witness on $\mathbb{R} \setminus \mathbb{Z}$.

## Source correspondence

- Equation `\eqref{eq19}` ($n = 1$) (`main.tex:113-116`) and final example (`main.tex:533-539`):
  `logTwoAbsSin_fourier_series`, `hasTrigFourierExpansionOn_logTwoAbsSin`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2303_14492

private lemma sin_mul_sum_two_sin (N : ℕ) (t : ℝ) :
    Real.sin (Real.pi * t) *
        (∑ k ∈ Finset.Icc 1 N, 2 * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      Real.cos (Real.pi * t) - Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), mul_add, ih,
      show (2 * ((N + 1 : ℕ) : ℝ) + 1) * Real.pi * t =
        2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t + Real.pi * t by push_cast; ring,
      show (2 * (N : ℝ) + 1) * Real.pi * t =
        2 * Real.pi * ((N + 1 : ℕ) : ℝ) * t - Real.pi * t by push_cast; ring,
      Real.cos_add, Real.cos_sub]
    ring

private lemma tendsto_sum_alternating_harmonic :
    Filter.Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1))
      Filter.atTop (nhds (Real.log 2)) := by
  have hsum : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) =
        Real.log 2 - ∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t) := by
    intro N
    have h1 : ∀ j : ℕ, (-1 : ℝ) ^ j / ((j : ℝ) + 1) = ∫ t in (0 : ℝ)..1, (-t) ^ j := by
      intro j
      have hpow : (fun t : ℝ ↦ (-t) ^ j) = fun t ↦ (-1 : ℝ) ^ j * t ^ j := by
        ext t; rw [← mul_pow, neg_one_mul]
      rw [hpow, intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    have h2 : ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) =
        ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range N, (-t) ^ j := by
      rw [Finset.sum_congr rfl (fun j _ ↦ h1 j),
        ← intervalIntegral.integral_finsetSum
          (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcongr : Set.EqOn (fun t : ℝ ↦ ∑ j ∈ Finset.range N, (-t) ^ j)
        (fun t : ℝ ↦ (1 + t)⁻¹ - (-t) ^ N / (1 + t)) (Set.uIcc (0 : ℝ) 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hne : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hne2 : -t - 1 ≠ 0 := by linarith [ht.1]
      dsimp only
      rw [geom_sum_eq (x := -t) (by linarith [ht.1]) N]
      field_simp [hne, hne2]
      ring
    have hcont1 : ContinuousOn (fun t : ℝ ↦ ((1 : ℝ) + t)⁻¹) (Set.uIcc (0 : ℝ) 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      linarith [ht.1]
    have hcont2 : ContinuousOn (fun t : ℝ ↦ (-t) ^ N / (1 + t)) (Set.uIcc (0 : ℝ) 1) := by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      linarith [ht.1]
    have hint1 : ∫ t in (0 : ℝ)..1, ((1 : ℝ) + t)⁻¹ = Real.log 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        have hpos : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
        simpa [one_div] using ((hasDerivAt_id' t).const_add (1 : ℝ)).log hpos
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont1.intervalIntegrable]
      norm_num
    rw [h2, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable, hint1]
  have hrem : Filter.Tendsto (fun N : ℕ ↦ ∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' (Filter.Eventually.of_forall fun N ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    calc ‖∫ t in (0 : ℝ)..1, (-t) ^ N / (1 + t)‖
        ≤ ∫ t in (0 : ℝ)..1, ‖(-t) ^ N / (1 + t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, t ^ N := by
          refine intervalIntegral.integral_mono_on (by norm_num) ?_
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
          · refine ContinuousOn.intervalIntegrable
              ((ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_).norm)
            rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
            linarith [ht.1]
          · rw [norm_div, norm_pow, norm_neg, Real.norm_of_nonneg ht.1,
              Real.norm_of_nonneg (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
            exact div_le_self (pow_nonneg ht.1 N) (by linarith [ht.1])
      _ = 1 / ((N : ℝ) + 1) := by
          rw [integral_pow]; norm_num
  simpa [hsum] using tendsto_const_nhds.sub hrem

private lemma logTwoAbsSin_fourier_series_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ))
      Filter.atTop (nhds (Real.log (2 * |Real.sin (Real.pi * y)|))) := by
  rcases hy with ⟨hy0, hy1⟩
  have hsin_pos : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) y, 0 < Real.sin (Real.pi * t) := by
    intro t ht
    rw [Set.mem_uIcc] at ht
    have ht0 : 0 < t := by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have ht1 : t < 1 := by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
      (by simpa [mul_one] using mul_lt_mul_of_pos_left ht1 Real.pi_pos)
  have hsin_ne : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) y, Real.sin (Real.pi * t) ≠ 0 :=
    fun t ht ↦ (hsin_pos t ht).ne'
  let g : ℝ → ℝ := fun t ↦ Real.pi * (Real.sin (Real.pi * t))⁻¹
  let g' : ℝ → ℝ := fun t ↦ -(Real.pi ^ 2 * Real.cos (Real.pi * t)) / (Real.sin (Real.pi * t)) ^ 2
  have hg_cont : ContinuousOn g (Set.uIcc (1 / 2 : ℝ) y) :=
    continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) hsin_ne)
  have hg'_cont : ContinuousOn g' (Set.uIcc (1 / 2 : ℝ) y) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      (fun t ht ↦ pow_ne_zero 2 (hsin_ne t ht))
  have hg_deriv : ∀ t ∈ Set.Ioo (min (1 / 2 : ℝ) y) (max (1 / 2 : ℝ) y),
      HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := ((Real.hasDerivAt_sin (Real.pi * t)).comp t
      (by simpa using (hasDerivAt_id' t).const_mul Real.pi)).inv
      (hsin_ne t (Set.Ioo_subset_Icc_self ht))
    exact (h1.const_mul Real.pi).congr_deriv (by dsimp [g']; ring)
  rcases isCompact_uIcc.exists_bound_of_continuousOn hg'_cont with ⟨K, hK⟩
  have hK_nn : 0 ≤ K := le_trans (norm_nonneg _) (hK (1 / 2) left_mem_uIcc)
  let Csum : ℕ → ℝ := fun N ↦
    -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ)) / (k : ℝ)
  have hCsum_eq : Csum = fun N : ℕ ↦ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j / ((j : ℝ) + 1) := by
    ext N
    dsimp [Csum]
    rw [sum_Icc_one_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcos : Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ)) =
        (-1 : ℝ) ^ (j + 1) := by
      rw [show 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) =
        ((j + 1 : ℕ) : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]
    rw [hcos, pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  have hCsum_tendsto : Filter.Tendsto Csum Filter.atTop (nhds (Real.log 2)) := by
    rw [hCsum_eq]
    exact tendsto_sum_alternating_harmonic
  have hident : ∀ N : ℕ,
      -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ) =
        Csum N + (Real.log (2 * Real.sin (Real.pi * y)) - Real.log 2) -
          ∫ t in (1 / 2 : ℝ)..y, g t * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t) := by
    intro N
    have hdiff_sum :
        (-∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ)) - Csum N =
          ∑ k ∈ Finset.Icc 1 N,
            ((-Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ)) -
             (-Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ)) / (k : ℝ))) := by
      dsimp [Csum]
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, neg_div]
    have hterm_int : ∀ k ∈ Finset.Icc 1 N,
        (-Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ)) -
          (-Real.cos (2 * Real.pi * (k : ℝ) * (1 / 2 : ℝ)) / (k : ℝ)) =
          ∫ t in (1 / 2 : ℝ)..y, 2 * Real.pi * Real.sin (2 * Real.pi * (k : ℝ) * t) := by
      intro k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.cos (2 * Real.pi * (k : ℝ) * s) / (k : ℝ))
          (2 * Real.pi * Real.sin (2 * Real.pi * (k : ℝ) * t)) t := by
        intro t
        exact (((Real.hasDerivAt_cos _).comp t
          (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (k : ℝ)))).neg.div_const
          (k : ℝ)).congr_deriv (by field_simp [hk_ne])
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
    have hsum_int :
        (-∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ)) - Csum N =
          ∫ t in (1 / 2 : ℝ)..y,
            ∑ k ∈ Finset.Icc 1 N, 2 * Real.pi * Real.sin (2 * Real.pi * (k : ℝ) * t) := by
      rw [hdiff_sum, Finset.sum_congr rfl hterm_int, ← intervalIntegral.integral_finsetSum
        (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hcongr :
        (∫ t in (1 / 2 : ℝ)..y,
          ∑ k ∈ Finset.Icc 1 N, 2 * Real.pi * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
          ∫ t in (1 / 2 : ℝ)..y,
            (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) -
             g t * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have hne := hsin_ne t ht
      have hpull : (∑ k ∈ Finset.Icc 1 N, 2 * Real.pi * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
          Real.pi * ∑ k ∈ Finset.Icc 1 N, 2 * Real.sin (2 * Real.pi * (k : ℝ) * t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull]
      apply mul_left_cancel₀ hne
      dsimp [g]
      have htel := sin_mul_sum_two_sin N t
      calc Real.sin (Real.pi * t) *
            (Real.pi * ∑ k ∈ Finset.Icc 1 N, 2 * Real.sin (2 * Real.pi * (k : ℝ) * t))
        _ = Real.pi * (Real.sin (Real.pi * t) *
              ∑ k ∈ Finset.Icc 1 N, 2 * Real.sin (2 * Real.pi * (k : ℝ) * t)) := by ring
        _ = Real.pi * (Real.cos (Real.pi * t) -
              Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t)) := by rw [htel]
        _ = Real.sin (Real.pi * t) *
              (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t) -
                (Real.pi * (Real.sin (Real.pi * t))⁻¹) *
                  Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t)) := by
            field_simp [hne]
    have hint_cot : IntervalIntegrable
        (fun t : ℝ ↦ Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t))
        volume (1 / 2 : ℝ) y :=
      ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
        hsin_ne).intervalIntegrable
    have hint_rem : IntervalIntegrable
        (fun t : ℝ ↦ g t * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t))
        volume (1 / 2 : ℝ) y :=
      (hg_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
    have hlog_int :
        (∫ t in (1 / 2 : ℝ)..y, Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) =
          Real.log (2 * Real.sin (Real.pi * y)) - Real.log 2 := by
      have hd_log : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) y,
          HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.sin (Real.pi * s)))
            (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) t := by
        intro t ht
        have hpos2 : 2 * Real.sin (Real.pi * t) ≠ 0 := by linarith [hsin_pos t ht]
        have hdsin : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (Real.pi * s))
            (2 * Real.pi * Real.cos (Real.pi * t)) t :=
          (((Real.hasDerivAt_sin (Real.pi * t)).comp t
            (by simpa using (hasDerivAt_id' t).const_mul Real.pi)).const_mul 2).congr_deriv
            (by ring)
        exact (hdsin.log hpos2).congr_deriv (by
          have hsne := hsin_ne t ht
          field_simp [hsne])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hint_cot,
        show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]
    linarith [hsum_int, hcongr, intervalIntegral.integral_sub hint_cot hint_rem, hlog_int]
  have hrem_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∫ t in (1 / 2 : ℝ)..y, g t * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm
      (a := fun N : ℕ ↦ (‖g y‖ + ‖g (1 / 2)‖ + K * |y - 1 / 2|) / ((2 * (N : ℝ) + 1) * Real.pi))
      (fun N ↦ ?_) ?_
    · set ω : ℝ := (2 * (N : ℝ) + 1) * Real.pi
      have hω_pos : 0 < ω := by dsimp [ω]; positivity
      let v : ℝ → ℝ := fun t ↦ Real.sin (ω * t) / ω
      have hv_deriv : ∀ t ∈ Set.Ioo (min (1 / 2 : ℝ) y) (max (1 / 2 : ℝ) y),
          HasDerivAt v (Real.cos (ω * t)) t := by
        intro t _
        exact (((Real.hasDerivAt_sin (ω * t)).comp t
          (by simpa using (hasDerivAt_id' t).const_mul ω)).div_const ω).congr_deriv
          (by field_simp [hω_pos.ne'])
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hg_cont
        (Continuous.continuousOn (by dsimp [v]; fun_prop)) hg_deriv hv_deriv
        hg'_cont.intervalIntegrable (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hv_bound : ∀ t : ℝ, ‖v t‖ ≤ 1 / ω := fun t ↦ by
        rw [Real.norm_eq_abs]; dsimp [v]; rw [abs_div, abs_of_pos hω_pos]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one (ω * t)) hω_pos.le
      have hpt : ∀ t ∈ Set.uIoc (1 / 2 : ℝ) y, ‖g' t * v t‖ ≤ K * (1 / ω) := fun t ht ↦ by
        rw [norm_mul]
        exact mul_le_mul (hK t (Set.Ioc_subset_Icc_self ht)) (hv_bound t) (norm_nonneg _) hK_nn
      have hint_bound : ‖∫ t in (1 / 2 : ℝ)..y, g' t * v t‖ ≤ K * |y - 1 / 2| * (1 / ω) :=
        (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq (by ring)
      have hb1 : ‖g y * v y‖ ≤ ‖g y‖ * (1 / ω) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv_bound y) (norm_nonneg _)
      have hb2 : ‖g (1 / 2) * v (1 / 2)‖ ≤ ‖g (1 / 2)‖ * (1 / ω) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hv_bound (1 / 2)) (norm_nonneg _)
      calc ‖g y * v y - g (1 / 2) * v (1 / 2) - ∫ t in (1 / 2 : ℝ)..y, g' t * v t‖
        _ ≤ (‖g y * v y‖ + ‖g (1 / 2) * v (1 / 2)‖) + K * |y - 1 / 2| * (1 / ω) :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) hint_bound)
        _ ≤ (‖g y‖ * (1 / ω) + ‖g (1 / 2)‖ * (1 / ω)) + K * |y - 1 / 2| * (1 / ω) := by
            linarith
        _ = (‖g y‖ + ‖g (1 / 2)‖ + K * |y - 1 / 2|) / ω := by ring
    · exact tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_const Real.pi_pos
        (tendsto_atTop_add_const_right _ 1
          (Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)))
  have habs_sin : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * y) :=
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hy0)
      (by simpa [mul_one] using mul_lt_mul_of_pos_left hy1 Real.pi_pos))
  rw [habs_sin]
  have hcomb := (hCsum_tendsto.add
    (tendsto_const_nhds (x := Real.log (2 * Real.sin (Real.pi * y)) - Real.log 2))).sub
    hrem_tendsto
  have hident' : (fun N : ℕ ↦
      Csum N + (Real.log (2 * Real.sin (Real.pi * y)) - Real.log 2) -
        ∫ t in (1 / 2 : ℝ)..y, g t * Real.cos ((2 * (N : ℝ) + 1) * Real.pi * t)) =
      fun N : ℕ ↦ -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * y) / (k : ℝ) :=
    funext fun N ↦ (hident N).symm
  rw [hident'] at hcomb
  have hgoal : Real.log 2 + (Real.log (2 * Real.sin (Real.pi * y)) - Real.log 2) - 0 =
      Real.log (2 * Real.sin (Real.pi * y)) := by ring
  rwa [hgoal] at hcomb

private lemma abs_sin_add_int_mul_pi (θ : ℝ) (m : ℤ) :
    |Real.sin (θ + (m : ℝ) * Real.pi)| = |Real.sin θ| := by
  simp [Real.sin_add_int_mul_pi]

/-- $1$-periodicity of $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ on $\mathbb{R}$. -/
theorem periodic_logTwoAbsSin :
    Function.Periodic (fun x : ℝ ↦ Real.log (2 * |Real.sin (Real.pi * x)|)) 1 := by
  intro x
  dsimp only
  rw [show Real.pi * (x + 1) = Real.pi * x + (1 : ℤ) * Real.pi by push_cast; ring,
    abs_sin_add_int_mul_pi]

/-- Fourier series expansion of $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ (`main.tex:536`):
for all $x \in \mathbb{R} \setminus \mathbb{Z}$,
$$\log(2\lvert\sin(\pi x)\rvert) = -\sum_{k = 1}^{+\infty} \frac{\cos(2 \pi k x)}{k}.$$ -/
theorem logTwoAbsSin_fourier_series {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ))
      Filter.atTop (nhds (Real.log (2 * |Real.sin (Real.pi * x)|))) := by
  have hfract_ne : Int.fract x ≠ 0 := by
    intro h0
    exact hx ⌊x⌋ (by linarith [Int.fract_add_floor x])
  have hy_mem : Int.fract x ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (Int.fract_nonneg x) hfract_ne.symm, Int.fract_lt_one x⟩
  have hper_sum : ∀ N : ℕ,
      -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * x) / (k : ℝ) =
        -∑ k ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (k : ℝ) * Int.fract x) / (k : ℝ) := by
    intro N
    rw [neg_inj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [show 2 * Real.pi * (k : ℝ) * (Int.fract x + (⌊x⌋ : ℝ)) =
      2 * Real.pi * (k : ℝ) * Int.fract x + ((k : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi) by
      push_cast; ring, Real.cos_add_int_mul_two_pi]
  have hper_log : Real.log (2 * |Real.sin (Real.pi * x)|) =
      Real.log (2 * |Real.sin (Real.pi * Int.fract x)|) := by
    congr 2
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [show Real.pi * (Int.fract x + (⌊x⌋ : ℝ)) =
      Real.pi * Int.fract x + (⌊x⌋ : ℝ) * Real.pi by ring, abs_sin_add_int_mul_pi]
  simp_rw [hper_sum, hper_log]
  exact logTwoAbsSin_fourier_series_Ioo hy_mem

private lemma logTwoAbsSin_eq_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (2 * |Real.sin (Real.pi * t)|) = Real.log 2 + Real.log (Real.sin (Real.pi * t)) := by
  have hpos : 0 < Real.sin (Real.pi * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
      (by simpa [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos)
  rw [abs_of_pos hpos, Real.log_mul two_ne_zero hpos.ne']

/-- $L^1([0, 1])$ integrability of $t \mapsto \log(2\lvert\sin(\pi t)\rvert)$. -/
theorem intervalIntegrable_logTwoAbsSin :
    IntervalIntegrable (fun t : ℝ ↦ Real.log (2 * |Real.sin (Real.pi * t)|)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.sin u)) volume 0 Real.pi := by
    simpa [Function.comp_def] using (intervalIntegrable_log_sin (a := 0) (b := Real.pi))
  have h2 : IntervalIntegrable (fun t : ℝ ↦ Real.log 2 + Real.log (Real.sin (Real.pi * t)))
      volume 0 1 := by
    have hmul := h1.comp_mul_left (c := Real.pi)
    simp only [zero_div, div_self Real.pi_ne_zero] at hmul
    exact intervalIntegrable_const.add hmul
  refine h2.congr_ae ?_
  have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne1] with t ht ht1
  rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
  exact (logTwoAbsSin_eq_of_mem_Ioo ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩).symm

/-- Mean value $\int_0^1 \log(2\lvert\sin(\pi t)\rvert)\,dt = 0$. -/
theorem integral_logTwoAbsSin :
    ∫ t in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * t)|) = 0 := by
  have hne1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := ae_iff.mpr (by simp)
  have hcongr : ∫ t in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * t)|) =
      ∫ t in (0 : ℝ)..1, (Real.log 2 + Real.log (Real.sin (Real.pi * t))) := by
    refine intervalIntegral.integral_congr_ae (hne1.mono fun t ht1 ht ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at ht
    exact logTwoAbsSin_eq_of_mem_Ioo ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.sin u)) volume 0 Real.pi := by
    simpa [Function.comp_def] using (intervalIntegrable_log_sin (a := 0) (b := Real.pi))
  have hmul_int : IntervalIntegrable (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t)))
      volume 0 1 := by
    have h := h1.comp_mul_left (c := Real.pi)
    simp only [zero_div, div_self Real.pi_ne_zero] at h
    exact h
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hmul_int,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  have hscale : Real.pi * ∫ t in (0 : ℝ)..1, Real.log (Real.sin (Real.pi * t)) =
      ∫ u in (0 : ℝ)..Real.pi, Real.log (Real.sin u) := by
    simpa [mul_zero, mul_one] using
      (intervalIntegral.mul_integral_comp_mul_left
        (f := fun u : ℝ ↦ Real.log (Real.sin u)) (a := 0) (b := 1) (c := Real.pi))
  rw [integral_log_sin_zero_pi] at hscale
  have hval : ∫ t in (0 : ℝ)..1, Real.log (Real.sin (Real.pi * t)) = -Real.log 2 := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    rw [hscale]; ring
  rw [hval]; ring

/-- Vanishing sine Fourier coefficients of $t \mapsto \log(2\lvert\sin(\pi t)\rvert)$. -/
theorem integral_logTwoAbsSin_mul_sin (k : ℕ) :
    ∫ t in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * t)|) *
      Real.sin (2 * Real.pi * (k : ℝ) * t) = 0 := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (2 * |Real.sin (Real.pi * t)|) * Real.sin (2 * Real.pi * (k : ℝ) * t)
  have hsub : ∫ t in (0 : ℝ)..1, g (1 - t) = ∫ t in (0 : ℝ)..1, g t := by
    simp [intervalIntegral.integral_comp_sub_left (f := g) (a := 0) (b := 1) (d := 1)]
  have hsymm : ∀ t : ℝ, g (1 - t) = -g t := by
    intro t
    dsimp [g]
    have hsin1 : |Real.sin (Real.pi * (1 - t))| = |Real.sin (Real.pi * t)| := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    have hsin2 : Real.sin (2 * Real.pi * (k : ℝ) * (1 - t)) =
        -Real.sin (2 * Real.pi * (k : ℝ) * t) := by
      rw [show 2 * Real.pi * (k : ℝ) * (1 - t) =
        -(2 * Real.pi * (k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [hsin1, hsin2]; ring
  have hneg : ∫ t in (0 : ℝ)..1, g t = -(∫ t in (0 : ℝ)..1, g t) := by
    calc ∫ t in (0 : ℝ)..1, g t = ∫ t in (0 : ℝ)..1, g (1 - t) := hsub.symm
      _ = ∫ t in (0 : ℝ)..1, (-g t) := intervalIntegral.integral_congr fun t _ ↦ hsymm t
      _ = -(∫ t in (0 : ℝ)..1, g t) := intervalIntegral.integral_neg
  linarith

private lemma sin_two_nat_mul_eq_sin_mul_sum (k : ℕ) (θ : ℝ) :
    Real.sin (2 * (k : ℝ) * θ) =
      2 * Real.sin θ * ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih]
    have hstep : Real.sin (2 * ((k + 1 : ℕ) : ℝ) * θ) - Real.sin (2 * (k : ℝ) * θ) =
        2 * Real.sin θ * Real.cos ((2 * (k : ℝ) + 1) * θ) := by
      have ha : 2 * ((k + 1 : ℕ) : ℝ) * θ = (2 * (k : ℝ) + 1) * θ + θ := by push_cast; ring
      have hb : 2 * (k : ℝ) * θ = (2 * (k : ℝ) + 1) * θ - θ := by ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    linarith

/-- Cosine Fourier coefficients $2\int_0^1 \log(2\lvert\sin(\pi t)\rvert)\cos(2\pi k t)\,dt =
-1/k$ for $k \ge 1$. -/
theorem two_mul_integral_logTwoAbsSin_mul_cos {k : ℕ} (hk : 1 ≤ k) :
    2 * (∫ t in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * t)|) *
      Real.cos (2 * Real.pi * (k : ℝ) * t)) = -1 / (k : ℝ) := by
  let F : ℝ → ℝ := fun t ↦
    if t = 0 ∨ t = 1 then 0 else Real.log (2 * Real.sin (Real.pi * t)) *
      Real.sin (2 * Real.pi * (k : ℝ) * t)
  let Q : ℝ → ℝ := fun t ↦
    2 * Real.pi * Real.cos (Real.pi * t) *
      ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * (Real.pi * t))
  let F' : ℝ → ℝ := fun t ↦
    Q t + 2 * Real.pi * (k : ℝ) * Real.log (2 * |Real.sin (Real.pi * t)|) *
      Real.cos (2 * Real.pi * (k : ℝ) * t)
  have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.log (2 * Real.sin (Real.pi * t)) *
      Real.sin (2 * Real.pi * (k : ℝ) * t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hlog_t : Filter.Tendsto (fun t : ℝ ↦ Real.log t * t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hsin_ratio : Filter.Tendsto (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi * (k : ℝ))) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t))
          (2 * Real.pi * (k : ℝ)) 0 := by
        have hc := (Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * 0)).comp (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi * (k : ℝ)))
        simpa [Function.comp_def] using hc
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      simpa [div_eq_inv_mul, Real.sin_zero] using hs
    have hsin_pi_ratio : Filter.Tendsto (fun t : ℝ ↦ Real.sin (Real.pi * t) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t)) Real.pi 0 := by
        have hc := (Real.hasDerivAt_sin (Real.pi * 0)).comp (0 : ℝ)
          ((hasDerivAt_id' (0 : ℝ)).const_mul Real.pi)
        simpa [Function.comp_def] using hc
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
        (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
      simpa [div_eq_inv_mul, Real.sin_zero] using hs
    have hlog_quot : Filter.Tendsto (fun t : ℝ ↦ Real.log (2 * (Real.sin (Real.pi * t) / t)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (2 * Real.pi))) :=
      (Real.continuousAt_log (mul_ne_zero two_ne_zero Real.pi_ne_zero)).tendsto.comp
        (tendsto_const_nhds.mul hsin_pi_ratio)
    have hsin0 : Filter.Tendsto (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t)) := by fun_prop
      have hs := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [Real.sin_zero] using hs
    have hlim1 := hlog_quot.mul hsin0
    rw [mul_zero] at hlim1
    have hlim2 := hlog_t.mul hsin_ratio
    rw [zero_mul] at hlim2
    have hadd := hlim1.add hlim2
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      t ht ht1
    rw [Set.mem_Ioi] at ht
    rw [Set.mem_Iio] at ht1
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht)
        (by simpa [mul_one] using mul_lt_mul_of_pos_left ht1 Real.pi_pos)
    have hlog_eq : Real.log (2 * Real.sin (Real.pi * t)) =
        Real.log (2 * (Real.sin (Real.pi * t) / t)) + Real.log t := by
      rw [← Real.log_mul (mul_ne_zero two_ne_zero (div_ne_zero hsin_pos.ne' ht.ne')) ht.ne']
      congr 1; field_simp [ht.ne']
    rw [hlog_eq]
    field_simp [ht.ne']
  have hF_symm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F (1 - t) = -F t := by
    intro t ht
    have h1t : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hne : ¬ (t = 0 ∨ t = 1) := by push Not; exact ⟨ht.1.ne', ht.2.ne⟩
    have hne' : ¬ (1 - t = 0 ∨ 1 - t = 1) := by push Not; exact ⟨h1t.1.ne', h1t.2.ne⟩
    dsimp [F]
    simp only [hne, hne', ↓reduceIte]
    have hsin1 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]
    have hsin2 : Real.sin (2 * Real.pi * (k : ℝ) * (1 - t)) =
        -Real.sin (2 * Real.pi * (k : ℝ) * t) := by
      rw [show 2 * Real.pi * (k : ℝ) * (1 - t) =
        -(2 * Real.pi * (k : ℝ) * t) + (k : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rw [hsin1, hsin2]; ring
  have hF_tendsto0 : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) := by
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0]
    refine ht0.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      s hs0 hs1
    have hne : ¬ (s = 0 ∨ s = 1) := by push Not; exact ⟨hs0.ne', hs1.ne⟩
    dsimp [F]; simp [hne]
  have hF_tendsto1 : Filter.Tendsto F (nhdsWithin 1 (Set.Iio 1)) (nhds (F 1)) := by
    have hF1 : F 1 = 0 := by simp [F]
    rw [hF1]
    have hsub_map : Filter.Tendsto (fun s : ℝ ↦ 1 - s)
        (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      have hcont_sub : Filter.Tendsto (fun s : ℝ ↦ 1 - s)
          (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
        have hc : Continuous (fun s : ℝ ↦ 1 - s) := by fun_prop
        simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Iio 1))
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont_sub ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [Set.mem_Iio] at hs
      rw [Set.mem_Ioi]; linarith
    have hcomp := (hF_tendsto0.comp hsub_map).neg
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with
      s hs1 hs0
    rw [Set.mem_Iio] at hs1
    rw [Set.mem_Ioi] at hs0
    change -F (1 - s) = F s
    rw [hF_symm s ⟨hs0, hs1⟩, neg_neg]
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := by
    intro t ht
    have hsin_pos : 0 < Real.sin (Real.pi * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
        (by simpa [mul_one] using mul_lt_mul_of_pos_left ht.2 Real.pi_pos)
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.log (2 * Real.sin (Real.pi * s)))
        (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) t := by
      have hs : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (Real.pi * s))
          (2 * Real.pi * Real.cos (Real.pi * t)) t :=
        (((Real.hasDerivAt_sin (Real.pi * t)).comp t
          (by simpa using (hasDerivAt_id' t).const_mul Real.pi)).const_mul 2).congr_deriv
          (by ring)
      exact (hs.log (mul_ne_zero two_ne_zero hsin_pos.ne')).congr_deriv
        (by field_simp [hsin_pos.ne'])
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * s))
        (2 * Real.pi * (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * t)) t :=
      ((Real.hasDerivAt_sin (2 * Real.pi * (k : ℝ) * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi * (k : ℝ)))).congr_deriv
        (by ring)
    have hprod := hd1.mul hd2
    have hval : (Real.pi * Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) *
          Real.sin (2 * Real.pi * (k : ℝ) * t) +
          Real.log (2 * Real.sin (Real.pi * t)) *
            (2 * Real.pi * (k : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * t)) = F' t := by
      have hsin_exp : Real.sin (2 * Real.pi * (k : ℝ) * t) =
          2 * Real.sin (Real.pi * t) *
            ∑ j ∈ Finset.range k, Real.cos ((2 * (j : ℝ) + 1) * (Real.pi * t)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          sin_two_nat_mul_eq_sin_mul_sum k (Real.pi * t)
      dsimp [F', Q]
      rw [hsin_exp, abs_of_pos hsin_pos]
      field_simp [hsin_pos.ne']
    have heq : Set.EqOn F (fun s : ℝ ↦ Real.log (2 * Real.sin (Real.pi * s)) *
        Real.sin (2 * Real.pi * (k : ℝ) * s)) (Set.Ioo (0 : ℝ) 1) := by
      intro s hs
      have hne : ¬ (s = 0 ∨ s = 1) := by push Not; exact ⟨hs.1.ne', hs.2.ne⟩
      dsimp [F]; simp [hne]
    exact (hprod.congr_deriv hval).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq)
  have hQ_int : IntervalIntegrable Q volume 0 1 :=
    Continuous.intervalIntegrable (by dsimp [Q]; fun_prop) 0 1
  have hR_int : IntervalIntegrable (fun t : ℝ ↦ 2 * Real.pi * (k : ℝ) *
      Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t))
      volume 0 1 := by
    have hcos_cont : Continuous (fun t : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * t)) := by fun_prop
    have h := (intervalIntegrable_logTwoAbsSin.const_mul
      (2 * Real.pi * (k : ℝ))).mul_continuousOn hcos_cont.continuousOn
    refine h.congr_ae ?_
    filter_upwards with t
    ring
  have hint_F' : IntervalIntegrable F' volume 0 1 := hQ_int.add hR_int
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := 0) (b := 1)
    (f := F) (f' := F') zero_lt_one hF_deriv hint_F' hF_tendsto0 hF_tendsto1
  have hF01 : F 1 - F 0 = 0 := by simp [F]
  rw [hF01] at hFTC
  have hQ_val : ∫ t in (0 : ℝ)..1, Q t = Real.pi := by
    have hQ_exp : Q = fun t : ℝ ↦ Real.pi * ∑ j ∈ Finset.range k,
        (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) +
         Real.cos (2 * Real.pi * (j : ℝ) * t)) := by
      ext t; dsimp [Q]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t =
          (2 * (j : ℝ) + 1) * (Real.pi * t) + Real.pi * t := by push_cast; ring
      have hb : 2 * Real.pi * (j : ℝ) * t =
          (2 * (j : ℝ) + 1) * (Real.pi * t) - Real.pi * t := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
    rw [hQ_exp, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum
        (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hterm : ∀ j ∈ Finset.range k,
        ∫ t in (0 : ℝ)..1, (Real.cos (2 * Real.pi * ((j + 1 : ℕ) : ℝ) * t) +
          Real.cos (2 * Real.pi * (j : ℝ) * t)) = if j = 0 then 1 else 0 := by
      intro j _
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hc1 := integral_cos_two_pi_int ((j + 1 : ℕ) : ℤ)
      have hc2 := integral_cos_two_pi_int (j : ℤ)
      simp only [Int.cast_natCast, Nat.cast_eq_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte] at hc1 hc2
      rw [hc1, hc2, zero_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim, mul_one]
  have hsplit : ∫ t in (0 : ℝ)..1, F' t =
      (∫ t in (0 : ℝ)..1, Q t) + 2 * Real.pi * (k : ℝ) *
        (∫ t in (0 : ℝ)..1, Real.log (2 * |Real.sin (Real.pi * t)|) *
          Real.cos (2 * Real.pi * (k : ℝ) * t)) := by
    have hR_eq : ∫ t in (0 : ℝ)..1, 2 * Real.pi * (k : ℝ) *
        Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t) =
        2 * Real.pi * (k : ℝ) * ∫ t in (0 : ℝ)..1,
          Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    dsimp [F']
    rw [intervalIntegral.integral_add hQ_int hR_int, hR_eq]
  rw [hsplit, hQ_val] at hFTC
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (Real.pi * (k : ℝ)) * (2 * ∫ t in (0 : ℝ)..1,
      Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      (Real.pi * (k : ℝ)) * (-1 / (k : ℝ)) := by
    have hcalc : (Real.pi * (k : ℝ)) * (2 * ∫ t in (0 : ℝ)..1,
        Real.log (2 * |Real.sin (Real.pi * t)|) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
        -Real.pi := by linarith
    rw [hcalc]
    field_simp [hk_ne]
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hk_ne) hmul

/-- Full Fourier-series expansion predicate for $x \mapsto \log(2\lvert\sin(\pi x)\rvert)$ on
$\mathbb{R} \setminus \mathbb{Z}$ (`main.tex:534-537`). -/
theorem hasTrigFourierExpansionOn_logTwoAbsSin :
    HasTrigFourierExpansionOn {x : ℝ | ∀ m : ℤ, x ≠ (m : ℝ)}
      (fun x : ℝ ↦ Real.log (2 * |Real.sin (Real.pi * x)|))
      0 (fun k : ℕ ↦ -1 / (k : ℝ)) (fun _ : ℕ ↦ 0) := by
  rw [hasTrigFourierExpansionOn_iff]
  refine ⟨intervalIntegrable_logTwoAbsSin, integral_logTwoAbsSin.symm, ?_, ?_, ?_⟩
  · intro k hk; exact (two_mul_integral_logTwoAbsSin_mul_cos hk).symm
  · intro k _; rw [integral_logTwoAbsSin_mul_sin, mul_zero]
  · intro x hx
    refine (logTwoAbsSin_fourier_series hx).congr fun N ↦ ?_
    rw [trigPartialSum_apply, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

end Papers.arxiv_2303_14492
