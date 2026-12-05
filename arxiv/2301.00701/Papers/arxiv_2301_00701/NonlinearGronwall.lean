module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hedy Attouch, Radu Ioan Bot, and Dang-Khoa Nguyen, "Fast convex optimization via closed-loop time
scaling of gradient dynamics", arXiv:2301.00701 (v1), https://arxiv.org/abs/2301.00701. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2301_00701/README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlinear Gronwall, Averaging, and Asymptotic Lemmas

Analytic helper results for closed-loop time scaling of gradient dynamics and proximal algorithms,
formalized from Attouch, Boț, and Nguyen (`arXiv:2301.00701v1`): continuous and discrete nonlinear
Gronwall-type lower bounds for time-scaling functions, discrete and continuous weighted Cesàro
averaging, and `o`-rate estimates for nonnegative antitone sequences and functions.

## Main declarations

- `Papers.arxiv_2301_00701.lower_bound_timeScale_of_integral_le`
- `Papers.arxiv_2301_00701.lower_bound_partialSum_of_summable`
- `Papers.arxiv_2301_00701.lower_bound_partialSum_of_summable'`
- `Papers.arxiv_2301_00701.isLittleO_inv_partialSum_of_antitone_summable`
- `Papers.arxiv_2301_00701.tendsto_weighted_cesaro_average`
- `Papers.arxiv_2301_00701.tendsto_continuous_weighted_average_zero`
- `Papers.arxiv_2301_00701.isLittleO_inv_sq_of_antitone_integrableOn`

## Source correspondence

- `lower_bound_timeScale_of_integral_le`: Lemma `\label{lemma tau}` (Eq. `\label{tau s}`).
- `lower_bound_partialSum_of_summable`, `lower_bound_partialSum_of_summable'`:
  Lemma `\label{lemma tau-k}` (Eq. `\label{est tau-k}`).
- `isLittleO_inv_partialSum_of_antitone_summable`: discrete `o`-rate step used in
  Theorem `\label{thm:prox1}` (items `\label{thm:prox1:func}` and `\label{thm:prox1:grad}`).
- `tendsto_weighted_cesaro_average`: weighted Stolz–Cesàro averaging used in
  Theorem `\label{thm:prox-conv-31}` (Eq. `\label{eq:average}`).
- `tendsto_continuous_weighted_average_zero`: continuous weighted ergodic averaging step in
  Section 3 (trajectory convergence).
- `isLittleO_inv_sq_of_antitone_integrableOn`: continuous `o(1 / t^2)` step used in
  Theorem `\label{SD_pert_thm}` (item 5).

## Formalization Notes

- In the proof of Lemma `\label{lemma tau}`, the integration step prints the prefactor
  `1 - a / b` instead of `(1 - a / b)⁻¹` (and `1 - 1 / b` instead of `1 - a / b` in the
  exponent of `A(t₀)`), and the integrand `A(r)^(-a / b) * A'(r)` is singular at `r = t₀` since
  `A(t₀) = 0`. The formalization establishes `(1 - a / b) * C_{q,b}^(-a / b) * (t - t₀) ≤
  A(t)^(1 - a / b)` directly on `[t₀, t]` via monotonicity from a nonnegative interior derivative.
- In the continuous ergodic averaging proof of Section 3, the tail bound is printed as `η τ(t₀)`
  instead of `η`; the formalization proves convergence to `0` for general real-valued continuous
  functions `a` tending to `0`, using the sharp tail bound `η`.
-/

namespace Papers.arxiv_2301_00701

open scoped Topology

section Helpers

private lemma continuousOn_memLp_Ioc {t₀ t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc t₀ t)) (p : ENNReal) :
    MeasureTheory.MemLp f p (MeasureTheory.volume.restrict (Set.Ioc t₀ t)) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioc t₀ t)) :=
    (hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MeasureTheory.MemLp.of_bound hmeas C ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

private lemma continuousOn_primitive_Ici {t₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici t₀)) :
    ContinuousOn (fun t ↦ ∫ r in t₀..t, f r) (Set.Ici t₀) := by
  intro x hx
  have hx' : t₀ ≤ x := hx
  have hle : t₀ ≤ x + 1 := by linarith
  have hsub : Set.Icc t₀ (x + 1) ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hint : MeasureTheory.IntegrableOn f (Set.uIcc t₀ (x + 1)) := by
    rw [Set.uIcc_of_le hle]
    exact (hf.mono hsub).integrableOn_Icc
  have hcont : ContinuousOn (fun t ↦ ∫ r in t₀..t, f r) (Set.Icc t₀ (x + 1)) := by
    simpa only [Set.uIcc_of_le hle] using intervalIntegral.continuousOn_primitive_interval hint
  have hx_mem : x ∈ Set.Icc t₀ (x + 1) := ⟨hx, by linarith⟩
  have hnhds : Set.Icc t₀ (x + 1) ∈ 𝓝[Set.Ici t₀] x := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨Set.Iio (x + 1), Iio_mem_nhds (by linarith), ?_⟩
    rintro y ⟨hy1, hy2⟩
    exact ⟨hy2, le_of_lt hy1⟩
  exact (hcont x hx_mem).mono_of_mem_nhdsWithin hnhds

private lemma holder_timeScale {t₀ q a b C₀ : ℝ} {lam τ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hq : 0 < q) (hC₀ : 0 < C₀) (ha : 0 ≤ a) (hab : a < b)
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t)
    (hτ_eq : ∀ t ≥ t₀, τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q)
    (hint : ∀ t ≥ t₀, ∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b) ≤ C₀)
    (hτ_cont : ContinuousOn τ (Set.Ici t₀))
    (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t) :
    ∀ t ≥ t₀, ∫ r in t₀..t, (τ r) ^ (a / (q * b + 1)) ≤
      (C₀ * q ^ (q * b)) ^ (1 / (q * b + 1)) * (τ t) ^ (b / (q * b + 1)) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hqb : 0 < q * b := mul_pos hq hb
  set P : ℝ := q * b + 1
  set Q : ℝ := P / (q * b)
  have hP_pos : 0 < P := by positivity
  have hP_gt : 1 < P := by dsimp [P]; linarith
  have hQ_inv : 1 / Q = (q * b) / P := by
    dsimp [Q]
    field_simp
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hP_gt, ?_⟩
    dsimp [P, Q]
    field_simp
    ring
  intro t ht
  set f : ℝ → ℝ := fun r ↦ ((τ r) ^ a * (lam r) ^ (-b)) ^ (1 / P)
  set g : ℝ → ℝ := fun r ↦ ((lam r) ^ (1 / q)) ^ (1 / Q)
  have hIcc_sub : Set.Icc t₀ t ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hf_cont : ContinuousOn f (Set.Icc t₀ t) := by
    have h1 : ContinuousOn (fun r ↦ (τ r) ^ a) (Set.Icc t₀ t) :=
      (hτ_cont.mono hIcc_sub).rpow_const fun _ _ ↦ Or.inr ha
    have h2 : ContinuousOn (fun r ↦ (lam r) ^ (-b)) (Set.Icc t₀ t) :=
      (hlam_cont.mono hIcc_sub).rpow_const fun r hr ↦ Or.inl (hlam_pos r (hIcc_sub hr)).ne'
    exact (h1.mul h2).rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hg_cont : ContinuousOn g (Set.Icc t₀ t) := by
    have h1 : ContinuousOn (fun r ↦ (lam r) ^ (1 / q)) (Set.Icc t₀ t) :=
      (hlam_cont.mono hIcc_sub).rpow_const fun r hr ↦ Or.inl (hlam_pos r (hIcc_sub hr)).ne'
    exact h1.rpow_const fun _ _ ↦ Or.inr (by rw [hQ_inv]; positivity)
  have hf_mem : MeasureTheory.MemLp f (ENNReal.ofReal P)
      (MeasureTheory.volume.restrict (Set.Ioc t₀ t)) :=
    continuousOn_memLp_Ioc hf_cont _
  have hg_mem : MeasureTheory.MemLp g (ENNReal.ofReal Q)
      (MeasureTheory.volume.restrict (Set.Ioc t₀ t)) :=
    continuousOn_memLp_Ioc hg_cont _
  have hf_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc t₀ t)] f := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
    have hr' : t₀ ≤ r := le_of_lt hr.1
    exact Real.rpow_nonneg
      (mul_nonneg (Real.rpow_nonneg (hτ_nonneg r hr') a)
        (Real.rpow_nonneg (hlam_pos r hr').le (-b))) _
  have hg_nn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc t₀ t)] g := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (Real.rpow_nonneg (hlam_pos r (le_of_lt hr.1)).le _) _
  have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hPQ hf_nn hg_nn hf_mem hg_mem
  have hfg_eq : ∫ r in Set.Ioc t₀ t, f r * g r =
      ∫ r in Set.Ioc t₀ t, (τ r) ^ (a / P) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr' : t₀ ≤ r := le_of_lt hr.1
    have hτr : 0 ≤ τ r := hτ_nonneg r hr'
    have hlr : 0 < lam r := hlam_pos r hr'
    dsimp [f, g]
    rw [Real.mul_rpow (Real.rpow_nonneg hτr a) (Real.rpow_nonneg hlr.le (-b)),
      ← Real.rpow_mul hτr, ← Real.rpow_mul hlr.le, ← Real.rpow_mul hlr.le,
      mul_assoc, ← Real.rpow_add hlr]
    have hexp1 : a * (1 / P) = a / P := by ring
    have hexp2 : -b * (1 / P) + 1 / q * (1 / Q) = 0 := by
      rw [hQ_inv]
      field_simp [hq.ne', hP_pos.ne']
      ring
    rw [hexp1, hexp2, Real.rpow_zero, mul_one]
  have hfP_eq : ∫ r in Set.Ioc t₀ t, f r ^ P =
      ∫ r in Set.Ioc t₀ t, (τ r) ^ a * (lam r) ^ (-b) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr' : t₀ ≤ r := le_of_lt hr.1
    have hbase : 0 ≤ (τ r) ^ a * (lam r) ^ (-b) :=
      mul_nonneg (Real.rpow_nonneg (hτ_nonneg r hr') a)
        (Real.rpow_nonneg (hlam_pos r hr').le (-b))
    dsimp [f]
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hP_pos.ne', Real.rpow_one]
  have hgQ_eq : ∫ r in Set.Ioc t₀ t, g r ^ Q =
      ∫ r in Set.Ioc t₀ t, (lam r) ^ (1 / q) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hbase : 0 ≤ (lam r) ^ (1 / q) := Real.rpow_nonneg (hlam_pos r (le_of_lt hr.1)).le _
    dsimp [g]
    have hQ_ne : Q ≠ 0 := by dsimp [Q]; positivity
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hQ_ne, Real.rpow_one]
  rw [hfg_eq, hfP_eq, hgQ_eq, ← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le ht] at hHolder
  have hint1_nn : 0 ≤ ∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b) :=
    intervalIntegral.integral_nonneg ht fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (hτ_nonneg r hr.1) a)
        (Real.rpow_nonneg (hlam_pos r hr.1).le (-b))
  have hint2_nn : 0 ≤ ∫ r in t₀..t, (lam r) ^ (1 / q) :=
    intervalIntegral.integral_nonneg ht fun r hr ↦
      Real.rpow_nonneg (hlam_pos r hr.1).le _
  set S : ℝ := t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)
  have hS_nn : 0 ≤ S := add_nonneg ht₀ hint2_nn
  have hstep1 :
      (∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b)) ^ (1 / P) *
        (∫ r in t₀..t, (lam r) ^ (1 / q)) ^ (1 / Q) ≤
      C₀ ^ (1 / P) * S ^ (1 / Q) := by
    refine mul_le_mul (Real.rpow_le_rpow hint1_nn (hint t ht) (by positivity))
      (Real.rpow_le_rpow hint2_nn (le_add_of_nonneg_left ht₀) (by rw [hQ_inv]; positivity))
      (Real.rpow_nonneg hint2_nn _) (Real.rpow_nonneg hC₀.le _)
  have hSq : S ^ q = q ^ q * τ t := by
    rw [hτ_eq t ht]
    dsimp [S]
    have hqq : q ^ q ≠ 0 := (Real.rpow_pos_of_pos hq q).ne'
    field_simp [hqq]
  have hstep2 :
      C₀ ^ (1 / P) * S ^ (1 / Q) =
        (C₀ * q ^ (q * b)) ^ (1 / P) * (τ t) ^ (b / P) := by
    have hS_pow : S ^ (1 / Q) = (q ^ (q * b)) ^ (1 / P) * (τ t) ^ (b / P) := by
      have hexp : 1 / Q = q * (b / P) := by
        rw [hQ_inv]
        ring
      rw [hexp, Real.rpow_mul hS_nn, hSq,
        Real.mul_rpow (Real.rpow_nonneg hq.le q) (hτ_nonneg t ht),
        ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le]
      congr 2
      ring
    rw [hS_pow, ← mul_assoc, ← Real.mul_rpow hC₀.le (Real.rpow_nonneg hq.le (q * b))]
  exact hHolder.trans (hstep1.trans_eq hstep2)

private lemma rpow_sub_ge_mul_rpow_neg {r u v : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu : 0 < u) (huv : u ≤ v) :
    (1 - r) * v ^ (-r) * (v - u) ≤ v ^ (1 - r) - u ^ (1 - r) := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - r)) (Set.Icc u v) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1r.le
  have hderiv : ∀ x ∈ Set.Ioo u v,
      HasDerivAt (fun y : ℝ ↦ y ^ (1 - r)) ((1 - r) * x ^ (-r)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans hu hx.1
    have h := (hasDerivAt_id x).rpow_const (p := 1 - r) (Or.inl hx_pos.ne')
    simpa [sub_sub_cancel_left] using h
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 - r))
    (fun x ↦ (1 - r) * x ^ (-r)) hlt hcont hderiv
  have hξ_pos : 0 < ξ := lt_trans hu hξ.1
  have hpow : v ^ (-r) ≤ ξ ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos hξ_pos hξ.2.le (by linarith)
  have hv_sub : 0 < v - u := sub_pos.mpr hlt
  have hmul : (1 - r) * v ^ (-r) ≤ (v ^ (1 - r) - u ^ (1 - r)) / (v - u) := by
    rw [← hslope]
    exact mul_le_mul_of_nonneg_left hpow h1r.le
  exact (le_div_iff₀ hv_sub).mp hmul

private lemma holder_partialSum {a b c C₂ : ℝ} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hC₂ : 0 < C₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a < b + c)
    (hsum : Summable (fun k ↦ (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c)))
    (hle : ∑' k, (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c) ≤ C₂)
    (hτ_sum : ∀ n, τ n = ∑ i ∈ Finset.range n, lam i)
    (hτ_nn : ∀ n, 0 ≤ τ n) :
    ∀ n : ℕ, ∑ i ∈ Finset.range n, (τ i) ^ (a / (b + c + 1)) ≤
      C₂ ^ (1 / (b + c + 1)) * (τ (n + 1)) ^ ((b + c) / (b + c + 1)) := by
  have hbc : 0 < b + c := lt_of_le_of_lt ha habc
  set D : ℝ := b + c + 1
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hD_gt : 1 < D := by dsimp [D]; linarith
  have hQ_inv : 1 / (D / (b + c)) = (b + c) / D := by field_simp
  have hPQ : D.HolderConjugate (D / (b + c)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hD_gt, ?_⟩
    dsimp [D]
    field_simp
    ring
  intro n
  have hterm_nn : ∀ i, 0 ≤ (τ i) ^ a * (lam i) ^ (-b) * (lam (i + 1)) ^ (-c) := fun i ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hτ_nn i) a)
      (Real.rpow_nonneg (hlam_pos i).le (-b)))
      (Real.rpow_nonneg (hlam_pos (i + 1)).le (-c))
  have hsum_le : ∑ i ∈ Finset.range n,
      (τ i) ^ a * (lam i) ^ (-b) * (lam (i + 1)) ^ (-c) ≤ C₂ :=
    (hsum.sum_le_tsum (Finset.range n) fun i _ ↦ hterm_nn i).trans hle
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range n,
      (τ i) ^ a * (lam i) ^ (-b) * (lam (i + 1)) ^ (-c) :=
    Finset.sum_nonneg fun i _ ↦ hterm_nn i
  have hlam0_le : ∑ i ∈ Finset.range n, lam i ≤ τ (n + 1) := by
    rw [← hτ_sum n, hτ_succ n]
    linarith [hlam_pos n]
  have hlam1_le : ∑ i ∈ Finset.range n, lam (i + 1) ≤ τ (n + 1) := by
    rw [hτ_sum (n + 1), Finset.sum_range_succ']
    linarith [hlam_pos 0]
  set f : ℕ → ℝ := fun i ↦ ((τ i) ^ a * (lam i) ^ (-b) * (lam (i + 1)) ^ (-c)) ^ (1 / D)
  set g : ℕ → ℝ := fun i ↦ (lam i) ^ (b / D) * (lam (i + 1)) ^ (c / D)
  have hf_nn : ∀ i ∈ Finset.range n, 0 ≤ f i := fun i _ ↦
    Real.rpow_nonneg (hterm_nn i) _
  have hg_nn : ∀ i ∈ Finset.range n, 0 ≤ g i := fun i _ ↦
    mul_nonneg (Real.rpow_nonneg (hlam_pos i).le _)
      (Real.rpow_nonneg (hlam_pos (i + 1)).le _)
  have hH1 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range n) hPQ hf_nn hg_nn
  have hfg : ∑ i ∈ Finset.range n, f i * g i =
      ∑ i ∈ Finset.range n, (τ i) ^ (a / D) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hτi : 0 ≤ τ i := hτ_nn i
    have hl0 : 0 < lam i := hlam_pos i
    have hl1 : 0 < lam (i + 1) := hlam_pos (i + 1)
    dsimp [f, g]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hτi a) (Real.rpow_nonneg hl0.le (-b)))
        (Real.rpow_nonneg hl1.le (-c)),
      Real.mul_rpow (Real.rpow_nonneg hτi a) (Real.rpow_nonneg hl0.le (-b)),
      ← Real.rpow_mul hτi, ← Real.rpow_mul hl0.le, ← Real.rpow_mul hl1.le]
    have hrearr :
        (τ i) ^ (a * (1 / D)) * (lam i) ^ (-b * (1 / D)) * (lam (i + 1)) ^ (-c * (1 / D)) *
          ((lam i) ^ (b / D) * (lam (i + 1)) ^ (c / D)) =
        (τ i) ^ (a * (1 / D)) *
          ((lam i) ^ (-b * (1 / D)) * (lam i) ^ (b / D)) *
          ((lam (i + 1)) ^ (-c * (1 / D)) * (lam (i + 1)) ^ (c / D)) := by ring
    rw [hrearr, ← Real.rpow_add hl0, ← Real.rpow_add hl1]
    have e1 : -b * (1 / D) + b / D = 0 := by ring
    have e2 : -c * (1 / D) + c / D = 0 := by ring
    have e3 : a * (1 / D) = a / D := by ring
    rw [e1, e2, e3, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
  have hfD : ∑ i ∈ Finset.range n, f i ^ D =
      ∑ i ∈ Finset.range n, (τ i) ^ a * (lam i) ^ (-b) * (lam (i + 1)) ^ (-c) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [f]
    rw [← Real.rpow_mul (hterm_nn i), one_div_mul_cancel hD_pos.ne', Real.rpow_one]
  have hgQ_bound : ∑ i ∈ Finset.range n, g i ^ (D / (b + c)) ≤ τ (n + 1) := by
    have hgQ_eq : ∑ i ∈ Finset.range n, g i ^ (D / (b + c)) =
        ∑ i ∈ Finset.range n, (lam i) ^ (b / (b + c)) * (lam (i + 1)) ^ (c / (b + c)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [g]
      rw [Real.mul_rpow (Real.rpow_nonneg (hlam_pos i).le _)
          (Real.rpow_nonneg (hlam_pos (i + 1)).le _),
        ← Real.rpow_mul (hlam_pos i).le, ← Real.rpow_mul (hlam_pos (i + 1)).le]
      have eb : b / D * (D / (b + c)) = b / (b + c) := by field_simp [hD_pos.ne', hbc.ne']
      have ec : c / D * (D / (b + c)) = c / (b + c) := by field_simp [hD_pos.ne', hbc.ne']
      rw [eb, ec]
    rw [hgQ_eq]
    rcases hb.eq_or_lt with rfl | hb_pos
    · have hc_ne : c ≠ 0 := by linarith
      simp only [zero_add, zero_div, Real.rpow_zero, one_mul, div_self hc_ne, Real.rpow_one]
      exact hlam1_le
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hb_ne : b ≠ 0 := by linarith
      simp only [add_zero, zero_div, Real.rpow_zero, mul_one, div_self hb_ne, Real.rpow_one]
      exact hlam0_le
    have hPQ2 : ((b + c) / b).HolderConjugate ((b + c) / c) := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hb_pos).mpr (by linarith), ?_⟩
      field_simp [hb_pos.ne', hc_pos.ne', hbc.ne']
    have hH2 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range n) hPQ2
      (f := fun i ↦ (lam i) ^ (b / (b + c)))
      (g := fun i ↦ (lam (i + 1)) ^ (c / (b + c)))
      (fun i _ ↦ Real.rpow_nonneg (hlam_pos i).le _)
      (fun i _ ↦ Real.rpow_nonneg (hlam_pos (i + 1)).le _)
    have h1 : ∑ i ∈ Finset.range n, ((lam i) ^ (b / (b + c))) ^ ((b + c) / b) =
        ∑ i ∈ Finset.range n, lam i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hlam_pos i).le]
      have : b / (b + c) * ((b + c) / b) = 1 := by field_simp [hb_pos.ne', hbc.ne']
      rw [this, Real.rpow_one]
    have h2 : ∑ i ∈ Finset.range n, ((lam (i + 1)) ^ (c / (b + c))) ^ ((b + c) / c) =
        ∑ i ∈ Finset.range n, lam (i + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Real.rpow_mul (hlam_pos (i + 1)).le]
      have : c / (b + c) * ((b + c) / c) = 1 := by field_simp [hc_pos.ne', hbc.ne']
      rw [this, Real.rpow_one]
    rw [h1, h2] at hH2
    have hinv1 : 1 / ((b + c) / b) = b / (b + c) := by field_simp
    have hinv2 : 1 / ((b + c) / c) = c / (b + c) := by field_simp
    rw [hinv1, hinv2] at hH2
    have hnn1 : 0 ≤ ∑ i ∈ Finset.range n, lam i :=
      Finset.sum_nonneg fun i _ ↦ (hlam_pos i).le
    have hnn2 : 0 ≤ ∑ i ∈ Finset.range n, lam (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ (hlam_pos (i + 1)).le
    have hmul :
        (∑ i ∈ Finset.range n, lam i) ^ (b / (b + c)) *
          (∑ i ∈ Finset.range n, lam (i + 1)) ^ (c / (b + c)) ≤
        (τ (n + 1)) ^ (b / (b + c)) * (τ (n + 1)) ^ (c / (b + c)) :=
      mul_le_mul (Real.rpow_le_rpow hnn1 hlam0_le (by positivity))
        (Real.rpow_le_rpow hnn2 hlam1_le (by positivity))
        (Real.rpow_nonneg hnn2 _) (Real.rpow_nonneg (hτ_nn (n + 1)) _)
    have hτ_pos : 0 < τ (n + 1) := by
      rw [hτ_succ n]
      linarith [hτ_nn n, hlam_pos n]
    have hcomb : (τ (n + 1)) ^ (b / (b + c)) * (τ (n + 1)) ^ (c / (b + c)) = τ (n + 1) := by
      rw [← Real.rpow_add hτ_pos]
      have : b / (b + c) + c / (b + c) = 1 := by field_simp [hbc.ne']
      rw [this, Real.rpow_one]
    exact hH2.trans (hmul.trans_eq hcomb)
  rw [hfg, hfD, hQ_inv] at hH1
  have hgQ_nn : 0 ≤ ∑ i ∈ Finset.range n, g i ^ (D / (b + c)) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hg_nn i (by assumption)) _
  refine hH1.trans ?_
  exact mul_le_mul (Real.rpow_le_rpow hsum_nn hsum_le (by positivity))
    (Real.rpow_le_rpow hgQ_nn hgQ_bound (by positivity))
    (Real.rpow_nonneg hgQ_nn _) (Real.rpow_nonneg hC₂.le _)

private lemma lower_bound_timeScale_pos {t₀ q a b Cqb : ℝ} {τ : ℝ → ℝ}
    (hq : 0 < q) (ha_pos : 0 < a) (hab : a < b) (hCqb_pos : 0 < Cqb)
    (hτ_cont : ContinuousOn τ (Set.Ici t₀))
    (hτ_nn : ∀ t ≥ t₀, 0 ≤ τ t) (hτ_pos : ∀ t > t₀, 0 < τ t)
    (hmaster : ∀ t ≥ t₀,
      ∫ r in t₀..t, (τ r) ^ (a / (q * b + 1)) ≤ Cqb * (τ t) ^ (b / (q * b + 1))) :
    ∃ C₁ > 0, ∀ t ≥ t₀, C₁ * (t - t₀) ^ ((q * b + 1) / (b - a)) ≤ τ t := by
  have hb : 0 < b := lt_trans ha_pos hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set P : ℝ := q * b + 1
  have hP_pos : 0 < P := by dsimp [P]; positivity
  set A : ℝ → ℝ := fun t ↦ ∫ r in t₀..t, (τ r) ^ (a / P)
  have hA_integrand_cont : ContinuousOn (fun r ↦ (τ r) ^ (a / P)) (Set.Ici t₀) :=
    hτ_cont.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hA_cont : ContinuousOn A (Set.Ici t₀) := continuousOn_primitive_Ici hA_integrand_cont
  have hA_zero : A t₀ = 0 := intervalIntegral.integral_same
  have hA_pos : ∀ r > t₀, 0 < A r := fun r hr ↦
    intervalIntegral.integral_pos hr (hA_integrand_cont.mono Set.Icc_subset_Ici_self)
      (fun u hu ↦ Real.rpow_nonneg (hτ_nn u hu.1.le) _)
      ⟨r, ⟨hr.le, le_rfl⟩, Real.rpow_pos_of_pos (hτ_pos r hr) _⟩
  have hA_deriv : ∀ r > t₀, HasDerivAt A ((τ r) ^ (a / P)) r := fun r hr ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hA_integrand_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
      ((hA_integrand_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter
        isOpen_Ioi r hr)
      (hA_integrand_cont.continuousAt (Ici_mem_nhds hr))
  set r0 : ℝ := a / b
  have hr0_pos : 0 < r0 := div_pos ha_pos hb
  have hr0_lt : r0 < 1 := (div_lt_one hb).mpr hab
  have h1r0 : 0 < 1 - r0 := sub_pos.mpr hr0_lt
  have hA_diff_bound : ∀ t > t₀, (1 - r0) * Cqb ^ (-r0) * (t - t₀) ≤ (A t) ^ (1 - r0) := by
    intro t ht
    set H : ℝ → ℝ := fun u ↦ (1 - r0)⁻¹ * (A u) ^ (1 - r0) - Cqb ^ (-r0) * u
    have hH_cont : ContinuousOn H (Set.Icc t₀ t) :=
      (continuousOn_const.mul ((hA_cont.mono Set.Icc_subset_Ici_self).rpow_const
        fun _ _ ↦ Or.inr h1r0.le)).sub (continuousOn_const.mul continuousOn_id)
    have hH_deriv : ∀ u ∈ interior (Set.Icc t₀ t),
        HasDerivWithinAt H ((A u) ^ (-r0) * (τ u) ^ (a / P) - Cqb ^ (-r0))
          (interior (Set.Icc t₀ t)) u := by
      intro u hu
      rw [interior_Icc] at hu
      have h1 := ((hA_deriv u hu.1).rpow_const (p := 1 - r0)
        (Or.inl (hA_pos u hu.1).ne')).const_mul (1 - r0)⁻¹
      have h2 : HasDerivAt (fun x ↦ (1 - r0)⁻¹ * (A x) ^ (1 - r0))
          ((A u) ^ (-r0) * (τ u) ^ (a / P)) u := by
        convert h1 using 1
        rw [sub_sub_cancel_left]
        field_simp [h1r0.ne']
      have h3 : HasDerivAt (fun x ↦ Cqb ^ (-r0) * x) (Cqb ^ (-r0)) u := by
        simpa using (hasDerivAt_id u).const_mul (Cqb ^ (-r0))
      exact (h2.sub h3).hasDerivWithinAt
    have hH_nonneg : ∀ u ∈ interior (Set.Icc t₀ t),
        0 ≤ (A u) ^ (-r0) * (τ u) ^ (a / P) - Cqb ^ (-r0) := by
      intro u hu
      rw [interior_Icc] at hu
      have hAu : 0 < A u := hA_pos u hu.1
      have hτu : 0 < τ u := hτ_pos u hu.1
      have hm_pow := Real.rpow_le_rpow hAu.le (hmaster u hu.1.le) hr0_pos.le
      rw [Real.mul_rpow hCqb_pos.le (Real.rpow_nonneg hτu.le _), ← Real.rpow_mul hτu.le,
        show b / P * r0 = a / P by dsimp [r0]; field_simp [hb.ne']] at hm_pow
      have hmul := mul_le_mul_of_nonneg_left hm_pow
        (mul_pos (Real.rpow_pos_of_pos hAu (-r0)) (Real.rpow_pos_of_pos hCqb_pos (-r0))).le
      have hlhs : (A u) ^ (-r0) * Cqb ^ (-r0) * (A u) ^ r0 = Cqb ^ (-r0) := by
        rw [mul_comm ((A u) ^ (-r0)), mul_assoc, ← Real.rpow_add hAu,
          neg_add_cancel, Real.rpow_zero, mul_one]
      have hrhs : (A u) ^ (-r0) * Cqb ^ (-r0) * (Cqb ^ r0 * (τ u) ^ (a / P)) =
          (A u) ^ (-r0) * (τ u) ^ (a / P) := by
        rw [show (A u) ^ (-r0) * Cqb ^ (-r0) * (Cqb ^ r0 * (τ u) ^ (a / P)) =
            (A u) ^ (-r0) * (Cqb ^ (-r0) * Cqb ^ r0) * (τ u) ^ (a / P) by ring,
          ← Real.rpow_add hCqb_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      rw [hlhs, hrhs] at hmul
      linarith
    have hle_H : H t₀ ≤ H t := (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) hH_cont
      hH_deriv hH_nonneg) ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
    dsimp [H] at hle_H
    rw [hA_zero, Real.zero_rpow h1r0.ne', mul_zero, zero_sub] at hle_H
    have hmul := mul_le_mul_of_nonneg_left
      (show Cqb ^ (-r0) * (t - t₀) ≤ (1 - r0)⁻¹ * (A t) ^ (1 - r0) by linarith) h1r0.le
    rw [← mul_assoc (1 - r0) (1 - r0)⁻¹, mul_inv_cancel₀ h1r0.ne', one_mul] at hmul
    linarith
  set C₁ : ℝ := ((1 - r0) * Cqb⁻¹) ^ (P / (b - a))
  refine ⟨C₁, Real.rpow_pos_of_pos (mul_pos h1r0 (inv_pos.mpr hCqb_pos)) _, fun t ht ↦ ?_⟩
  rcases ht.eq_or_lt with rfl | ht_gt
  · rw [sub_self, Real.zero_rpow (div_pos hP_pos hba).ne', mul_zero]
    exact hτ_nn t₀ le_rfl
  · have h2 := Real.rpow_le_rpow (hA_pos t ht_gt).le (hmaster t ht_gt.le) h1r0.le
    rw [Real.mul_rpow hCqb_pos.le (Real.rpow_nonneg (hτ_nn t ht_gt.le) _),
      ← Real.rpow_mul (hτ_nn t ht_gt.le),
      show b / P * (1 - r0) = (b - a) / P by dsimp [r0]; field_simp [hb.ne', hP_pos.ne']] at h2
    have hCqb_1r : 0 < Cqb ^ (1 - r0) := Real.rpow_pos_of_pos hCqb_pos _
    have h4 : (1 - r0) * Cqb⁻¹ * (t - t₀) ≤ (τ t) ^ ((b - a) / P) := by
      refine le_trans ?_ ((div_le_iff₀' hCqb_1r).mpr ((hA_diff_bound t ht_gt).trans h2))
      rw [show (1 - r0) * Cqb ^ (-r0) * (t - t₀) / Cqb ^ (1 - r0) =
          (1 - r0) * (Cqb ^ (-r0) / Cqb ^ (1 - r0)) * (t - t₀) by ring,
        ← Real.rpow_sub hCqb_pos, show -r0 - (1 - r0) = -1 by ring, Real.rpow_neg_one]
    have h5 := Real.rpow_le_rpow
      (mul_nonneg (mul_nonneg h1r0.le (inv_nonneg.mpr hCqb_pos.le)) (sub_nonneg.mpr ht_gt.le))
      h4 (div_pos hP_pos hba).le
    rw [Real.mul_rpow (mul_nonneg h1r0.le (inv_nonneg.mpr hCqb_pos.le)) (sub_nonneg.mpr ht_gt.le),
      ← Real.rpow_mul (hτ_nn t ht_gt.le),
      show (b - a) / P * (P / (b - a)) = 1 by field_simp [hba.ne', hP_pos.ne'], Real.rpow_one] at h5
    exact h5

private lemma partialSum_step_lower {r Cbc : ℝ} {A : ℕ → ℝ}
    (hr_pos : 0 < r) (hr_lt : r < 1) (hCbc_pos : 0 < Cbc)
    (hA_zero : A 0 = 0) (hA_mono : Monotone A) (hA_pos : ∀ k ≥ 1, 0 < A k)
    (hrec : ∀ k ≥ 1, Cbc ^ (-r) ≤ (A k) ^ (-r) * (A (k + 2) - A k)) :
    ∃ C₄ > 0, ∀ m : ℕ, (m : ℝ) * C₄ ≤ (A (2 * m)) ^ (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  set C₄ : ℝ := min ((1 / 2) * (1 - r) * Cbc ^ (-r))
    (min (((2 : ℝ) ^ ((1 - r) / r) - 1) * (A 1) ^ (1 - r)) ((A 2) ^ (1 - r)))
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ ((1 - r) / r) :=
    Real.one_lt_rpow one_lt_two (div_pos h1r hr_pos)
  have hC₄_pos : 0 < C₄ :=
    lt_min (mul_pos (mul_pos (by norm_num) h1r) (Real.rpow_pos_of_pos hCbc_pos _))
      (lt_min (mul_pos (sub_pos.mpr h2pow_gt) (Real.rpow_pos_of_pos (hA_pos 1 le_rfl) _))
        (Real.rpow_pos_of_pos (hA_pos 2 (by omega)) _))
  have hstep : ∀ k : ℕ, C₄ ≤ (A (k + 2)) ^ (1 - r) - (A k) ^ (1 - r) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hA_zero, Real.zero_rpow h1r.ne', sub_zero]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · have hAk : 0 < A k := hA_pos k hk
      have hAk2 : 0 < A (k + 2) := hA_pos (k + 2) (by omega)
      have hle_A : A k ≤ A (k + 2) := hA_mono (by omega)
      by_cases hcase : (A k) ^ (-r) ≤ 2 * (A (k + 2)) ^ (-r)
      · have h1 : Cbc ^ (-r) ≤ 2 * (A (k + 2)) ^ (-r) * (A (k + 2) - A k) :=
          (hrec k hk).trans (mul_le_mul_of_nonneg_right hcase (sub_nonneg.mpr hle_A))
        have hmvt := rpow_sub_ge_mul_rpow_neg hr_pos hr_lt hAk hle_A
        have h1' := mul_le_mul_of_nonneg_left h1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) h1r.le)
        exact (min_le_left _ _).trans (by linarith)
      · push Not at hcase
        have hlt1 := mul_lt_mul_of_pos_right hcase
          (mul_pos (Real.rpow_pos_of_pos hAk2 r) (Real.rpow_pos_of_pos hAk r))
        rw [show 2 * (A (k + 2)) ^ (-r) * ((A (k + 2)) ^ r * (A k) ^ r) =
              2 * ((A (k + 2)) ^ (-r) * (A (k + 2)) ^ r) * (A k) ^ r by ring,
          show (A k) ^ (-r) * ((A (k + 2)) ^ r * (A k) ^ r) =
              (A (k + 2)) ^ r * ((A k) ^ (-r) * (A k) ^ r) by ring,
          ← Real.rpow_add hAk2, ← Real.rpow_add hAk, neg_add_cancel, Real.rpow_zero,
          Real.rpow_zero, mul_one, mul_one] at hlt1
        have hpow := Real.rpow_le_rpow (mul_nonneg (by norm_num) (Real.rpow_nonneg hAk.le r))
          hlt1.le (div_pos h1r hr_pos).le
        rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hAk.le r), ← Real.rpow_mul hAk.le,
          ← Real.rpow_mul hAk2.le, show r * ((1 - r) / r) = 1 - r by field_simp [hr_pos.ne']]
          at hpow
        have hA1_le := Real.rpow_le_rpow (hA_pos 1 le_rfl).le (hA_mono hk) h1r.le
        have hsub := mul_le_mul_of_nonneg_left hA1_le (sub_pos.mpr h2pow_gt).le
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans (by linarith)
  refine ⟨C₄, hC₄_pos, fun m ↦ ?_⟩
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, hA_zero, Real.zero_rpow h1r.ne', le_refl]
  | succ m ih =>
    push_cast
    have hs := hstep (2 * m)
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    linarith

private lemma lower_bound_partialSum_pos {a b c Cbc : ℝ} {τ : ℕ → ℝ}
    (ha_pos : 0 < a) (habc : a < b + c) (hCbc_pos : 0 < Cbc)
    (hτ_zero : τ 0 = 0) (hτ_nn : ∀ n, 0 ≤ τ n) (hτ_pos : ∀ n ≥ 1, 0 < τ n)
    (hτ_mono : Monotone τ)
    (hH : ∀ n : ℕ, ∑ i ∈ Finset.range n, (τ i) ^ (a / (b + c + 1)) ≤
      Cbc * (τ (n + 1)) ^ ((b + c) / (b + c + 1))) :
    ∃ C₃ > 0, ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ ((b + c + 1) / (b + c - a)) ≤ τ (k + 1) := by
  have hbc : 0 < b + c := lt_trans ha_pos habc
  have hba : 0 < b + c - a := sub_pos.mpr habc
  set D : ℝ := b + c + 1
  have hD_pos : 0 < D := by dsimp [D]; linarith
  set A : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), (τ i) ^ (a / D)
  have hA_zero : A 0 = 0 := by
    dsimp [A]
    rw [Finset.sum_singleton, hτ_zero, Real.zero_rpow (div_pos ha_pos hD_pos).ne']
  have hA_succ : ∀ k, A (k + 1) = A k + (τ (k + 1)) ^ (a / D) := fun k ↦
    Finset.sum_range_succ _ (k + 1)
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun k ↦ by
    rw [hA_succ k]
    linarith [Real.rpow_nonneg (hτ_nn (k + 1)) (a / D)]
  have hA_pos : ∀ k ≥ 1, 0 < A k := fun k hk ↦ by
    have hA1 : 0 < A 1 := by
      rw [hA_succ 0, hA_zero, zero_add]
      exact Real.rpow_pos_of_pos (hτ_pos 1 le_rfl) _
    exact lt_of_lt_of_le hA1 (hA_mono hk)
  set r : ℝ := a / (b + c)
  have hr_pos : 0 < r := div_pos ha_pos hbc
  have hr_lt : r < 1 := (div_lt_one hbc).mpr habc
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  have hrec : ∀ k ≥ 1, Cbc ^ (-r) ≤ (A k) ^ (-r) * (A (k + 2) - A k) := by
    intro k hk
    have hAk : 0 < A k := hA_pos k hk
    have hpow := Real.rpow_le_rpow hAk.le (hH (k + 1)) hr_pos.le
    rw [Real.mul_rpow hCbc_pos.le (Real.rpow_nonneg (hτ_nn (k + 2)) _),
      ← Real.rpow_mul (hτ_nn (k + 2)),
      show (b + c) / D * r = a / D by dsimp [r]; field_simp [hbc.ne', hD_pos.ne']] at hpow
    have hdiff : (τ (k + 2)) ^ (a / D) ≤ A (k + 2) - A k := by
      have h1 : A (k + 2) - A (k + 1) = (τ (k + 2)) ^ (a / D) := by rw [hA_succ (k + 1)]; ring
      linarith [hA_mono (Nat.le_succ k)]
    have hpow2 : (A k) ^ r ≤ Cbc ^ r * (A (k + 2) - A k) :=
      hpow.trans (mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg hCbc_pos.le r))
    have hmul := mul_le_mul_of_nonneg_left hpow2
      (mul_pos (Real.rpow_pos_of_pos hAk (-r)) (Real.rpow_pos_of_pos hCbc_pos (-r))).le
    rw [show (A k) ^ (-r) * Cbc ^ (-r) * (A k) ^ r =
          Cbc ^ (-r) * ((A k) ^ (-r) * (A k) ^ r) by ring,
      show (A k) ^ (-r) * Cbc ^ (-r) * (Cbc ^ r * (A (k + 2) - A k)) =
          (A k) ^ (-r) * (Cbc ^ (-r) * Cbc ^ r) * (A (k + 2) - A k) by ring,
      ← Real.rpow_add hAk, ← Real.rpow_add hCbc_pos, neg_add_cancel, Real.rpow_zero,
      Real.rpow_zero, mul_one, mul_one] at hmul
    exact hmul
  obtain ⟨C₄, hC₄_pos, htele⟩ :=
    partialSum_step_lower hr_pos hr_lt hCbc_pos hA_zero hA_mono hA_pos hrec
  set α : ℝ := D / (b + c - a)
  have hα_pos : 0 < α := div_pos hD_pos hba
  set Ctilde : ℝ := (C₄ / Cbc ^ (1 - r)) ^ α
  have hCtilde_pos : 0 < Ctilde :=
    Real.rpow_pos_of_pos (div_pos hC₄_pos (Real.rpow_pos_of_pos hCbc_pos _)) _
  have heven : ∀ m : ℕ, Ctilde * (m : ℝ) ^ α ≤ τ (2 * m + 2) := by
    intro m
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hτ_nn i) _) (hH (2 * m + 1)) h1r.le
    rw [Real.mul_rpow hCbc_pos.le (Real.rpow_nonneg (hτ_nn (2 * m + 2)) _),
      ← Real.rpow_mul (hτ_nn (2 * m + 2)),
      show (b + c) / D * (1 - r) = (b + c - a) / D by dsimp [r]; field_simp [hbc.ne', hD_pos.ne']]
      at hpow
    have hCbc1r : 0 < Cbc ^ (1 - r) := Real.rpow_pos_of_pos hCbc_pos _
    have hdiv : C₄ / Cbc ^ (1 - r) * (m : ℝ) ≤ (τ (2 * m + 2)) ^ ((b + c - a) / D) := by
      rw [show C₄ / Cbc ^ (1 - r) * (m : ℝ) = (m : ℝ) * C₄ / Cbc ^ (1 - r) by ring]
      exact (div_le_iff₀' hCbc1r).mpr ((htele m).trans hpow)
    have hfinal := Real.rpow_le_rpow
      (mul_nonneg (div_pos hC₄_pos hCbc1r).le (Nat.cast_nonneg m)) hdiv hα_pos.le
    rw [Real.mul_rpow (div_pos hC₄_pos hCbc1r).le (Nat.cast_nonneg m),
      ← Real.rpow_mul (hτ_nn (2 * m + 2)),
      show (b + c - a) / D * α = 1 by dsimp [α]; field_simp [hba.ne', hD_pos.ne'],
      Real.rpow_one] at hfinal
    exact hfinal
  set C₃ : ℝ := min (Ctilde * ((1 / 4 : ℝ) ^ α)) (min (τ 2) (τ 3 / (2 : ℝ) ^ α))
  have hC₃_pos : 0 < C₃ :=
    lt_min (mul_pos hCtilde_pos (Real.rpow_pos_of_pos (by norm_num) _))
      (lt_min (hτ_pos 2 (by omega))
        (div_pos (hτ_pos 3 (by omega)) (Real.rpow_pos_of_pos (by norm_num) _)))
  refine ⟨C₃, hC₃_pos, fun k hk ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    exact (min_le_right _ _).trans (min_le_left _ _)
  by_cases hk2 : k = 2
  · subst hk2
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    simpa only [Nat.cast_ofNat] using
      (le_div_iff₀ h2pos).mp ((min_le_right _ _).trans (min_le_right _ _))
  set m : ℕ := (k - 1) / 2
  have hm_le : 2 * m + 2 ≤ k + 1 := by omega
  have hk4 : (1 / 4 : ℝ) * (k : ℝ) ≤ (m : ℝ) := by
    have hcast : (k : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast (show k ≤ 4 * m by omega)
    linarith
  have hpow_m : ((1 / 4 : ℝ) ^ α) * (k : ℝ) ^ α ≤ (m : ℝ) ^ α := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
    exact Real.rpow_le_rpow (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hk4 hα_pos.le
  calc
    C₃ * (k : ℝ) ^ α ≤ (Ctilde * (1 / 4 : ℝ) ^ α) * (k : ℝ) ^ α :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    _ = Ctilde * ((1 / 4 : ℝ) ^ α * (k : ℝ) ^ α) := by ring
    _ ≤ Ctilde * (m : ℝ) ^ α := mul_le_mul_of_nonneg_left hpow_m hCtilde_pos.le
    _ ≤ τ (2 * m + 2) := heven m
    _ ≤ τ (k + 1) := hτ_mono hm_le

end Helpers

public section

/-- Continuous nonlinear Gronwall lower bound for the closed-loop time-scaling function `τ`:
if `lam` is continuous and positive on `[t₀, ∞)`, `τ(t) = q^(-q) (t₀ + ∫_{t₀}^t lam(r)^(1/q) dr)^q`,
and `∫_{t₀}^t τ(r)^a lam(r)^(-b) dr ≤ C₀` for all `t ≥ t₀` with `0 ≤ a < b`, then `τ(t)` grows at
least as `C₁ (t - t₀)^((q b + 1) / (b - a))` for some `C₁ > 0`. -/
theorem lower_bound_timeScale_of_integral_le {t₀ q a b C₀ : ℝ} {lam τ : ℝ → ℝ}
    (ht₀ : 0 ≤ t₀) (hq : 0 < q) (hC₀ : 0 < C₀) (ha : 0 ≤ a) (hab : a < b)
    (hlam_cont : ContinuousOn lam (Set.Ici t₀))
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t)
    (hτ_eq : ∀ t ≥ t₀, τ t = (1 / q ^ q) * (t₀ + ∫ r in t₀..t, (lam r) ^ (1 / q)) ^ q)
    (hint : ∀ t ≥ t₀, ∫ r in t₀..t, (τ r) ^ a * (lam r) ^ (-b) ≤ C₀) :
    ∃ C₁ > 0, ∀ t ≥ t₀, C₁ * (t - t₀) ^ ((q * b + 1) / (b - a)) ≤ τ t := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  set P : ℝ := q * b + 1
  have hP_pos : 0 < P := by dsimp [P]; positivity
  have hlam_rpow_cont : ContinuousOn (fun r ↦ (lam r) ^ (1 / q)) (Set.Ici t₀) :=
    hlam_cont.rpow_const fun r hr ↦ Or.inl (hlam_pos r hr).ne'
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := by
    refine ContinuousOn.congr ?_ (fun t ht ↦ hτ_eq t ht)
    exact continuousOn_const.mul
      ((continuousOn_const.add (continuousOn_primitive_Ici hlam_rpow_cont)).rpow_const
        fun _ _ ↦ Or.inr hq.le)
  have hτ_nn : ∀ t ≥ t₀, 0 ≤ τ t := fun t ht ↦ by
    rw [hτ_eq t ht]
    have hint_nn : 0 ≤ ∫ r in t₀..t, (lam r) ^ (1 / q) :=
      intervalIntegral.integral_nonneg ht fun r hr ↦ Real.rpow_nonneg (hlam_pos r hr.1).le _
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg ht₀ hint_nn) q)
  have hτ_pos : ∀ t > t₀, 0 < τ t := fun t ht ↦ by
    rw [hτ_eq t ht.le]
    have hint_pos : 0 < ∫ r in t₀..t, (lam r) ^ (1 / q) :=
      intervalIntegral.integral_pos ht (hlam_rpow_cont.mono Set.Icc_subset_Ici_self)
        (fun r hr ↦ Real.rpow_nonneg (hlam_pos r hr.1.le).le _)
        ⟨t, ⟨ht.le, le_rfl⟩, Real.rpow_pos_of_pos (hlam_pos t ht.le) _⟩
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) q)
  set Cqb : ℝ := (C₀ * q ^ (q * b)) ^ (1 / P)
  have hCqb_pos : 0 < Cqb :=
    Real.rpow_pos_of_pos (mul_pos hC₀ (Real.rpow_pos_of_pos hq (q * b))) _
  have hmaster : ∀ t ≥ t₀, ∫ r in t₀..t, (τ r) ^ (a / P) ≤ Cqb * (τ t) ^ (b / P) :=
    holder_timeScale ht₀ hq hC₀ ha hab hlam_cont hlam_pos hτ_eq hint hτ_cont hτ_nn
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine ⟨(Cqb⁻¹) ^ (P / b), Real.rpow_pos_of_pos (inv_pos.mpr hCqb_pos) _, fun t ht ↦ ?_⟩
    have hm := hmaster t ht
    simp only [zero_div, Real.rpow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      sub_zero] at hm ⊢
    have h1 : Cqb⁻¹ * (t - t₀) ≤ (τ t) ^ (b / P) := (inv_mul_le_iff₀ hCqb_pos).mpr hm
    have h2 := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hCqb_pos.le) (sub_nonneg.mpr ht))
      h1 (show 0 ≤ P / b by positivity)
    rw [Real.mul_rpow (inv_nonneg.mpr hCqb_pos.le) (sub_nonneg.mpr ht),
      ← Real.rpow_mul (hτ_nn t ht),
      show b / P * (P / b) = 1 by field_simp [hb.ne', hP_pos.ne'], Real.rpow_one] at h2
    exact h2
  · exact lower_bound_timeScale_pos hq ha_pos hab hCqb_pos hτ_cont hτ_nn hτ_pos hmaster

/-- Discrete nonlinear Gronwall lower bound for partial sums `τ` of a positive step-size sequence
`lam`: if `τ 0 = 0`, `τ (k + 1) = τ k + lam k`, and `∑' k, (τ k)^a (lam k)^(-b) (lam (k + 1))^(-c)
≤ C₂` with `a, b, c ≥ 0` and `a < b + c`, then `τ (k + 1)` grows at least as
`C₃ k^((b + c + 1) / (b + c - a))` for all `k ≥ 1` and some `C₃ > 0`. -/
theorem lower_bound_partialSum_of_summable {a b c C₂ : ℝ} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (hC₂ : 0 < C₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a < b + c)
    (hsum : Summable (fun k ↦ (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c)))
    (hle : ∑' k, (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c) ≤ C₂) :
    ∃ C₃ > 0, ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ ((b + c + 1) / (b + c - a)) ≤ τ (k + 1) := by
  have hbc : 0 < b + c := lt_of_le_of_lt ha habc
  set D : ℝ := b + c + 1
  have hD_pos : 0 < D := by dsimp [D]; linarith
  have hτ_sum : ∀ n, τ n = ∑ i ∈ Finset.range n, lam i := by
    intro n
    induction n with
    | zero => simpa using hτ_zero
    | succ n ih => rw [hτ_succ, ih, Finset.sum_range_succ]
  have hτ_nn : ∀ n, 0 ≤ τ n := fun n ↦ by
    rw [hτ_sum n]
    exact Finset.sum_nonneg fun i _ ↦ (hlam_pos i).le
  have hτ_pos : ∀ n ≥ 1, 0 < τ n := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hτ_succ m]
    linarith [hτ_nn m, hlam_pos m]
  have hτ_mono : Monotone τ := monotone_nat_of_le_succ fun n ↦ by
    rw [hτ_succ n]
    linarith [hlam_pos n]
  have hH := holder_partialSum hlam_pos hτ_succ hC₂ ha hb hc habc hsum hle hτ_sum hτ_nn
  set Cbc : ℝ := C₂ ^ (1 / D)
  have hCbc_pos : 0 < Cbc := Real.rpow_pos_of_pos hC₂ _
  rcases ha.eq_or_lt with rfl | ha_pos
  · refine ⟨(Cbc⁻¹) ^ (D / (b + c)), Real.rpow_pos_of_pos (inv_pos.mpr hCbc_pos) _, fun k _ ↦ ?_⟩
    have hm := hH k
    simp only [zero_div, Real.rpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, sub_zero] at hm ⊢
    have h1 : Cbc⁻¹ * (k : ℝ) ≤ (τ (k + 1)) ^ ((b + c) / D) := (inv_mul_le_iff₀ hCbc_pos).mpr hm
    have h2 := Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hCbc_pos.le) (Nat.cast_nonneg k))
      h1 (div_pos hD_pos hbc).le
    rw [Real.mul_rpow (inv_nonneg.mpr hCbc_pos.le) (Nat.cast_nonneg k),
      ← Real.rpow_mul (hτ_nn (k + 1)),
      show (b + c) / D * (D / (b + c)) = 1 by field_simp [hbc.ne', hD_pos.ne'],
      Real.rpow_one] at h2
    exact h2
  · exact lower_bound_partialSum_pos ha_pos habc hCbc_pos hτ_zero hτ_nn hτ_pos hτ_mono hH

/-- Discrete nonlinear Gronwall lower bound for partial sums `τ` of a positive step-size sequence
`lam` under summability of `(τ k)^a (lam k)^(-b) (lam (k + 1))^(-c)`, without naming an explicit
upper bound constant for the series. -/
theorem lower_bound_partialSum_of_summable' {a b c : ℝ} {lam τ : ℕ → ℝ}
    (hlam_pos : ∀ k, 0 < lam k)
    (hτ_zero : τ 0 = 0)
    (hτ_succ : ∀ k, τ (k + 1) = τ k + lam k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a < b + c)
    (hsum : Summable (fun k ↦ (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c))) :
    ∃ C₃ > 0, ∀ k ≥ (1 : ℕ), C₃ * (k : ℝ) ^ ((b + c + 1) / (b + c - a)) ≤ τ (k + 1) := by
  have hτ_nn : ∀ n, 0 ≤ τ n := by
    intro n
    induction n with
    | zero => rw [hτ_zero]
    | succ n ih => rw [hτ_succ]; linarith [hlam_pos n]
  have htsum_nn : 0 ≤ ∑' k, (τ k) ^ a * (lam k) ^ (-b) * (lam (k + 1)) ^ (-c) :=
    tsum_nonneg fun k ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (hτ_nn k) a)
        (Real.rpow_nonneg (hlam_pos k).le (-b)))
        (Real.rpow_nonneg (hlam_pos (k + 1)).le (-c))
  exact lower_bound_partialSum_of_summable hlam_pos hτ_zero hτ_succ
    (by linarith) ha hb hc habc hsum (le_add_of_nonneg_right zero_le_one)

/-- If `w` is a nonnegative sequence with divergent partial sums, `u` is nonnegative and antitone,
and `∑ k, w k * u k` converges, then `u k = o((∑_{i ≤ k} w i)⁻¹)` as `k → ∞`. -/
theorem isLittleO_inv_partialSum_of_antitone_summable {w u : ℕ → ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hu_nonneg : ∀ k, 0 ≤ u k) (hu_anti : Antitone u)
    (hw_div : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, w i) Filter.atTop Filter.atTop)
    (hsum : Summable (fun k ↦ w k * u k)) :
    u =o[Filter.atTop] (fun k ↦ (∑ i ∈ Finset.range (k + 1), w i)⁻¹) := by
  set S : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, w i
  set P : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, w i * u i
  set T : ℝ := ∑' k, w k * u k
  have hS_nn : ∀ n, 0 ≤ S n := fun n ↦ Finset.sum_nonneg fun i _ ↦ hw_nonneg i
  have hterm_nn : ∀ k, 0 ≤ w k * u k := fun k ↦ mul_nonneg (hw_nonneg k) (hu_nonneg k)
  have hT_nn : 0 ≤ T := tsum_nonneg hterm_nn
  have hP_le_T : ∀ n, P n ≤ T := fun n ↦ hsum.sum_le_tsum (Finset.range n) fun i _ ↦ hterm_nn i
  have huS_le_T : ∀ k, u k * S (k + 1) ≤ T := by
    intro k
    have hle : u k * S (k + 1) ≤ P (k + 1) := by
      dsimp [S, P]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_comm (u k)]
      exact mul_le_mul_of_nonneg_left (hu_anti hik) (hw_nonneg i)
    exact hle.trans (hP_le_T (k + 1))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hP_tendsto : Filter.Tendsto P Filter.atTop (𝓝 T) := hsum.hasSum.tendsto_sum_nat
  have hN_ev : ∀ᶠ n in Filter.atTop, T - c / 2 < P n :=
    (tendsto_order.1 hP_tendsto).1 (T - c / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hN_ev
  have hPN : T - P N ≤ c / 2 := by linarith [hN N le_rfl]
  have hS_div : Filter.Tendsto (fun k ↦ S (k + 1)) Filter.atTop Filter.atTop :=
    hw_div.comp (Filter.tendsto_add_atTop_nat 1)
  have hS_ev := hS_div.eventually_ge_atTop (max 1 (2 * T * S N / c))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hS_ev
  rw [Filter.eventually_atTop]
  refine ⟨max N M, fun k hk ↦ ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M ≤ k := le_trans (le_max_right _ _) hk
  have hSk_ge1 : 1 ≤ S (k + 1) := le_trans (le_max_left _ _) (hM k hkM)
  have hSk_pos : 0 < S (k + 1) := by linarith
  have hSk_ge2 : 2 * T * S N / c ≤ S (k + 1) := le_trans (le_max_right _ _) (hM k hkM)
  have hhead : u k * S N ≤ c / 2 := by
    have huk_le : u k ≤ T / S (k + 1) := (le_div_iff₀ hSk_pos).mpr (huS_le_T k)
    have h1 : u k * S N ≤ (T / S (k + 1)) * S N :=
      mul_le_mul_of_nonneg_right huk_le (hS_nn N)
    have h2 : (T / S (k + 1)) * S N ≤ c / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hSk_pos]
      have h3 := (div_le_iff₀ hc).mp hSk_ge2
      linarith
    exact h1.trans h2
  have htail : u k * (S (k + 1) - S N) ≤ c / 2 := by
    have hNk1 : N ≤ k + 1 := Nat.le_succ_of_le hkN
    have hSdiff : S (k + 1) - S N = ∑ i ∈ Finset.Ico N (k + 1), w i := by
      dsimp [S]
      rw [← Finset.sum_range_add_sum_Ico _ hNk1, add_sub_cancel_left]
    have hPdiff : P (k + 1) - P N = ∑ i ∈ Finset.Ico N (k + 1), w i * u i := by
      dsimp [P]
      rw [← Finset.sum_range_add_sum_Ico _ hNk1, add_sub_cancel_left]
    have hle : u k * (S (k + 1) - S N) ≤ P (k + 1) - P N := by
      rw [hSdiff, hPdiff, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hi).2
      rw [mul_comm (u k)]
      exact mul_le_mul_of_nonneg_left (hu_anti hik) (hw_nonneg i)
    linarith [hP_le_T (k + 1), hPN]
  have hprod : u k * S (k + 1) ≤ c := by linarith
  rw [Real.norm_of_nonneg (hu_nonneg k), Real.norm_of_nonneg (inv_nonneg.mpr hSk_pos.le),
    ← div_eq_mul_inv, le_div_iff₀ hSk_pos]
  exact hprod

/-- Weighted Stolz–Cesàro average: if `w` is nonnegative with divergent partial sums and `a k → L`,
then `(∑_{i ≤ k} w i * a i) / (∑_{i ≤ k} w i) → L` as `k → ∞`. -/
theorem tendsto_weighted_cesaro_average {w a : ℕ → ℝ} {L : ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_div : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, w i) Filter.atTop Filter.atTop)
    (ha : Filter.Tendsto a Filter.atTop (𝓝 L)) :
    Filter.Tendsto
      (fun k ↦ (∑ i ∈ Finset.range (k + 1), w i * a i) / (∑ i ∈ Finset.range (k + 1), w i))
      Filter.atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have ha0 : Filter.Tendsto (fun i ↦ a i - L) Filter.atTop (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 ha
  have ho_term : (fun i ↦ w i * (a i - L)) =o[Filter.atTop] w := by
    have h1 := ((Asymptotics.isLittleO_one_iff ℝ).2 ha0).mul_isBigO
      (Asymptotics.isBigO_refl w Filter.atTop)
    simpa [mul_comm, one_mul] using h1
  have ho_sum := ho_term.sum_range hw_nonneg hw_div
  have ho_succ := ho_sum.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hdiv_zero : Filter.Tendsto
      (fun k ↦ (∑ i ∈ Finset.range (k + 1), w i * (a i - L)) /
        (∑ i ∈ Finset.range (k + 1), w i)) Filter.atTop (𝓝 0) :=
    ho_succ.tendsto_div_nhds_zero
  have hS_pos : ∀ᶠ k in Filter.atTop, 0 < ∑ i ∈ Finset.range (k + 1), w i :=
    (hw_div.comp (Filter.tendsto_add_atTop_nat 1)).eventually_gt_atTop 0
  refine hdiv_zero.congr' ?_
  filter_upwards [hS_pos] with k hk
  have hnum : ∑ i ∈ Finset.range (k + 1), w i * (a i - L) =
      (∑ i ∈ Finset.range (k + 1), w i * a i) - (∑ i ∈ Finset.range (k + 1), w i) * L := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hnum, sub_div, mul_div_cancel_left₀ L hk.ne']

/-- Continuous weighted ergodic averaging: if `γ > 0`, `τ` is positive and diverges to `+∞` on
`[t₀, ∞)` with continuous nonnegative right-derivative `τ'`, and `a` is continuous on `[t₀, ∞)`
with `a(t) → 0`, then `(γ / τ(t)^γ) ∫_{t₀}^t τ'(u) τ(u)^(γ - 1) a(u) du → 0` as `t → +∞`. -/
theorem tendsto_continuous_weighted_average_zero {t₀ γ : ℝ} {τ τ' a : ℝ → ℝ}
    (hγ : 0 < γ)
    (hτ_pos : ∀ t ≥ t₀, 0 < τ t)
    (hτ'_nonneg : ∀ t ≥ t₀, 0 ≤ τ' t)
    (hτ_deriv : ∀ t ≥ t₀, HasDerivWithinAt τ (τ' t) (Set.Ici t₀) t)
    (hτ'_cont : ContinuousOn τ' (Set.Ici t₀))
    (hτ_div : Filter.Tendsto τ Filter.atTop Filter.atTop)
    (ha_cont : ContinuousOn a (Set.Ici t₀))
    (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun t ↦ (γ / (τ t) ^ γ) * ∫ u in t₀..t, τ' u * (τ u) ^ (γ - 1) * a u)
      Filter.atTop (𝓝 0) := by
  have hτ_cont : ContinuousOn τ (Set.Ici t₀) := fun t ht ↦ (hτ_deriv t ht).continuousWithinAt
  set w : ℝ → ℝ := fun u ↦ τ' u * (τ u) ^ (γ - 1)
  have hw_cont : ContinuousOn w (Set.Ici t₀) :=
    hτ'_cont.mul (hτ_cont.rpow_const fun u hu ↦ Or.inl (hτ_pos u hu).ne')
  have hw_nn : ∀ u ≥ t₀, 0 ≤ w u := fun u hu ↦
    mul_nonneg (hτ'_nonneg u hu) (Real.rpow_nonneg (hτ_pos u hu).le _)
  have hwa_cont : ContinuousOn (fun u ↦ w u * a u) (Set.Ici t₀) := hw_cont.mul ha_cont
  have hw_int : ∀ T t, t₀ ≤ T → T ≤ t →
      γ * ∫ u in T..t, w u = (τ t) ^ γ - (τ T) ^ γ := by
    intro T t hT hTt
    have hIcc_sub : Set.Icc T t ⊆ Set.Ici t₀ := fun u hu ↦ le_trans hT hu.1
    have hF_cont : ContinuousOn (fun u ↦ (τ u) ^ γ) (Set.Icc T t) :=
      (hτ_cont.mono hIcc_sub).rpow_const fun u hu ↦ Or.inl (hτ_pos u (hIcc_sub hu)).ne'
    have hF_deriv : ∀ u ∈ Set.Ioo T t,
        HasDerivWithinAt (fun x ↦ (τ x) ^ γ) (γ * w u) (Set.Ioi u) u := by
      intro u hu
      have hu0 : t₀ ≤ u := le_trans hT hu.1.le
      have hτu : HasDerivWithinAt τ (τ' u) (Set.Ioi u) u :=
        (hτ_deriv u hu0).mono fun x hx ↦ le_trans hu0 (le_of_lt hx)
      have hrp := hτu.rpow_const (p := γ) (Or.inl (hτ_pos u hu0).ne')
      convert hrp using 1
      dsimp [w]
      ring
    have hint_w : IntervalIntegrable (fun u ↦ γ * w u) MeasureTheory.volume T t :=
      (continuousOn_const.mul (hw_cont.mono hIcc_sub)).intervalIntegrable_of_Icc hTt
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hTt hF_cont hF_deriv hint_w
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := (Metric.tendsto_atTop.1 ha_zero) (ε / 2) (half_pos hε)
  set T : ℝ := max t₀ T0
  have ht₀T : t₀ ≤ T := le_max_left _ _
  have hT0T : T0 ≤ T := le_max_right _ _
  set M : ℝ := |γ * ∫ u in t₀..T, w u * a u|
  have hτγ_div : Filter.Tendsto (fun t ↦ (τ t) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ).comp hτ_div
  have hM_zero : Filter.Tendsto (fun t ↦ M / (τ t) ^ γ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hτγ_div
  obtain ⟨T1, hT1⟩ := (Metric.tendsto_atTop.1 hM_zero) (ε / 2) (half_pos hε)
  refine ⟨max T T1, fun t ht ↦ ?_⟩
  have hTt : T ≤ t := le_trans (le_max_left _ _) ht
  have hT1t : T1 ≤ t := le_trans (le_max_right _ _) ht
  have ht₀t : t₀ ≤ t := le_trans ht₀T hTt
  have hτt_pos : 0 < (τ t) ^ γ := Real.rpow_pos_of_pos (hτ_pos t ht₀t) γ
  have hIcc_sub : Set.Icc T t ⊆ Set.Ici t₀ := fun u hu ↦ le_trans ht₀T hu.1
  have hsplit : ∫ u in t₀..t, w u * a u =
      (∫ u in t₀..T, w u * a u) + (∫ u in T..t, w u * a u) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hwa_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₀T)
      ((hwa_cont.mono hIcc_sub).intervalIntegrable_of_Icc hTt)).symm
  have htail_abs : |∫ u in T..t, w u * a u| ≤ (ε / 2) * ∫ u in T..t, w u := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := fun u ↦ w u * a u)
      (μ := MeasureTheory.volume) hTt
    have h2 : ∫ u in T..t, |w u * a u| ≤ ∫ u in T..t, (ε / 2) * w u := by
      refine intervalIntegral.integral_mono_on hTt
        (((hwa_cont.mono hIcc_sub).abs).intervalIntegrable_of_Icc hTt)
        ((continuousOn_const.mul (hw_cont.mono hIcc_sub)).intervalIntegrable_of_Icc hTt)
        fun u hu ↦ ?_
      have hau : |a u| < ε / 2 := by
        simpa [Real.dist_eq, sub_zero] using hT0 u (le_trans hT0T hu.1)
      rw [abs_mul, abs_of_nonneg (hw_nn u (hIcc_sub hu)), mul_comm]
      exact mul_le_mul_of_nonneg_right hau.le (hw_nn u (hIcc_sub hu))
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans h2
  have hM_bound : M / (τ t) ^ γ < ε / 2 := by
    have h := hT1 t hT1t
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) hτt_pos.le)] at h
    exact h
  have hγw_le : γ * ∫ u in T..t, w u ≤ (τ t) ^ γ := by
    rw [hw_int T t ht₀T hTt]
    linarith [Real.rpow_pos_of_pos (hτ_pos T ht₀T) γ]
  rw [Real.dist_eq, sub_zero]
  calc
    |(γ / (τ t) ^ γ) * ∫ u in t₀..t, w u * a u|
        = |(γ * ∫ u in t₀..T, w u * a u) / (τ t) ^ γ +
            (γ / (τ t) ^ γ) * ∫ u in T..t, w u * a u| := by
          rw [hsplit]
          congr 1
          ring
    _ ≤ |(γ * ∫ u in t₀..T, w u * a u) / (τ t) ^ γ| +
          |(γ / (τ t) ^ γ) * ∫ u in T..t, w u * a u| := abs_add_le _ _
    _ = M / (τ t) ^ γ + (γ / (τ t) ^ γ) * |∫ u in T..t, w u * a u| := by
          rw [abs_div, abs_of_pos hτt_pos, abs_mul (γ / (τ t) ^ γ),
            abs_of_pos (div_pos hγ hτt_pos)]
    _ ≤ M / (τ t) ^ γ + (γ / (τ t) ^ γ) * ((ε / 2) * ∫ u in T..t, w u) := by
          gcongr
    _ = M / (τ t) ^ γ + (ε / 2) * ((γ * ∫ u in T..t, w u) / (τ t) ^ γ) := by ring
    _ ≤ M / (τ t) ^ γ + (ε / 2) * 1 := by
          gcongr
          exact (div_le_one hτt_pos).mpr hγw_le
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

/-- If `u` is nonnegative and antitone on `[t₀, ∞)` and `t ↦ t * u(t)` is integrable on `[t₀, ∞)`,
then `u(t) = o(t⁻²)` as `t → +∞`. -/
theorem isLittleO_inv_sq_of_antitone_integrableOn {t₀ : ℝ} {u : ℝ → ℝ}
    (hu_nonneg : ∀ t ≥ t₀, 0 ≤ u t)
    (hu_anti : AntitoneOn u (Set.Ici t₀))
    (hint : MeasureTheory.IntegrableOn (fun t ↦ t * u t) (Set.Ici t₀)) :
    u =o[Filter.atTop] (fun t ↦ (t ^ 2)⁻¹) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have htail_zero : Filter.Tendsto
      (fun t : ℝ ↦ ∫ s in Set.Ici (t / 2), s * u s) Filter.atTop (𝓝 0) :=
    MeasureTheory.tendsto_integral_Ici_zero
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
  have htail_ev : ∀ᶠ t : ℝ in Filter.atTop, ∫ s in Set.Ici (t / 2), s * u s < c / 4 :=
    (tendsto_order.1 htail_zero).2 (c / 4) (by positivity)
  filter_upwards [htail_ev, Filter.eventually_ge_atTop (max (2 * t₀) 1)] with t htail ht
  have ht2_t₀ : t₀ ≤ t / 2 := by linarith [le_trans (le_max_left _ _) ht]
  have ht_ge1 : 1 ≤ t := le_trans (le_max_right _ _) ht
  have ht_pos : 0 < t := by linarith
  have ht2_pos : 0 < t / 2 := by linarith
  have ht2_lt : t / 2 ≤ t := by linarith
  have hsub_Ici : Set.Ici (t / 2) ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr ht2_t₀
  have hsub_Ioc : Set.Ioc (t / 2) t ⊆ Set.Ici (t / 2) := fun s hs ↦ le_of_lt hs.1
  have hint_Ici : MeasureTheory.IntegrableOn (fun s ↦ s * u s) (Set.Ici (t / 2)) :=
    hint.mono_set hsub_Ici
  have hint_Ioc : MeasureTheory.IntegrableOn (fun s ↦ s * u s) (Set.Ioc (t / 2) t) :=
    hint_Ici.mono_set hsub_Ioc
  have hconst_int : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (t / 2) * u t) (Set.Ioc (t / 2) t) :=
    MeasureTheory.integrableOn_const (by simp)
  have hmono1 : ∫ _ in Set.Ioc (t / 2) t, (t / 2) * u t ≤
      ∫ s in Set.Ioc (t / 2) t, s * u s := by
    refine MeasureTheory.setIntegral_mono_on hconst_int hint_Ioc measurableSet_Ioc fun s hs ↦ ?_
    have hs_t₀ : s ∈ Set.Ici t₀ := hsub_Ici (hsub_Ioc hs)
    have ht_t₀ : t ∈ Set.Ici t₀ := le_trans ht2_t₀ ht2_lt
    exact mul_le_mul (le_of_lt hs.1) (hu_anti hs_t₀ ht_t₀ hs.2) (hu_nonneg t ht_t₀)
      (le_of_lt (lt_trans ht2_pos hs.1))
  have hmono2 : ∫ s in Set.Ioc (t / 2) t, s * u s ≤ ∫ s in Set.Ici (t / 2), s * u s := by
    refine MeasureTheory.setIntegral_mono_set hint_Ici ?_ hsub_Ioc.eventuallySubset
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with s hs
    exact mul_nonneg (le_trans ht2_pos.le hs) (hu_nonneg s (hsub_Ici hs))
  have hconst_eval : ∫ _ in Set.Ioc (t / 2) t, (t / 2) * u t = (t ^ 2 / 4) * u t := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [hconst_eval] at hmono1
  have hbound : t ^ 2 * u t ≤ c := by linarith [hmono1.trans hmono2]
  rw [Real.norm_of_nonneg (hu_nonneg t (le_trans ht2_t₀ ht2_lt)),
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t)),
    ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos ht_pos), mul_comm]
  exact hbound

end

end Papers.arxiv_2301_00701
