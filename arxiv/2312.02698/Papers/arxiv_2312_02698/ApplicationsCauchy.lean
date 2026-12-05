module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2312_02698.NegativeOrder

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Complex Power Means of Cauchy Distributions

Formalization of Section 5.1 (`main.tex:767-841`, `thm:neg-Cauchy-unbiased`) of *Power means of
random variables and characterizations of distributions via fractional calculus*
(`arXiv:2312.02698`), together with the conditioning and integrability machinery shared with
Section 5.2 (`ApplicationsStudentT3`).

## Main declarations

- `expect_powerMean_cauchy_neg`: unbiasedness of the negative-order complex power mean
  `E[(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p)^{1/p}] = \mu + \sigma i + \alpha` for i.i.d.
  Cauchy random variables (`\alpha \in \mathbb{H}`, `-1 \le p < 0`, `n \ge 2`).
- `integrable_powerMean_real_shift_of_density_bound`,
  `expect_powerMean_real_shift_of_charFun_cpow`: integrability and conditioning identity for
  negative-order complex power means of i.i.d. real random variables shifted into `\mathbb{H}`.

## Source correspondence

- Theorem 5.1 (`main.tex:776-841`, `thm:neg-Cauchy-unbiased`): `expect_powerMean_cauchy_neg`.

## Proof adaptation notes

- In `main.tex:790`, the conditioning event for Theorem 5.1 is written as `\{X_1 \le M\}`, which
  fails to bound `\mathrm{Im}((X_1 + \alpha)^p)` away from `0` at the boundary `p = -1`;
  conditioning on `\{|X_1| \le M\}` keeps `[-M, M]` compact and handles all `-1 \le p < 0`.
- In `main.tex:799`, the prefactor is written as `i^{-1/p}` instead of `(-i)^{-1/p}` for
  `Z \in -\mathbb{H}`; the two signs cancel in the final evaluation.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### Shared analytic and conditioning helpers for Sections 5.1 and 5.2 -/

lemma aemeasurable_of_map_prob {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {ν : Measure α} [IsProbabilityMeasure ν]
    (h_atom : ∀ x : α, ν {x} = 0) {f : Ω → α}
    (hf : Measure.map f P = ν) : AEMeasurable f P := by
  by_contra h
  obtain rfl | hP := eq_or_ne P 0
  · rw [Measure.map_zero] at hf
    exact IsProbabilityMeasure.ne_zero ν hf.symm
  · rcases isEmpty_or_nonempty Ω with hΩ | hΩ
    · exact hP (Measure.eq_zero_of_isEmpty P)
    · have : Nonempty α := ⟨f hΩ.some⟩
      have hdir := Measure.map_of_not_aemeasurable_of_ne_zero h hP
      rw [hf] at hdir
      have h1 := congrArg (fun m : Measure α ↦ m {Classical.ofNonempty}) hdir
      simp [Measure.dirac_apply_of_mem (mem_singleton _), h_atom] at h1

lemma measurable_cpow_const_app (c : ℂ) : Measurable (fun z : ℂ ↦ z ^ c) := by
  by_cases hc : c = 0
  · subst hc; simp [measurable_const]
  · have heq :
        (fun z : ℂ ↦ z ^ c) = fun z : ℂ ↦ if z = 0 then 0 else Complex.exp (Complex.log z * c) := by
      ext z; by_cases hz : z = 0 <;> simp [hz, hc, Complex.cpow_def_of_ne_zero]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Complex.measurable_exp.comp (Complex.measurable_log.mul_const c))

lemma shift_mem_upperHalfPlane (x : ℝ) {α : ℂ} (hα : α ∈ upperHalfPlane) :
    (x : ℂ) + α ∈ upperHalfPlane := by
  simpa [mem_upperHalfPlane_iff] using mem_upperHalfPlane_iff.mp hα

private lemma neg_im_shift_cpow_compact_bound {M : ℝ} (hM : 0 < M) {α : ℂ}
    (hα : α ∈ upperHalfPlane) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    ∃ c > 0, ∀ x ∈ Icc (-M) M, c ≤ -(((x : ℂ) + α) ^ (p : ℂ)).im := by
  let f : ℝ → ℝ := fun y ↦ -(((y : ℂ) + α) ^ (p : ℂ)).im
  have hf_cont : Continuous f := by
    refine Continuous.neg (Complex.continuous_im.comp ?_)
    refine (Complex.continuous_ofReal.add continuous_const).cpow continuous_const fun y ↦ ?_
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inr (ne_of_gt (mem_upperHalfPlane_iff.mp (shift_mem_upperHalfPlane y hα))))
  have hne : (Icc (-M) M).Nonempty := ⟨0, by simp [hM.le]⟩
  obtain ⟨y₀, hy₀, hmin⟩ :=
    (isCompact_Icc : IsCompact (Icc (-M) M)).exists_isMinOn hne hf_cont.continuousOn
  have hpos : 0 < f y₀ := by
    have hlow :=
      cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane (shift_mem_upperHalfPlane y₀ hα) hp1 hp0
    exact neg_pos.mpr (mem_lowerHalfPlane_iff.mp hlow)
  exact ⟨f y₀, hpos, fun x hx ↦ hmin hx⟩

private lemma rotated_re_shift_cpow_bound {α : ℂ} (hα : α ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) :
    ∃ C > 0, ∀ x : ℝ,
      C * (1 + x ^ 2) ^ (p / 2) ≤
        (Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) * ((x : ℂ) + α) ^ (p : ℂ)).re := by
  let q : ℝ := -p
  have hq0 : 0 < q := neg_pos.mpr hp0
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hcos_pos : 0 < Real.cos (q * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  let K : ℝ := 2 * (1 + α.re ^ 2 + α.im ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨Real.cos (q * Real.pi / 2) * K ^ (p / 2), by positivity, fun x ↦ ?_⟩
  let z : ℂ := (x : ℂ) + α
  have hz0 : z ≠ 0 := ne_zero_of_mem_upperHalfPlane (shift_mem_upperHalfPlane x hα)
  obtain ⟨harg0, hargpi⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane (shift_mem_upperHalfPlane x hα)
  have h_re_eq :
      (Complex.exp (-I * ((p * Real.pi / 2 : ℝ) : ℂ)) * z ^ (p : ℂ)).re =
        ‖z‖ ^ p * Real.cos (z.arg * p - p * Real.pi / 2) := by
    rw [Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add, Complex.exp_re]
    have hre : (-I * ((p * Real.pi / 2 : ℝ) : ℂ) + Complex.log z * (p : ℂ)).re =
        Real.log ‖z‖ * p := by
      simp [Complex.mul_re, Complex.log_re]
    have him : (-I * ((p * Real.pi / 2 : ℝ) : ℂ) + Complex.log z * (p : ℂ)).im =
        z.arg * p - p * Real.pi / 2 := by
      simp [Complex.mul_im, Complex.log_im]; ring
    rw [hre, him, Real.rpow_def_of_pos (norm_pos_iff.mpr hz0)]
  have hnorm_sq : ‖z‖ ^ 2 ≤ K * (1 + x ^ 2) := by
    rw [Complex.sq_norm]
    have hnsq : Complex.normSq z = (x + α.re) ^ 2 + α.im ^ 2 := by
      simp [z, Complex.normSq_apply, sq]
    rw [hnsq]; dsimp [K]
    nlinarith [sq_nonneg (x - α.re), sq_nonneg x, sq_nonneg α.re, sq_nonneg α.im]
  have hnorm_le : ‖z‖ ≤ Real.sqrt K * (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_sq (norm_nonneg z)]
    calc
      Real.sqrt (‖z‖ ^ 2) ≤ Real.sqrt (K * (1 + x ^ 2)) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt K * Real.sqrt (1 + x ^ 2) := Real.sqrt_mul hK.le _
      _ = Real.sqrt K * (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hnorm_p : K ^ (p / 2) * (1 + x ^ 2) ^ (p / 2) ≤ ‖z‖ ^ p := by
    have h1 : (Real.sqrt K * (1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ p ≤ ‖z‖ ^ p :=
      Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz0) hnorm_le hp0.le
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _),
      Real.sqrt_eq_rpow, ← Real.rpow_mul hK.le, ← Real.rpow_mul (by positivity)] at h1
    have h2 : (1 / 2 : ℝ) * p = p / 2 := by ring
    rwa [h2] at h1
  have habs_ang : |z.arg * p - p * Real.pi / 2| ≤ q * Real.pi / 2 := by
    rw [abs_le]
    have h1 : z.arg * p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos harg0.le hp0.le
    have h2 : Real.pi * p ≤ z.arg * p := mul_le_mul_of_nonpos_right hargpi.le hp0.le
    constructor <;> dsimp [q] <;> linarith
  have hcos_ge : Real.cos (q * Real.pi / 2) ≤ Real.cos (z.arg * p - p * Real.pi / 2) := by
    rw [← Real.cos_abs (z.arg * p - p * Real.pi / 2)]
    have hle_pi : q * Real.pi / 2 ≤ Real.pi := by
      have : q / 2 ≤ 1 := by linarith
      calc
        q * Real.pi / 2 = (q / 2) * Real.pi := by ring
        _ ≤ 1 * Real.pi := mul_le_mul_of_nonneg_right this Real.pi_pos.le
        _ = Real.pi := one_mul _
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hle_pi habs_ang
  rw [h_re_eq]
  calc
    Real.cos (q * Real.pi / 2) * K ^ (p / 2) * (1 + x ^ 2) ^ (p / 2)
        = (K ^ (p / 2) * (1 + x ^ 2) ^ (p / 2)) * Real.cos (q * Real.pi / 2) := by ring
    _ ≤ ‖z‖ ^ p * Real.cos (z.arg * p - p * Real.pi / 2) :=
        mul_le_mul hnorm_p hcos_ge hcos_pos.le (Real.rpow_nonneg (norm_nonneg _) _)

private lemma neg_im_shift_cpow_inv_bound {α : ℂ} (hα : α ∈ upperHalfPlane) :
    ∃ C > 0, ∀ x : ℝ,
      C * (1 + x ^ 2) ^ (-1 : ℝ) ≤ -(((x : ℂ) + α) ^ ((-1 : ℝ) : ℂ)).im := by
  have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
  let K : ℝ := 2 * (1 + α.re ^ 2 + α.im ^ 2)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨α.im / K, by positivity, fun x ↦ ?_⟩
  have hinv : ((x : ℂ) + α) ^ ((-1 : ℝ) : ℂ) = ((x : ℂ) + α)⁻¹ := by
    simpa using Complex.cpow_neg_one ((x : ℂ) + α)
  rw [hinv, Complex.inv_im]
  have him : ((x : ℂ) + α).im = α.im := by simp
  have hnsq : Complex.normSq ((x : ℂ) + α) = (x + α.re) ^ 2 + α.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [him, hnsq, Real.rpow_neg_one]
  have hnsq_pos : 0 < (x + α.re) ^ 2 + α.im ^ 2 := by positivity
  have hnsq_le : (x + α.re) ^ 2 + α.im ^ 2 ≤ K * (1 + x ^ 2) := by
    dsimp [K]; nlinarith [sq_nonneg (x - α.re), sq_nonneg x, sq_nonneg α.re, sq_nonneg α.im]
  have hle : α.im / (K * (1 + x ^ 2)) ≤ α.im / ((x + α.re) ^ 2 + α.im ^ 2) :=
    div_le_div_of_nonneg_left hα_pos.le hnsq_pos hnsq_le
  have heq : α.im / K * (1 + x ^ 2)⁻¹ = α.im / (K * (1 + x ^ 2)) := by field_simp [hK.ne']
  rw [heq, neg_div, neg_neg]
  exact hle

private lemma finset_prod_rpow_nonneg_app {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma norm_powerMean_real_shift_le_prod_lt_neg_one
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {α : ℂ} (hα : α ∈ upperHalfPlane) :
    ∃ C > 0, ∀ x : Fin n → ℝ,
      ‖complexPowerMean p (fun j ↦ (x j : ℂ) + α)‖ ≤
        C * ∏ j : Fin n, (1 + x j ^ 2) ^ (1 / (2 * (n : ℝ))) := by
  obtain ⟨c₀, hc₀, hbound⟩ := rotated_re_shift_cpow_bound hα hp1 hp0
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have h1p_neg : 1 / p < 0 := one_div_neg.mpr hp0
  refine ⟨c₀ ^ (1 / p), Real.rpow_pos_of_pos hc₀ _, fun x ↦ ?_⟩
  rw [complexPowerMean_of_ne_zero hp0.ne, norm_cpow_ofReal (one_div_ne_zero hp0.ne)]
  let w : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((x j : ℂ) + α) ^ (p : ℂ)
  let rot : ℂ := Complex.exp (-I * ((p * π / 2 : ℝ) : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    simp [rot, Complex.norm_exp, Complex.mul_re]
  have hw_re_ge : c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ))) ≤ (rot * w).re := by
    have hsum_eq : (rot * w).re =
        (1 / (n : ℝ)) * ∑ j : Fin n, (rot * ((x j : ℂ) + α) ^ (p : ℂ)).re := by
      dsimp [w]
      have hmul : rot * (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((x j : ℂ) + α) ^ (p : ℂ)) =
          ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, rot * ((x j : ℂ) + α) ^ (p : ℂ) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, Complex.re_ofReal_mul, Complex.re_sum]
    rw [hsum_eq]
    have hw_sum : ∑ j : Fin n, (1 / (n : ℝ)) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_rpos.ne']
    have hamgm :
        ∏ j : Fin n, (c₀ * (1 + x j ^ 2) ^ (p / 2)) ^ (1 / (n : ℝ)) ≤
          ∑ j : Fin n, (1 / (n : ℝ)) * (c₀ * (1 + x j ^ 2) ^ (p / 2)) :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n ↦ (1 / (n : ℝ))) (fun j ↦ c₀ * (1 + x j ^ 2) ^ (p / 2))
        (fun _ _ ↦ by positivity) hw_sum (fun j _ ↦ by positivity)
    have hprod_eq :
        (∏ j : Fin n, (c₀ * (1 + x j ^ 2) ^ (p / 2)) ^ (1 / (n : ℝ))) =
          c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ))) := by
      have hterm : ∀ j : Fin n,
          (c₀ * (1 + x j ^ 2) ^ (p / 2)) ^ (1 / (n : ℝ)) =
            c₀ ^ (1 / (n : ℝ)) * (1 + x j ^ 2) ^ (p / (2 * (n : ℝ))) := by
        intro j
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le,
        one_div_mul_cancel hn_rpos.ne', Real.rpow_one]
    rw [hprod_eq] at hamgm
    calc
      c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ)))
          ≤ ∑ j : Fin n, (1 / (n : ℝ)) * (c₀ * (1 + x j ^ 2) ^ (p / 2)) := hamgm
      _ ≤ ∑ j : Fin n, (1 / (n : ℝ)) * (rot * ((x j : ℂ) + α) ^ (p : ℂ)).re := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hbound (x j)) (by positivity)
      _ = (1 / (n : ℝ)) * ∑ j : Fin n, (rot * ((x j : ℂ) + α) ^ (p : ℂ)).re := by
          rw [Finset.mul_sum]
  have hprod_pos : 0 < c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ))) :=
    mul_pos hc₀ (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by positivity) _)
  have hw_norm_ge : c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ))) ≤ ‖w‖ := by
    calc
      c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ)))
          ≤ (rot * w).re := hw_re_ge
      _ ≤ ‖rot * w‖ := Complex.re_le_norm _
      _ = ‖w‖ := by rw [norm_mul, hrot_norm, one_mul]
  calc
    ‖w‖ ^ (1 / p) ≤ (c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (p / (2 * (n : ℝ)))) ^ (1 / p) :=
      Real.rpow_le_rpow_of_nonpos hprod_pos hw_norm_ge h1p_neg.le
    _ = c₀ ^ (1 / p) * ∏ j : Fin n, (1 + x j ^ 2) ^ (1 / (2 * (n : ℝ))) := by
      rw [Real.mul_rpow hc₀.le (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (by positivity) _),
        finset_prod_rpow_nonneg_app _ (fun j _ ↦ Real.rpow_nonneg (by positivity) _)]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hp0.ne, hn_rpos.ne']

private lemma norm_powerMean_real_shift_le_prod_neg_one
    {n : ℕ} (hn : 3 ≤ n) {α : ℂ} (hα : α ∈ upperHalfPlane) :
    ∃ C > 0, ∀ x : Fin n → ℝ,
      ‖complexPowerMean (-1) (fun j ↦ (x j : ℂ) + α)‖ ≤
        C * ∏ j : Fin n, (1 + x j ^ 2) ^ (1 / (n : ℝ)) := by
  obtain ⟨c₀, hc₀, hbound⟩ := neg_im_shift_cpow_inv_bound hα
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  refine ⟨c₀⁻¹, inv_pos.mpr hc₀, fun x ↦ ?_⟩
  rw [complexPowerMean_of_ne_zero (by norm_num), norm_cpow_ofReal (by norm_num)]
  have h1p : (1 / (-1 : ℝ)) = -1 := by norm_num
  rw [h1p, Real.rpow_neg_one]
  let w : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((x j : ℂ) + α) ^ ((-1 : ℝ) : ℂ)
  have hw_im_ge : c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ))) ≤ -w.im := by
    have hsum_eq : -w.im =
        (1 / (n : ℝ)) * ∑ j : Fin n, -(((x j : ℂ) + α) ^ ((-1 : ℝ) : ℂ)).im := by
      simp [w, Complex.mul_im, Finset.mul_sum]
    rw [hsum_eq]
    have hw_sum : ∑ j : Fin n, (1 / (n : ℝ)) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_rpos.ne']
    have hamgm :
        ∏ j : Fin n, (c₀ * (1 + x j ^ 2) ^ (-1 : ℝ)) ^ (1 / (n : ℝ)) ≤
          ∑ j : Fin n, (1 / (n : ℝ)) * (c₀ * (1 + x j ^ 2) ^ (-1 : ℝ)) :=
      Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n ↦ (1 / (n : ℝ))) (fun j ↦ c₀ * (1 + x j ^ 2) ^ (-1 : ℝ))
        (fun _ _ ↦ by positivity) hw_sum (fun j _ ↦ by positivity)
    have hprod_eq :
        (∏ j : Fin n, (c₀ * (1 + x j ^ 2) ^ (-1 : ℝ)) ^ (1 / (n : ℝ))) =
          c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ))) := by
      have hterm : ∀ j : Fin n,
          (c₀ * (1 + x j ^ 2) ^ (-1 : ℝ)) ^ (1 / (n : ℝ)) =
            c₀ ^ (1 / (n : ℝ)) * (1 + x j ^ 2) ^ (-(1 / (n : ℝ))) := by
        intro j
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity)]
        congr 2; ring
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le,
        one_div_mul_cancel hn_rpos.ne', Real.rpow_one]
    rw [hprod_eq] at hamgm
    calc
      c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ)))
          ≤ ∑ j : Fin n, (1 / (n : ℝ)) * (c₀ * (1 + x j ^ 2) ^ (-1 : ℝ)) := hamgm
      _ ≤ ∑ j : Fin n, (1 / (n : ℝ)) * -(((x j : ℂ) + α) ^ ((-1 : ℝ) : ℂ)).im := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hbound (x j)) (by positivity)
      _ = (1 / (n : ℝ)) * ∑ j : Fin n, -(((x j : ℂ) + α) ^ ((-1 : ℝ) : ℂ)).im := by
          rw [Finset.mul_sum]
  have hprod_pos : 0 < c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ))) :=
    mul_pos hc₀ (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (by positivity) _)
  have hw_norm_ge : c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ))) ≤ ‖w‖ :=
    hw_im_ge.trans ((neg_le_abs w.im).trans (Complex.abs_im_le_norm w))
  calc
    ‖w‖⁻¹ ≤ (c₀ * ∏ j : Fin n, (1 + x j ^ 2) ^ (-(1 / (n : ℝ))))⁻¹ :=
      inv_anti₀ hprod_pos hw_norm_ge
    _ = c₀⁻¹ * ∏ j : Fin n, (1 + x j ^ 2) ^ (1 / (n : ℝ)) := by
      rw [mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_neg (by positivity), neg_neg]

private lemma norm_powerMean_two_neg_one_le {α : ℂ} (hα : α ∈ upperHalfPlane) (x y : ℝ) :
    ‖complexPowerMean (-1) (fun j : Fin 2 ↦ (if j = 0 then (x : ℂ) + α else (y : ℂ) + α))‖ ≤
      ((1 + |α.re| + α.im) ^ 2 * (1 + 2 * |α.re| + 2 * α.im) / α.im) *
        ((1 + |x|) * (1 + |y|) / (1 + |x + y|)) := by
  have hα_pos : 0 < α.im := mem_upperHalfPlane_iff.mp hα
  rw [complexPowerMean_of_ne_zero (by norm_num)]
  have h1p : ((1 / (-1 : ℝ) : ℝ) : ℂ) = (-1 : ℂ) := by norm_num
  rw [h1p, Complex.cpow_neg_one, Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
  have hp_neg1 : ∀ z : ℂ, z ^ ((-1 : ℝ) : ℂ) = z⁻¹ := fun z ↦ by
    simpa using Complex.cpow_neg_one z
  rw [hp_neg1, hp_neg1]
  have hz1 : (x : ℂ) + α ≠ 0 := ne_zero_of_mem_upperHalfPlane (shift_mem_upperHalfPlane x hα)
  have hz2 : (y : ℂ) + α ≠ 0 := ne_zero_of_mem_upperHalfPlane (shift_mem_upperHalfPlane y hα)
  have hsum_ne : (x : ℂ) + α + ((y : ℂ) + α) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    linarith
  have h_alg :
      (((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ) * (((x : ℂ) + α)⁻¹ + ((y : ℂ) + α)⁻¹))⁻¹ =
        (2 : ℂ) * ((x : ℂ) + α) * ((y : ℂ) + α) / ((x : ℂ) + α + ((y : ℂ) + α)) := by
    have h2 : (((1 / ((2 : ℕ) : ℝ) : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by push_cast; norm_num
    rw [h2, inv_add_inv hz1 hz2]
    field_simp [hz1, hz2, hsum_ne]
  rw [h_alg, norm_div, norm_mul, norm_mul]
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hnx : ‖(x : ℂ) + α‖ ≤ (1 + |α.re| + α.im) * (1 + |x|) := by
    have h1 : ‖(x : ℂ) + α‖ ≤ |x| + (|α.re| + α.im) := by
      calc
        ‖(x : ℂ) + α‖ ≤ ‖(x : ℂ)‖ + ‖α‖ := norm_add_le _ _
        _ ≤ |x| + (|α.re| + |α.im|) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact Complex.norm_le_abs_re_add_abs_im α
        _ = |x| + (|α.re| + α.im) := by rw [abs_of_pos hα_pos]
    nlinarith [abs_nonneg x, abs_nonneg α.re]
  have hny : ‖(y : ℂ) + α‖ ≤ (1 + |α.re| + α.im) * (1 + |y|) := by
    have h1 : ‖(y : ℂ) + α‖ ≤ |y| + (|α.re| + α.im) := by
      calc
        ‖(y : ℂ) + α‖ ≤ ‖(y : ℂ)‖ + ‖α‖ := norm_add_le _ _
        _ ≤ |y| + (|α.re| + |α.im|) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact Complex.norm_le_abs_re_add_abs_im α
        _ = |y| + (|α.re| + α.im) := by rw [abs_of_pos hα_pos]
    nlinarith [abs_nonneg y, abs_nonneg α.re]
  have hden : 2 * α.im * (1 + |x + y|) / (1 + 2 * |α.re| + 2 * α.im) ≤
      ‖(x : ℂ) + α + ((y : ℂ) + α)‖ := by
    have him_ge : 2 * α.im ≤ ‖(x : ℂ) + α + ((y : ℂ) + α)‖ := by
      have him : ((x : ℂ) + α + ((y : ℂ) + α)).im = 2 * α.im := by simp; ring
      rw [← him]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hre_ge : |x + y| - 2 * |α.re| ≤ ‖(x : ℂ) + α + ((y : ℂ) + α)‖ := by
      have hre : ((x : ℂ) + α + ((y : ℂ) + α)).re = x + y + 2 * α.re := by simp; ring
      have h1 : |x + y + 2 * α.re| ≤ ‖(x : ℂ) + α + ((y : ℂ) + α)‖ := by
        rw [← hre]
        exact Complex.abs_re_le_norm _
      have h2 : |x + y| ≤ |x + y + 2 * α.re| + |2 * α.re| := by
        simpa [sub_add_cancel] using abs_add_le (x + y + 2 * α.re) (-(2 * α.re))
      have h3 : |2 * α.re| = 2 * |α.re| := by rw [abs_mul, abs_of_pos two_pos]
      linarith
    have hpos_den : 0 < 1 + 2 * |α.re| + 2 * α.im := by positivity
    rw [div_le_iff₀ hpos_den]
    nlinarith [abs_nonneg (x + y), abs_nonneg α.re]
  rw [hnorm2]
  have hden_pos : 0 < 2 * α.im * (1 + |x + y|) / (1 + 2 * |α.re| + 2 * α.im) := by
    have : 0 < 1 + |x + y| := by positivity
    have : 0 < 1 + 2 * |α.re| + 2 * α.im := by positivity
    positivity
  have hnum_le : 2 * ‖(x : ℂ) + α‖ * ‖(y : ℂ) + α‖ ≤
      2 * (1 + |α.re| + α.im) ^ 2 * (1 + |x|) * (1 + |y|) := by
    calc
      2 * ‖(x : ℂ) + α‖ * ‖(y : ℂ) + α‖
          ≤ 2 * ((1 + |α.re| + α.im) * (1 + |x|)) *
              ((1 + |α.re| + α.im) * (1 + |y|)) := by gcongr
      _ = 2 * (1 + |α.re| + α.im) ^ 2 * (1 + |x|) * (1 + |y|) := by ring
  refine (div_le_div₀ (by positivity) hnum_le hden_pos hden).trans_eq ?_
  field_simp [hα_pos.ne', (show 1 + |x + y| ≠ 0 by positivity),
    (show 1 + 2 * |α.re| + 2 * α.im ≠ 0 by positivity)]

lemma integrable_one_add_abs_rpow_mul_inv_one_add_sq {r : ℝ} (hr : r < 1) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ r / (1 + x ^ 2)) := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ (1 + |x|) ^ r / (1 + x ^ 2)) volume :=
    (Continuous.div (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity))
      (by fun_prop) fun x ↦ by positivity).aestronglyMeasurable
  rcases le_or_gt 0 r with hr0 | hr0
  · have hbase : Integrable (fun x : ℝ ↦ 4 * (1 + x ^ 2) ^ (-(1 - r / 2))) := by
      simpa using
        (TauCeti.integrable_one_add_sq_rpow (by linarith : (1 : ℝ) / 2 < 1 - r / 2)).const_mul 4
    refine hbase.mono' haes (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
      have : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
    have h2 : 1 + |x| ≤ 2 * (1 + x ^ 2) ^ ((1 : ℝ) / 2) := by
      have hsq : 1 + |x| ≤ Real.sqrt (2 * (1 + x ^ 2)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + |x|)]
        exact Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_eq_rpow (1 + x ^ 2)] at hsq
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      nlinarith [Real.rpow_nonneg (show 0 ≤ 1 + x ^ 2 by positivity) ((1 : ℝ) / 2)]
    have hpow : (1 + |x|) ^ r ≤ 4 * (1 + x ^ 2) ^ (r / 2) := by
      calc
        (1 + |x|) ^ r ≤ (2 * (1 + x ^ 2) ^ ((1 : ℝ) / 2)) ^ r :=
          Real.rpow_le_rpow (by positivity) h2 hr0
        _ = 2 ^ r * (1 + x ^ 2) ^ (r / 2) := by
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (by positivity) _),
            ← Real.rpow_mul (by positivity)]
          congr 2; ring
        _ ≤ 4 * (1 + x ^ 2) ^ (r / 2) := by
          gcongr
          calc
            (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 4 := by norm_num
    rw [div_le_iff₀ (by positivity)]
    calc
      (1 + |x|) ^ r ≤ 4 * (1 + x ^ 2) ^ (r / 2) := hpow
      _ = 4 * ((1 + x ^ 2) ^ (-(1 - r / 2)) * (1 + x ^ 2)) := by
        nth_rw 3 [← Real.rpow_one (1 + x ^ 2)]
        rw [← Real.rpow_add (by positivity)]
        congr 2; ring
      _ = 4 * (1 + x ^ 2) ^ (-(1 - r / 2)) * (1 + x ^ 2) := by ring
  · have hbase : Integrable (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 : ℝ))) := by
      simpa using TauCeti.integrable_one_add_sq_rpow (by norm_num : (1 : ℝ) / 2 < 1)
    refine hbase.mono' haes (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle1 : (1 + |x|) ^ r ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) hr0.le
    rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) hle1

private lemma integrable_inv_one_add_abs_rpow {s : ℝ} (hs : 1 < s) :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-s)) := by
  have haes : AEStronglyMeasurable (fun x : ℝ ↦ (1 + |x|) ^ (-s)) volume :=
    (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)).aestronglyMeasurable
  refine (integrable_one_add_abs_rpow_mul_inv_one_add_sq (r := 2 - s) (by linarith)).mono'
    haes (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
    have : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  rw [le_div_iff₀ (by positivity)]
  calc
    (1 + |x|) ^ (-s) * (1 + x ^ 2) ≤ (1 + |x|) ^ (-s) * (1 + |x|) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (1 + |x|) ^ (2 - s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      congr 1; ring

private lemma integrable_pair_of_density_le_inv_one_add_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₀ X₁ : Ω → ℝ} (hindep : ProbabilityTheory.IndepFun X₀ X₁ P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ x, f x ≤ M / (1 + x ^ 2))
    (hX₀ : Measure.map X₀ P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hX₁ : Measure.map X₁ P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Integrable (fun ω ↦ (1 + |X₀ ω|) * (1 + |X₁ ω|) / (1 + |X₀ ω + X₁ ω|)) P := by
  let ν : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  have hν_prob : IsProbabilityMeasure ν := by dsimp [ν]; rw [← hX₀]; infer_instance
  have h_atom : ∀ x : ℝ, ν {x} = 0 := fun x ↦ by
    simp [ν, withDensity_apply _ (measurableSet_singleton x)]
  have hX₀_meas : AEMeasurable X₀ P := aemeasurable_of_map_prob h_atom hX₀
  have hX₁_meas : AEMeasurable X₁ P := aemeasurable_of_map_prob h_atom hX₁
  let g : ℝ × ℝ → ℝ := fun p ↦ (1 + |p.1|) * (1 + |p.2|) / (1 + |p.1 + p.2|)
  have hg_meas : Measurable g := by fun_prop
  have hg_nonneg : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p ↦ by dsimp [g]; positivity
  have hmap : Measure.map (fun ω ↦ (X₀ ω, X₁ ω)) P = (Measure.map X₀ P).prod (Measure.map X₁ P) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX₀_meas hX₁_meas).mp hindep
  rw [show (fun ω ↦ (1 + |X₀ ω|) * (1 + |X₁ ω|) / (1 + |X₀ ω + X₁ ω|)) =
      g ∘ (fun ω ↦ (X₀ ω, X₁ ω)) from rfl,
    ← integrable_map_measure hg_meas.aestronglyMeasurable (hX₀_meas.prodMk hX₁_meas),
    hmap, hX₀, hX₁]
  change Integrable g (ν.prod ν)
  let h1 : ℝ × ℝ → ℝ := fun p ↦
    (2 * M ^ 2) * (((1 + |p.1|) ^ ((1 : ℝ) / 2) / (1 + p.1 ^ 2)) *
      ((1 + |p.2|) ^ ((1 : ℝ) / 2) / (1 + p.2 ^ 2)))
  let h2 : ℝ × ℝ → ℝ := fun p ↦
    (216 * M ^ 2) * ((1 + |p.1|) ^ (-(5 / 4 : ℝ)) * (1 + |p.1 + p.2|) ^ (-(7 / 4 : ℝ)))
  have hh1_int : Integrable h1 (volume.prod volume) :=
    ((integrable_one_add_abs_rpow_mul_inv_one_add_sq (by norm_num)).mul_prod
      (integrable_one_add_abs_rpow_mul_inv_one_add_sq (by norm_num))).const_mul (2 * M ^ 2)
  have hh2_int : Integrable h2 (volume.prod volume) := by
    have h_shear : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2))
        (volume.prod volume) (volume.prod volume) := by
      have h1 : MeasurePreserving (Prod.swap ∘ (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.2)) ∘ Prod.swap)
          (volume.prod volume) (volume.prod volume) :=
        Measure.measurePreserving_swap.comp
          ((MeasureTheory.measurePreserving_add_prod volume volume).comp
            Measure.measurePreserving_swap)
      convert h1 using 1
      funext ⟨x, y⟩
      simp [add_comm]
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toEquiv :=
          { toFun := fun p ↦ (p.1, p.1 + p.2)
            invFun := fun p ↦ (p.1, p.2 - p.1)
            left_inv := fun ⟨x, y⟩ ↦ by simp
            right_inv := fun ⟨x, y⟩ ↦ by simp }
        measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
        measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
    have h_base : Integrable
        (fun q : ℝ × ℝ ↦ (1 + |q.1|) ^ (-(5 / 4 : ℝ)) * (1 + |q.2|) ^ (-(7 / 4 : ℝ)))
        (volume.prod volume) :=
      (integrable_inv_one_add_abs_rpow (by norm_num)).mul_prod
        (integrable_inv_one_add_abs_rpow (by norm_num))
    exact ((h_shear.integrable_comp_emb e.measurableEmbedding).mpr h_base).const_mul (216 * M ^ 2)
  have h_ptwise : ∀ p : ℝ × ℝ, g p * (f p.1 * f p.2) ≤ h1 p + h2 p := by
    rintro ⟨x, y⟩
    rcases le_or_gt (|x| + |y|) (2 * |x + y|) with hsum | hsum
    · refine le_add_of_le_of_nonneg ?_ (by dsimp [h2]; positivity)
      dsimp [g, h1]
      have hden : 1 + |x| + |y| ≤ 2 * (1 + |x + y|) := by linarith
      have hnum : (1 + |x|) * (1 + |y|) ≤
          (1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2) * (1 + |x| + |y|) := by
        have ha : 1 + |x| = (1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |x|) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hb : 1 + |y| = (1 + |y|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity)]; norm_num
        have hle_a : (1 + |x|) ^ ((1 : ℝ) / 2) ≤ (1 + |x| + |y|) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (by norm_num)
        have hle_b : (1 + |y|) ^ ((1 : ℝ) / 2) ≤ (1 + |x| + |y|) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg x]) (by norm_num)
        calc
          (1 + |x|) * (1 + |y|)
              = ((1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2)) *
                  ((1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2)) := by
                nth_rw 1 [ha, hb]; ring
          _ ≤ ((1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2)) *
                ((1 + |x| + |y|) ^ ((1 : ℝ) / 2) * (1 + |x| + |y|) ^ ((1 : ℝ) / 2)) := by gcongr
          _ = (1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2) * (1 + |x| + |y|) := by
                rw [← Real.rpow_add (by positivity)]; norm_num
      have hg_le : (1 + |x|) * (1 + |y|) / (1 + |x + y|) ≤
          2 * ((1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2)) := by
        rw [div_le_iff₀ (by positivity)]
        have h_prod_nn : 0 ≤ (1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2) := by positivity
        nlinarith
      have hff : f x * f y ≤ (M / (1 + x ^ 2)) * (M / (1 + y ^ 2)) :=
        mul_le_mul (hf_le x) (hf_le y) (hf_nonneg y) (by positivity)
      calc
        (1 + |x|) * (1 + |y|) / (1 + |x + y|) * (f x * f y)
            ≤ (2 * ((1 + |x|) ^ ((1 : ℝ) / 2) * (1 + |y|) ^ ((1 : ℝ) / 2))) *
                ((M / (1 + x ^ 2)) * (M / (1 + y ^ 2))) :=
              mul_le_mul hg_le hff (mul_nonneg (hf_nonneg x) (hf_nonneg y)) (by positivity)
        _ = 2 * M ^ 2 * (((1 + |x|) ^ ((1 : ℝ) / 2) / (1 + x ^ 2)) *
              ((1 + |y|) ^ ((1 : ℝ) / 2) / (1 + y ^ 2))) := by ring
    · refine le_add_of_nonneg_of_le (by dsimp [h1]; positivity) ?_
      dsimp [g, h2]
      have htri1 : |y| ≤ |x + y| + |x| := by
        simpa [add_sub_cancel_left] using abs_add_le (x + y) (-x)
      have htri2 : |x| ≤ |x + y| + |y| := by
        simpa [add_sub_cancel_right] using abs_add_le (x + y) (-y)
      have hy_le : |y| ≤ 3 * |x| := by linarith
      have hx_le : |x| ≤ 3 * |y| := by linarith
      have hxy_le : |x + y| ≤ 2 * |x| := by linarith
      have hsq_x : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
        have : |x| ^ 2 = x ^ 2 := sq_abs x
        nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
      have hsq_y : (1 + |x|) ^ 2 ≤ 18 * (1 + y ^ 2) := by
        have : |y| ^ 2 = y ^ 2 := sq_abs y
        have : |x| ^ 2 ≤ 9 * y ^ 2 := by nlinarith [abs_nonneg x, abs_nonneg y]
        nlinarith [sq_nonneg (|x| - 1), abs_nonneg x]
      have hnum_le : (1 + |x|) * (1 + |y|) ≤ 3 * (1 + |x|) ^ 2 := by
        nlinarith [abs_nonneg x, abs_nonneg y]
      have hprod_f : (1 + |x|) * (1 + |y|) * (f x * f y) ≤ 108 * M ^ 2 / (1 + |x|) ^ 2 := by
        have hfx : f x ≤ 2 * M / (1 + |x|) ^ 2 := by
          calc
            f x ≤ M / (1 + x ^ 2) := hf_le x
            _ ≤ 2 * M / (1 + |x|) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hfy : f y ≤ 18 * M / (1 + |x|) ^ 2 := by
          calc
            f y ≤ M / (1 + y ^ 2) := hf_le y
            _ ≤ 18 * M / (1 + |x|) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hff : f x * f y ≤ (2 * M / (1 + |x|) ^ 2) * (18 * M / (1 + |x|) ^ 2) :=
          mul_le_mul hfx hfy (hf_nonneg y) (by positivity)
        calc
          (1 + |x|) * (1 + |y|) * (f x * f y)
              ≤ (3 * (1 + |x|) ^ 2) * ((2 * M / (1 + |x|) ^ 2) * (18 * M / (1 + |x|) ^ 2)) :=
                mul_le_mul hnum_le hff (mul_nonneg (hf_nonneg x) (hf_nonneg y)) (by positivity)
          _ = 108 * M ^ 2 / (1 + |x|) ^ 2 := by
                field_simp [(show 1 + |x| ≠ 0 by positivity)]; ring
      have hxy_pow : (1 + |x + y|) ^ ((3 : ℝ) / 4) ≤ 2 * (1 + |x|) ^ ((3 : ℝ) / 4) := by
        calc
          (1 + |x + y|) ^ ((3 : ℝ) / 4) ≤ (2 * (1 + |x|)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * (1 + |x|) ^ ((3 : ℝ) / 4) :=
            Real.mul_rpow zero_le_two (by positivity)
          _ ≤ 2 * (1 + |x|) ^ ((3 : ℝ) / 4) := by
            gcongr
            calc
              (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
      have hden_pow :
          (1 + |x|) ^ ((5 : ℝ) / 4) * (1 + |x + y|) ^ ((7 : ℝ) / 4) ≤
            2 * ((1 + |x|) ^ 2 * (1 + |x + y|)) := by
        have hsplit1 : (1 + |x|) ^ 2 = (1 + |x|) ^ ((5 : ℝ) / 4) * (1 + |x|) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast]; congr 1; norm_num
        have hsplit2 : (1 + |x + y|) ^ ((7 : ℝ) / 4) =
            (1 + |x + y|) ^ ((3 : ℝ) / 4) * (1 + |x + y|) := by
          nth_rw 3 [← Real.rpow_one (1 + |x + y|)]
          rw [← Real.rpow_add (by positivity)]; congr 1; norm_num
        rw [hsplit1, hsplit2]
        calc
          (1 + |x|) ^ ((5 : ℝ) / 4) * ((1 + |x + y|) ^ ((3 : ℝ) / 4) * (1 + |x + y|))
              ≤ (1 + |x|) ^ ((5 : ℝ) / 4) * ((2 * (1 + |x|) ^ ((3 : ℝ) / 4)) * (1 + |x + y|)) := by
                gcongr
          _ = 2 * ((1 + |x|) ^ ((5 : ℝ) / 4) * (1 + |x|) ^ ((3 : ℝ) / 4) * (1 + |x + y|)) := by ring
      calc
        (1 + |x|) * (1 + |y|) / (1 + |x + y|) * (f x * f y)
            = ((1 + |x|) * (1 + |y|) * (f x * f y)) / (1 + |x + y|) := by ring
        _ ≤ (108 * M ^ 2 / (1 + |x|) ^ 2) / (1 + |x + y|) :=
            div_le_div_of_nonneg_right hprod_f (by positivity)
        _ = 108 * M ^ 2 / ((1 + |x|) ^ 2 * (1 + |x + y|)) := div_div _ _ _
        _ ≤ 216 * M ^ 2 * ((1 + |x|) ^ (-(5 / 4 : ℝ)) * (1 + |x + y|) ^ (-(7 / 4 : ℝ))) := by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
              div_le_iff₀ (by positivity)]
            have hinv_eq :
                216 * M ^ 2 * (((1 + |x|) ^ (5 / 4 : ℝ))⁻¹ * ((1 + |x + y|) ^ (7 / 4 : ℝ))⁻¹) *
                  ((1 + |x|) ^ 2 * (1 + |x + y|)) =
                (216 * M ^ 2 * ((1 + |x|) ^ 2 * (1 + |x + y|))) /
                  ((1 + |x|) ^ (5 / 4 : ℝ) * (1 + |x + y|) ^ (7 / 4 : ℝ)) := by ring
            rw [hinv_eq, le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg M]
  have h_prod_int : Integrable (fun p : ℝ × ℝ ↦ g p * (f p.1 * f p.2)) (volume.prod volume) := by
    refine (hh1_int.add hh2_int).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg p) (mul_nonneg (hf_nonneg p.1) (hf_nonneg p.2)))]
    exact h_ptwise p
  refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hf_enn : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) := hf_meas.ennreal_ofReal
  have hg_enn : Measurable (fun p : ℝ × ℝ ↦ ‖g p‖ₑ) := hg_meas.eNorm
  have h_lint_eq :
      (∫⁻ p : ℝ × ℝ, ‖g p‖ₑ ∂(ν.prod ν)) =
        ∫⁻ p : ℝ × ℝ, ‖g p * (f p.1 * f p.2)‖ₑ ∂(volume.prod volume) := by
    have h_rhs_rew :
        (∫⁻ p : ℝ × ℝ, ‖g p * (f p.1 * f p.2)‖ₑ ∂(volume.prod volume)) =
          ∫⁻ p : ℝ × ℝ, ‖g p‖ₑ * (ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)) ∂
            (volume.prod volume) := by
      refine lintegral_congr fun p ↦ ?_
      rw [eNorm_mul, eNorm_mul, Real.eNorm_of_nonneg (hf_nonneg p.1),
        Real.eNorm_of_nonneg (hf_nonneg p.2)]
    rw [h_rhs_rew, MeasureTheory.lintegral_prod _ hg_enn.aemeasurable,
      MeasureTheory.lintegral_prod
        (fun p : ℝ × ℝ ↦ ‖g p‖ₑ * (ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2)))
        (hg_enn.mul ((hf_enn.comp measurable_fst).mul (hf_enn.comp measurable_snd))).aemeasurable]
    have h_inner :
        ∀ x : ℝ, (∫⁻ y : ℝ, ‖g (x, y)‖ₑ ∂ν) =
          ∫⁻ y : ℝ, ENNReal.ofReal (f y) * ‖g (x, y)‖ₑ := fun x ↦
      MeasureTheory.lintegral_withDensity_eq_lintegral_mul _ hf_enn
        (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm
    simp_rw [h_inner]
    have hg'_meas : Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (f y) * ‖g (x, y)‖ₑ) :=
      Measurable.lintegral_prod_right' ((hf_enn.comp measurable_snd).mul hg_enn)
    dsimp only [ν]
    rw [MeasureTheory.lintegral_withDensity_eq_lintegral_mul volume hf_enn hg'_meas]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [Pi.mul_apply]
    have hy_meas : Measurable (fun y : ℝ ↦ ENNReal.ofReal (f y) * ‖g (x, y)‖ₑ) :=
      hf_enn.mul (hg_meas.comp (measurable_const.prodMk measurable_id)).eNorm
    rw [← MeasureTheory.lintegral_const_mul _ hy_meas]
    refine lintegral_congr fun y ↦ ?_
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nonneg (x, y))]
    rw [← ENNReal.ofReal_mul (hf_nonneg y), ← ENNReal.ofReal_mul (hf_nonneg x),
      ← ENNReal.ofReal_mul (hf_nonneg x), ← ENNReal.ofReal_mul (hg_nonneg (x, y))]
    congr 1; ring
  rw [h_lint_eq]
  exact h_prod_int.2

lemma integrable_powerMean_real_shift_of_density_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0)
    {α : ℂ} (hα : α ∈ upperHalfPlane)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ j : Fin n, AEMeasurable (X j) P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 ≤ M) (hf_le : ∀ x, f x ≤ M / (1 + x ^ 2))
    (hX_law : ∀ j : Fin n,
      Measure.map (X j) P = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Integrable (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) P := by
  have h_meas : AEStronglyMeasurable
      (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) P := by
    have heq : (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) =
        fun ω ↦ (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((X j ω : ℂ) + α) ^ (p : ℂ)) ^
          ((1 / p : ℝ) : ℂ) := by
      ext ω; exact complexPowerMean_of_ne_zero hp0.ne _
    rw [heq]
    have hsum : AEMeasurable
        (fun ω ↦ ∑ j : Fin n, ((X j ω : ℂ) + α) ^ (p : ℂ)) P := by
      convert Finset.aemeasurable_sum Finset.univ fun j _ ↦
        (measurable_cpow_const_app (p : ℂ)).comp_aemeasurable
          ((Complex.measurable_ofReal.comp_aemeasurable (hX_meas j)).add_const α)
      simp [Finset.sum_apply]
    exact ((measurable_cpow_const_app _).comp_aemeasurable (hsum.const_mul _)).aestronglyMeasurable
  have h_rpow_int : ∀ {r : ℝ} (hr : r < 1 / 2) (j : Fin n),
      Integrable (fun ω ↦ (1 + X j ω ^ 2) ^ r) P := by
    intro r hr j
    have hrpow_cont : Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ r) :=
      Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
    rw [show (fun ω ↦ (1 + X j ω ^ 2) ^ r) = (fun x : ℝ ↦ (1 + x ^ 2) ^ r) ∘ X j from rfl,
      ← integrable_map_measure hrpow_cont.aestronglyMeasurable (hX_meas j), hX_law j,
      integrable_withDensity_iff (hf_meas.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have heq : (fun x : ℝ ↦ (1 + x ^ 2) ^ r * (ENNReal.ofReal (f x)).toReal) =
        fun x : ℝ ↦ (1 + x ^ 2) ^ r * f x := by
      ext x; rw [ENNReal.toReal_ofReal (hf_nonneg x)]
    rw [heq]
    have hbase : Integrable (fun x : ℝ ↦ M * (1 + x ^ 2) ^ (-(1 - r))) := by
      simpa using
        (TauCeti.integrable_one_add_sq_rpow (by linarith : (1 : ℝ) / 2 < 1 - r)).const_mul M
    refine hbase.mono' ((hrpow_cont.measurable.mul hf_meas).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf_nonneg x))]
    calc
      (1 + x ^ 2) ^ r * f x ≤ (1 + x ^ 2) ^ r * (M / (1 + x ^ 2)) :=
        mul_le_mul_of_nonneg_left (hf_le x) (by positivity)
      _ = M * ((1 + x ^ 2) ^ r * (1 + x ^ 2)⁻¹) := by ring
      _ = M * (1 + x ^ 2) ^ (-(1 - r)) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]
        congr 2; ring
  have h_prod_int : ∀ {r : ℝ} (hr : r < 1 / 2),
      Integrable (fun ω ↦ ∏ j : Fin n, (1 + X j ω ^ 2) ^ r) P := by
    intro r hr
    let X' : Fin n → Ω → ℝ := fun j ↦ (hX_meas j).mk (X j)
    have hX'_meas : ∀ j, Measurable (X' j) := fun j ↦ (hX_meas j).measurable_mk
    have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hX_meas j).ae_eq_mk
    have hX'_indep : ProbabilityTheory.iIndepFun X' P := hX_indep.congr hX'_ae
    let g : ℝ → ℝ := fun x ↦ (1 + x ^ 2) ^ r
    have hg_meas : Measurable g :=
      (Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)).measurable
    have hY_indep : ProbabilityTheory.iIndepFun (fun j ω ↦ g (X' j ω)) P :=
      hX'_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
    have hY_int : ∀ j, Integrable (fun ω ↦ g (X' j ω)) P := fun j ↦
      (h_rpow_int hr j).congr ((hX'_ae j).fun_comp g)
    have hprod' : Integrable (fun ω ↦ ∏ j : Fin n, g (X' j ω)) P := by
      refine ⟨(Finset.aestronglyMeasurable_fun_prod Finset.univ fun j _ ↦
        (hg_meas.comp (hX'_meas j)).aestronglyMeasurable), ?_⟩
      have h_enorm :
          (∫⁻ ω, ‖∏ j : Fin n, g (X' j ω)‖ₑ ∂P) = ∏ j : Fin n, ∫⁻ ω, ‖g (X' j ω)‖ₑ ∂P := by
        have heq : (fun ω ↦ ‖∏ j : Fin n, g (X' j ω)‖ₑ) = fun ω ↦ ∏ j : Fin n, ‖g (X' j ω)‖ₑ := by
          ext ω
          simp only [Real.eNorm_eq_ofReal_abs, Finset.abs_prod]
          exact ENNReal.ofReal_prod_of_nonneg fun j _ ↦ abs_nonneg _
        rw [heq]
        exact ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
          (fun j ω ↦ ‖g (X' j ω)‖ₑ)
          (hY_indep.comp (fun _ x ↦ ‖x‖ₑ) (fun _ ↦ measurable_eNorm))
          (fun j ↦ (hg_meas.comp (hX'_meas j)).eNorm)
      rw [HasFiniteIntegral, h_enorm]
      exact ENNReal.prod_lt_top fun j _ ↦ (hY_int j).2
    refine hprod'.congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, X' j ω = X j ω :=
      ae_all_iff.mpr fun j ↦ (hX'_ae j).symm
    filter_upwards [hall] with ω hω
    refine Finset.prod_congr rfl fun j _ ↦ by dsimp [g]; rw [hω j]
  have hn_rpos : (0 : ℝ) < n := by positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_gt
  · rcases eq_or_lt_of_le hn with rfl | hn3
    · have hind01 : ProbabilityTheory.IndepFun (X 0) (X 1) P :=
        hX_indep.indepFun (by decide : (0 : Fin 2) ≠ 1)
      have hpair := integrable_pair_of_density_le_inv_one_add_sq hind01 hf_meas hf_nonneg hM hf_le
        (hX_law 0) (hX_law 1)
      let C : ℝ := (1 + |α.re| + α.im) ^ 2 * (1 + 2 * |α.re| + 2 * α.im) / α.im
      refine (hpair.const_mul C).mono' h_meas (Eventually.of_forall fun ω ↦ ?_)
      have hfun : (fun j : Fin 2 ↦ (X j ω : ℂ) + α) =
          fun j : Fin 2 ↦ if j = 0 then (X 0 ω : ℂ) + α else (X 1 ω : ℂ) + α := by
        ext j; fin_cases j <;> rfl
      rw [hfun]
      exact norm_powerMean_two_neg_one_le hα (X 0 ω) (X 1 ω)
    · obtain ⟨C, _, hbound⟩ := norm_powerMean_real_shift_le_prod_neg_one (n := n) (by omega) hα
      have hr : 1 / (n : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hn_rpos two_pos]; nlinarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3]
      refine ((h_prod_int hr).const_mul C).mono' h_meas (Eventually.of_forall fun ω ↦ ?_)
      exact hbound (fun j ↦ X j ω)
  · obtain ⟨C, _, hbound⟩ := norm_powerMean_real_shift_le_prod_lt_neg_one hn hp_gt hp0 hα
    have hr : 1 / (2 * (n : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    refine ((h_prod_int hr).const_mul C).mono' h_meas (Eventually.of_forall fun ω ↦ ?_)
    exact hbound (fun j ↦ X j ω)

theorem expect_powerMean_real_shift_of_charFun_cpow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0)
    {α : ℂ} (hα : α ∈ upperHalfPlane)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_meas : ∀ j : Fin n, AEMeasurable (X j) P)
    (hX_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (X j) (X ⟨0, by omega⟩) P P)
    (hX_pos_prob : ∀ M : ℝ, 0 < M → P {ω | |X ⟨0, by omega⟩ ω| ≤ M} ≠ 0)
    (hZ_int : Integrable (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) P)
    {ψ : ℝ → ℂ}
    (hψ_eq : ∀ t : ℝ, t ≤ 0 →
      ∫ ω, Complex.exp (I * (t : ℂ) * ((X ⟨0, by omega⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P = ψ t)
    (_hψ_bound : ∀ t : ℝ, t ≤ 0 → ‖ψ t‖ ≤ 1)
    {dom : ℝ → ℝ} (hdom_int : IntegrableOn dom (Ioi (0 : ℝ)))
    (hψ_dom : ∀ u : ℝ, 0 < u → u ^ (-1 / p - 1) * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1) ≤ dom u) :
    (-I : ℂ) ^ (-(1 / (p : ℂ))) *
        ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P =
      (Complex.Gamma (-1 / (p : ℂ)))⁻¹ *
        ∫ u : ℝ in Ioi (0 : ℝ),
          (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * (ψ (-u / (n : ℝ))) ^ n := by
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlam : ((1 / p : ℝ) : ℂ) ∈ leftHalfPlane := by
    simpa [mem_leftHalfPlane_iff] using one_div_neg.mpr hp0
  let W : Ω → ℂ := fun ω ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((X j ω : ℂ) + α) ^ (p : ℂ)
  have hW_meas : AEMeasurable W P := by
    have hsum : AEMeasurable (fun ω ↦ ∑ j : Fin n, ((X j ω : ℂ) + α) ^ (p : ℂ)) P := by
      convert Finset.aemeasurable_sum Finset.univ fun j _ ↦
        (measurable_cpow_const_app (p : ℂ)).comp_aemeasurable
          ((Complex.measurable_ofReal.comp_aemeasurable (hX_meas j)).add_const α)
      simp [Finset.sum_apply]
    exact hsum.const_mul _
  have hW_mem : ∀ ω, W ω ∈ lowerHalfPlane := fun ω ↦
    complexPowerMean_mem_lowerHalfPlane hn_pos hp1 hp0 fun j ↦ shift_mem_upperHalfPlane (X j ω) hα
  let X' : Fin n → Ω → ℝ := fun j ↦ (hX_meas j).mk (X j)
  have hX'_meas : ∀ j, Measurable (X' j) := fun j ↦ (hX_meas j).measurable_mk
  have hX'_ae : ∀ j, X j =ᵐ[P] X' j := fun j ↦ (hX_meas j).ae_eq_mk
  let W' : Ω → ℂ := fun ω ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, ((X' j ω : ℂ) + α) ^ (p : ℂ)
  have hW'_meas : Measurable W' :=
    (Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_cpow_const_app (p : ℂ)).comp
        ((Complex.measurable_ofReal.comp (hX'_meas j)).add_const α)).const_mul _
  have hW'_mem : ∀ ω, W' ω ∈ lowerHalfPlane := fun ω ↦
    complexPowerMean_mem_lowerHalfPlane hn_pos hp1 hp0 fun j ↦ shift_mem_upperHalfPlane (X' j ω) hα
  have hW_ae_W' : W =ᵐ[P] W' := by
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, X j ω = X' j ω := ae_all_iff.mpr hX'_ae
    filter_upwards [hall] with ω hω
    dsimp [W, W']; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [hω j]
  let E : ℕ → Set Ω := fun m ↦ X' ⟨0, hn_pos⟩ ⁻¹' Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦ (hX'_meas ⟨0, hn_pos⟩) measurableSet_Icc
  have hE_eq_ae : ∀ m : ℕ, E m =ᵐ[P] {ω | |X ⟨0, hn_pos⟩ ω| ≤ (m : ℝ) + 1} := by
    intro m
    filter_upwards [hX'_ae ⟨0, hn_pos⟩] with ω hω
    simp only [E, mem_preimage]
    rw [← hω, mem_Icc, abs_le]
  have hE_pos : ∀ m : ℕ, P (E m) ≠ 0 := by
    intro m
    rw [measure_congr (hE_eq_ae m)]
    exact hX_pos_prob ((m : ℝ) + 1) (by positivity)
  have hE_prob : ∀ m : ℕ, IsProbabilityMeasure P[|E m] := fun m ↦
    ProbabilityTheory.cond_isProbabilityMeasure (hE_pos m)
  have hE_union : (⋃ m : ℕ, E m) = Set.univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true, E, mem_preimage, mem_Icc]
    obtain ⟨m, hm⟩ := exists_nat_ge |X' ⟨0, hn_pos⟩ ω|
    exact ⟨m, by linarith [neg_abs_le (X' ⟨0, hn_pos⟩ ω)],
      by linarith [le_abs_self (X' ⟨0, hn_pos⟩ ω)]⟩
  have hE_mono : Monotone E := by
    intro m₁ m₂ hm ω hω
    simp only [E, mem_preimage, mem_Icc] at hω ⊢
    have hcast : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm
    exact ⟨by linarith, by linarith⟩
  have hP_lim : Tendsto (fun m : ℕ ↦ P (E m)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := P) hE_mono
    rwa [hE_union, measure_univ] at h1
  have hP_toReal_lim : Tendsto (fun m : ℕ ↦ (P (E m)).toReal⁻¹) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ (P (E m)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hP_lim
    rw [ENNReal.toReal_one] at h1
    simpa using h1.inv₀ one_ne_zero
  have h_cond_eq : ∀ (m : ℕ) (f : Ω → ℂ),
      (∫ ω, f ω ∂P[|E m]) = (P (E m)).toReal⁻¹ • ∫ ω, (E m).indicator f ω ∂P := by
    intro m f
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
      integral_indicator (hE_meas m)]
  have h_cond_id : ∀ m : ℕ,
      (Complex.Gamma (-1 / (p : ℂ)))⁻¹ *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * ∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m] =
        (-I : ℂ) ^ (-(1 / (p : ℂ))) *
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P[|E m] := by
    intro m
    have : IsProbabilityMeasure P[|E m] := hE_prob m
    have h_ac : P[|E m] ≪ P :=
      Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
    have hW_meas_m : AEMeasurable W P[|E m] := hW_meas.mono_ac h_ac
    obtain ⟨c_m, hc_m, hbound_m⟩ :=
      neg_im_shift_cpow_compact_bound (by positivity : 0 < (m : ℝ) + 1) hα hp1 hp0
    have hW_int_m : Integrable (fun ω ↦ (-(W ω).im) ^ ((1 / p : ℝ) : ℂ).re) P[|E m] := by
      simp only [Complex.ofReal_re]
      have h_ae_bound : ∀ᵐ ω ∂P[|E m], ‖(-(W ω).im) ^ (1 / p)‖ ≤ (c_m / (n : ℝ)) ^ (1 / p) := by
        filter_upwards [ProbabilityTheory.ae_cond_mem (hE_meas m),
          h_ac (hX'_ae ⟨0, hn_pos⟩)] with ω hω hω_eq
        have hX0_mem : X ⟨0, hn_pos⟩ ω ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
          rw [hω_eq]; exact hω
        have hw_neg : (W ω).im < 0 := mem_lowerHalfPlane_iff.mp (hW_mem ω)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hw_neg).le _)]
        have him_ge : c_m / (n : ℝ) ≤ -(W ω).im := by
          have hsum_eq : -(W ω).im =
              (1 / (n : ℝ)) * ∑ j : Fin n, -(((X j ω : ℂ) + α) ^ (p : ℂ)).im := by
            simp [W, Complex.mul_im, Finset.mul_sum]
          rw [hsum_eq, one_div_mul_eq_div]
          refine div_le_div_of_nonneg_right ?_ hn_rpos.le
          have h0_mem : ⟨0, hn_pos⟩ ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          calc
            c_m ≤ -(((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).im := hbound_m _ hX0_mem
            _ ≤ ∑ j : Fin n, -(((X j ω : ℂ) + α) ^ (p : ℂ)).im :=
              Finset.single_le_sum (fun j _ ↦ neg_nonneg.mpr
                (le_of_lt (mem_lowerHalfPlane_iff.mp
                  (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane
                    (shift_mem_upperHalfPlane (X j ω) hα) hp1 hp0)))) h0_mem
        exact Real.rpow_le_rpow_of_nonpos (div_pos hc_m hn_rpos) him_ge
          (one_div_nonpos.mpr hp0.le)
      refine (integrable_const ((c_m / (n : ℝ)) ^ (1 / p))).mono' ?_ h_ae_bound
      exact ((Complex.measurable_im.comp_aemeasurable hW_meas_m).neg.pow_const
        _).aestronglyMeasurable
    have h1 := leftFracDerivNeg_charFun_lowerHalfPlane hlam hW_meas_m hW_mem hW_int_m
    rw [leftFracDerivNeg_def] at h1
    have hmean :
        (∫ ω, W ω ^ ((1 / p : ℝ) : ℂ) ∂P[|E m]) =
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P[|E m] :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ (complexPowerMean_of_ne_zero hp0.ne _).symm)
    have hcast : -((1 / p : ℝ) : ℂ) = -(1 / (p : ℂ)) := by push_cast; rfl
    have hcast2 : -((1 / p : ℝ) : ℂ) - 1 = -(1 / (p : ℂ)) - 1 := by push_cast; rfl
    have hgamma : -(1 / (p : ℂ)) = -1 / (p : ℂ) := (neg_div (p : ℂ) 1).symm
    have hcongr_u :
        (∫ u : ℝ in Ioi (0 : ℝ),
          (u : ℂ) ^ (-((1 / p : ℝ) : ℂ) - 1) *
            ∫ ω, Complex.exp (I * ((-u : ℝ) : ℂ) * W ω) ∂P[|E m]) =
        ∫ u : ℝ in Ioi (0 : ℝ),
          (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * ∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m] := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [hcast2]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      push_cast; ring_nf
    rw [hcongr_u, hcast, hgamma, hmean] at h1
    simp only [neg_div] at h1 ⊢
    exact h1
  have h_tendsto_cond : ∀ (f : Ω → ℂ), Integrable f P →
      Tendsto (fun m : ℕ ↦ ∫ ω, f ω ∂P[|E m]) atTop (𝓝 (∫ ω, f ω ∂P)) := by
    intro f hf
    have h_ind_lim :
        Tendsto (fun m : ℕ ↦ ∫ ω, (E m).indicator f ω ∂P) atTop (𝓝 (∫ ω, f ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖f ω‖)
        (fun m ↦ hf.aestronglyMeasurable.indicator (hE_meas m)) hf.norm
        (fun m ↦ Eventually.of_forall fun ω ↦ norm_indicator_le_norm_self f ω) ?_
      refine Eventually.of_forall fun ω ↦ ?_
      have hmem : ∀ᶠ m : ℕ in atTop, ω ∈ E m := by
        obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hE_union ▸ mem_univ ω)
        filter_upwards [eventually_ge_atTop m₀] with m hm
        exact hE_mono hm hm₀
      exact tendsto_const_nhds.congr' (hmem.mono fun m hm ↦ (indicator_of_mem hm f).symm)
    have h_smul := hP_toReal_lim.smul h_ind_lim
    rw [one_smul] at h_smul
    exact h_smul.congr fun m ↦ (h_cond_eq m f).symm
  have h_rhs_lim :
      Tendsto (fun m : ℕ ↦
        (-I : ℂ) ^ (-(1 / (p : ℂ))) *
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P[|E m])
        atTop
        (𝓝 ((-I : ℂ) ^ (-(1 / (p : ℂ))) *
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P)) :=
    (h_tendsto_cond _ hZ_int).const_mul _
  have h_split_char : ∀ (m : ℕ) (u : ℝ), 0 < u →
      (∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m]) =
        (∫ ω, Complex.exp
          (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P[|E m]) *
        (ψ (-u / (n : ℝ))) ^ (n - 1) := by
    intro m u hu
    rw [h_cond_eq m, h_cond_eq m, smul_mul_assoc]
    congr 1
    let F : Fin n → ℝ → ℂ := fun j x ↦
      if h : j = ⟨0, hn_pos⟩ then
        (Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)).indicator
          (fun y : ℝ ↦ Complex.exp (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((y : ℂ) + α) ^ (p : ℂ))) x
      else
        Complex.exp (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
    have hF_meas : ∀ j : Fin n, Measurable (F j) := by
      intro j
      have hbase : Measurable
          (fun y : ℝ ↦ Complex.exp (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((y : ℂ) + α) ^ (p : ℂ))) :=
        Complex.measurable_exp.comp
          (((measurable_cpow_const_app (p : ℂ)).comp
            (Complex.measurable_ofReal.add_const α)).const_mul _)
      by_cases hj : j = ⟨0, hn_pos⟩
      · simp only [F, hj, ↓reduceDIte]; exact hbase.indicator measurableSet_Icc
      · simp only [F, hj, ↓reduceDIte]; exact hbase
    have h_prod_ae :
        (E m).indicator (fun ω ↦ Complex.exp (-I * (u : ℂ) * W ω)) =ᵐ[P]
          fun ω ↦ ∏ j : Fin n, F j (X j ω) := by
      filter_upwards [hX'_ae ⟨0, hn_pos⟩] with ω hω
      have h_exp_prod :
          Complex.exp (-I * (u : ℂ) * W ω) =
            ∏ j : Fin n, Complex.exp
              (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X j ω : ℂ) + α) ^ (p : ℂ)) := by
        dsimp [W]; rw [← Complex.exp_sum]; congr 1
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; ring
      have h_mem_iff : ω ∈ E m ↔ X ⟨0, hn_pos⟩ ω ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
        change X' ⟨0, hn_pos⟩ ω ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) ↔ _; rw [hω]
      by_cases hmem : ω ∈ E m
      · rw [indicator_of_mem hmem, h_exp_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hj : j = ⟨0, hn_pos⟩
        · subst hj; simp only [F, ↓reduceDIte]; rw [indicator_of_mem (h_mem_iff.mp hmem)]
        · simp only [F, hj, ↓reduceDIte]
      · rw [indicator_of_notMem hmem]; symm
        refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn_pos⟩) ?_
        simp only [F, ↓reduceDIte]; exact indicator_of_notMem (mt h_mem_iff.mpr hmem) _
    rw [integral_congr_ae h_prod_ae,
      hX_indep.integral_fun_prod_comp hX_meas (fun j ↦ (hF_meas j).aestronglyMeasurable),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hn_pos⟩)]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [hX'_ae ⟨0, hn_pos⟩] with ω hω
      simp only [F, ↓reduceDIte]
      by_cases hmem : ω ∈ E m
      · have hmem' : X ⟨0, hn_pos⟩ ω ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
          rw [hω]; exact hmem
        rw [indicator_of_mem hmem, indicator_of_mem hmem']
      · have hmem' : X ⟨0, hn_pos⟩ ω ∉ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := by
          rw [hω]; exact hmem
        rw [indicator_of_notMem hmem, indicator_of_notMem hmem']
    · have h_each : ∀ j ∈ Finset.univ.erase (⟨0, hn_pos⟩ : Fin n),
          (∫ ω, F j (X j ω) ∂P) = ψ (-u / (n : ℝ)) := by
        intro j hj
        have hj_ne : j ≠ ⟨0, hn_pos⟩ := (Finset.mem_erase.mp hj).1
        simp only [F, hj_ne, ↓reduceDIte]
        have h_ident_eq := ((hX_ident j).comp (hF_meas j)).integral_eq
        simp only [F, hj_ne, ↓reduceDIte, Function.comp_apply] at h_ident_eq
        rw [h_ident_eq]
        exact hψ_eq (-u / (n : ℝ)) (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_rpos.le)
      rw [Finset.prod_congr rfl h_each, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have h_one_bound : ∀ u : ℝ, 0 < u →
      Integrable (fun ω ↦ Complex.exp
        (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ))) P := by
    intro u hu
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (Complex.measurable_exp.comp_aemeasurable
        (((measurable_cpow_const_app (p : ℂ)).comp_aemeasurable
          ((Complex.measurable_ofReal.comp_aemeasurable
            (hX_meas ⟨0, hn_pos⟩)).add_const α)).const_mul _)).aestronglyMeasurable
    · rw [Complex.norm_exp, Real.exp_le_one_iff]
      have hre : (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).re =
          (u / (n : ℝ)) * (((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).im := by
        simp [Complex.mul_re]; ring
      rw [hre]
      have him_neg : (((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).im < 0 :=
        mem_lowerHalfPlane_iff.mp (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane
          (shift_mem_upperHalfPlane (X ⟨0, hn_pos⟩ ω) hα) hp1 hp0)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) him_neg.le
  have h_lhs_lim :
      Tendsto (fun m : ℕ ↦
        (Complex.Gamma (-1 / (p : ℂ)))⁻¹ *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * ∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m])
        atTop
        (𝓝 ((Complex.Gamma (-1 / (p : ℂ)))⁻¹ *
          ∫ u : ℝ in Ioi (0 : ℝ),
            (u : ℂ) ^ (-(1 / (p : ℂ)) - 1) * (ψ (-u / (n : ℝ))) ^ n)) := by
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence dom
      (fun m ↦ ?_) hdom_int (fun m ↦ ?_) ?_
    · have : IsProbabilityMeasure P[|E m] := hE_prob m
      have h_ac : P[|E m] ≪ P :=
        Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
      have h_int_eq : ∀ u : ℝ,
          (∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m]) =
            ∫ ω, Complex.exp (-I * (u : ℂ) * W' ω) ∂P[|E m] := by
        intro u; refine integral_congr_ae ?_; filter_upwards [h_ac hW_ae_W'] with ω hω; rw [hω]
      have h_cont_u : ContinuousOn
          (fun u : ℝ ↦ ∫ ω, Complex.exp (-I * (u : ℂ) * W' ω) ∂P[|E m]) (Ioi 0) := by
        refine continuousOn_of_dominated
          (fun u _ ↦ (Complex.measurable_exp.comp
            (hW'_meas.const_mul (-I * (u : ℂ)))).aestronglyMeasurable)
          (fun u (hu : 0 < u) ↦ Eventually.of_forall fun ω ↦ ?_)
          (integrable_const (1 : ℝ))
          (Eventually.of_forall fun ω ↦ (by fun_prop : Continuous fun u : ℝ ↦
            Complex.exp (-I * (u : ℂ) * W' ω)).continuousOn)
        rw [Complex.norm_exp, Real.exp_le_one_iff]
        have hre : (-I * (u : ℂ) * W' ω).re = u * (W' ω).im := by simp [Complex.mul_re]
        rw [hre]
        exact mul_nonpos_of_nonneg_of_nonpos hu.le
          (le_of_lt (mem_lowerHalfPlane_iff.mp (hW'_mem ω)))
      have h_cont_eq : ContinuousOn
          (fun u : ℝ ↦ ∫ ω, Complex.exp (-I * (u : ℂ) * W ω) ∂P[|E m]) (Ioi 0) :=
        h_cont_u.congr fun u _ ↦ h_int_eq u
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      exact ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne')).continuousWithinAt).mul
        (h_cont_eq u hu)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have : IsProbabilityMeasure P[|E m] := hE_prob m
      rw [h_split_char m u hu, norm_mul, norm_mul, norm_pow,
        Complex.norm_cpow_eq_rpow_re_of_pos hu]
      have hre : (-(1 / (p : ℂ)) - 1).re = -1 / p - 1 := by simp; field_simp [hp0.ne]
      rw [hre]
      have h_first_le :
          ‖∫ ω, Complex.exp (I * ((-u / (n : ℝ) : ℝ) : ℂ) *
            ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P[|E m]‖ ≤ 1 := by
        calc
          ‖∫ ω, Complex.exp
              (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P[|E m]‖
              ≤ ∫ ω, ‖Complex.exp
                (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ))‖ ∂P[|E m] :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Ω, (1 : ℝ) ∂P[|E m] := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω ↦ ?_)
                dsimp only
                rw [Complex.norm_exp, Real.exp_le_one_iff]
                have hre2 : (I * ((-u / (n : ℝ) : ℝ) : ℂ) *
                    ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).re =
                    (u / (n : ℝ)) * (((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)).im := by
                  simp [Complex.mul_re]; ring
                rw [hre2]
                exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
                  (le_of_lt (mem_lowerHalfPlane_iff.mp
                    (cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane
                      (shift_mem_upperHalfPlane (X ⟨0, hn_pos⟩ ω) hα) hp1 hp0)))
          _ = 1 := by simp
      calc
        u ^ (-1 / p - 1) *
            (‖∫ ω, Complex.exp
              (I * ((-u / (n : ℝ) : ℝ) : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P[|E m]‖ *
            ‖ψ (-u / (n : ℝ))‖ ^ (n - 1))
            ≤ u ^ (-1 / p - 1) * (1 * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1)) := by gcongr
        _ = u ^ (-1 / p - 1) * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1) := by ring
        _ ≤ dom u := hψ_dom u hu
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have h_sub : (ψ (-u / (n : ℝ))) ^ n = ψ (-u / (n : ℝ)) * (ψ (-u / (n : ℝ))) ^ (n - 1) := by
        conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
        rw [pow_succ']
      refine Tendsto.const_mul _ (Tendsto.congr (fun m ↦ (h_split_char m u hu).symm) ?_)
      rw [h_sub]
      refine Tendsto.mul_const _ ?_
      have h_lim1 := h_tendsto_cond _ (h_one_bound u hu)
      rwa [hψ_eq (-u / (n : ℝ)) (div_nonpos_of_nonpos_of_nonneg (by linarith) hn_rpos.le)] at h_lim1
  exact tendsto_nhds_unique (h_rhs_lim.congr fun m ↦ (h_cond_id m).symm) h_lhs_lim

/-! ### Section 5.1: Cauchy distributions (`thm:neg-Cauchy-unbiased`) -/

private lemma expect_add_cpow_cauchy {μ σ : ℝ} (hσ : 0 < σ)
    {α : ℂ} (hα : α ∈ upperHalfPlane) {r : ℝ} (hr : r < 0) :
    ∫ x : ℝ, ((x : ℂ) + α) ^ (r : ℂ) ∂(ProbabilityTheory.cauchyMeasure μ ⟨σ, hσ.le⟩) =
      (((μ : ℂ) + (σ : ℂ) * I) + α) ^ (r : ℂ) := by
  let γ₀ : ℝ≥0 := ⟨σ, hσ.le⟩
  change ∫ x : ℝ, ((x : ℂ) + α) ^ (r : ℂ) ∂(ProbabilityTheory.cauchyMeasure μ γ₀) =
    (((μ : ℂ) + (σ : ℂ) * I) + α) ^ (r : ℂ)
  have hlam : (r : ℂ) ∈ leftHalfPlane := by simpa [mem_leftHalfPlane_iff] using hr
  have h1 := expect_add_cpow_eq_integral_charFun_neg (P := ProbabilityTheory.cauchyMeasure μ γ₀)
    (X := id) aemeasurable_id hlam hα
  rw [Measure.map_id] at h1
  simp only [id_eq] at h1
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (-(r : ℂ) - 1) *
        MeasureTheory.charFun (ProbabilityTheory.cauchyMeasure μ γ₀) t *
          Complex.exp (I * α * (t : ℂ)))
      (fun t : ℝ ↦ (t : ℂ) ^ (-(r : ℂ) - 1) * Complex.exp (I * (t : ℂ) * (γ + α)))
      (Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [TauCeti.Probability.charFun_cauchyMeasure, abs_of_pos ht, mul_assoc, ← Complex.exp_add]
    congr 2
    have hγ₀ : ((γ₀ : ℝ) : ℂ) = (σ : ℂ) := rfl
    rw [hγ₀]; dsimp [γ]; linear_combination -(t : ℂ) * (σ : ℂ) * I_sq
  rw [h1, setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_cpow_mul_exp_I_mul_upperHalfPlane hlam hγα]
  have hGamma_ne : Complex.Gamma (-(r : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm; simp at hre; linarith
  have h_I_cancel : (I : ℂ) ^ (r : ℂ) * (I : ℂ) ^ (-(r : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ I_ne_zero, add_neg_cancel, Complex.cpow_zero]
  calc
    (I : ℂ) ^ (r : ℂ) * (Complex.Gamma (-(r : ℂ)))⁻¹ *
        ((γ + α) ^ (r : ℂ) * (I : ℂ) ^ (-(r : ℂ)) * Complex.Gamma (-(r : ℂ)))
        = ((I : ℂ) ^ (r : ℂ) * (I : ℂ) ^ (-(r : ℂ))) *
            ((Complex.Gamma (-(r : ℂ)))⁻¹ * Complex.Gamma (-(r : ℂ))) *
            (γ + α) ^ (r : ℂ) := by ring
    _ = (γ + α) ^ (r : ℂ) := by
        rw [h_I_cancel, inv_mul_cancel₀ hGamma_ne, one_mul, one_mul]

private lemma charFun_add_cpow_cauchy {μ σ : ℝ} (hσ : 0 < σ)
    {α : ℂ} (hα : α ∈ upperHalfPlane) {t : ℝ} (_ht : t ≤ 0) {p : ℝ} (hp : p < 0) :
    ∫ x : ℝ, Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
        ∂(ProbabilityTheory.cauchyMeasure μ ⟨σ, hσ.le⟩) =
      Complex.exp (I * (t : ℂ) * (((μ : ℂ) + (σ : ℂ) * I) + α) ^ (p : ℂ)) := by
  let γ₀ : ℝ≥0 := ⟨σ, hσ.le⟩
  let P₀ : Measure ℝ := ProbabilityTheory.cauchyMeasure μ γ₀
  have hP₀_prob : IsProbabilityMeasure P₀ := by dsimp [P₀]; infer_instance
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  let B : ℝ := negOrderPowerConst (p : ℂ) * α.im ^ p
  have hbound_x : ∀ x : ℝ, ‖((x : ℂ) + α) ^ (p : ℂ)‖ ≤ B := by
    intro x
    have h1 := norm_cpow_le_im_rpow (lam := (p : ℂ)) (z := (x : ℂ) + α)
      (by simpa [mem_leftHalfPlane_iff] using hp)
      (by simp only [add_im, ofReal_im, zero_add, ne_eq]; exact (mem_upperHalfPlane_iff.mp hα).ne')
    simpa [B, abs_of_pos (mem_upperHalfPlane_iff.mp hα)] using h1
  have hB_nonneg : 0 ≤ B := (norm_nonneg _).trans (hbound_x 0)
  let f : ℕ → ℝ → ℂ := fun k x ↦
    ((I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ)) ^ k) / (Nat.factorial k : ℂ)
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k ↦
    (((measurable_cpow_const_app (p : ℂ)).comp
      (Complex.measurable_ofReal.add_const α)).const_mul (I * (t : ℂ))).pow_const k |>.div_const _
  have hf_int : ∀ k : ℕ, Integrable (f k) P₀ := by
    intro k
    refine (integrable_const ((|t| * B) ^ k / (Nat.factorial k : ℝ))).mono'
      (hf_meas k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    gcongr; exact hbound_x x
  have h_sum_norm : Summable (fun k : ℕ ↦ ∫ x : ℝ, ‖f k x‖ ∂P₀) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (|t| * B)))
    calc
      ∫ x : ℝ, ‖f k x‖ ∂P₀ ≤ ∫ _ : ℝ, (|t| * B) ^ k / (Nat.factorial k : ℝ) ∂P₀ := by
        refine integral_mono (hf_int k).norm (integrable_const _) fun x ↦ ?_
        dsimp [f]
        rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
        gcongr; exact hbound_x x
      _ = (|t| * B) ^ k / (Nat.factorial k : ℝ) := by simp
  have h_hasSum : ∀ x : ℝ, HasSum (fun k : ℕ ↦ f k x)
      (Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))) := fun x ↦ by
    simpa [f, Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
  have h_enorm_ne_top : (∑' k : ℕ, ∫⁻ x : ℝ, ‖f k x‖ₑ ∂P₀) ≠ ⊤ := by
    have h_eq_ofReal : (fun k : ℕ ↦ ∫⁻ x : ℝ, ‖f k x‖ₑ ∂P₀) =
        fun k : ℕ ↦ ENNReal.ofReal (∫ x : ℝ, ‖f k x‖ ∂P₀) := by
      ext k; simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int k).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    rw [h_eq_ofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      h_sum_norm]
    exact ENNReal.ofReal_ne_top
  change ∫ x : ℝ, Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ)) ∂P₀ = _
  rw [← integral_congr_ae (Eventually.of_forall fun x ↦ (h_hasSum x).tsum_eq),
    integral_tsum (fun k ↦ (hf_int k).aestronglyMeasurable) h_enorm_ne_top]
  have h_term_eq : ∀ k : ℕ, (∫ x : ℝ, f k x ∂P₀) =
      ((I * (t : ℂ) * (γ + α) ^ (p : ℂ)) ^ k) / (Nat.factorial k : ℂ) := by
    intro k
    dsimp [f]; rw [integral_div]; congr 1; simp_rw [mul_pow]; rw [integral_const_mul]; congr 1
    rcases k with _ | k
    · simp
    · have hkp : (((k + 1 : ℕ) : ℝ) * p) < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos k)) hp
      simp_rw [← cpow_ofReal_mul_nat p (k + 1)]
      rw [expect_add_cpow_cauchy hσ hα hkp, cpow_ofReal_mul_nat]
  simp_rw [h_term_eq]
  simpa [Complex.exp_eq_exp_ℂ] using
    (NormedSpace.expSeries_div_hasSum_exp (I * (t : ℂ) * (γ + α) ^ (p : ℂ))).tsum_eq

/-- Theorem 5.1 (`main.tex:776-841`, `thm:neg-Cauchy-unbiased`): for i.i.d. Cauchy random variables
`X_1, \dots, X_n` (`n \ge 2`) with location `\mu \in \mathbb{R}` and scale `\sigma > 0`,
`\alpha \in \mathbb{H}`, and `-1 \le p < 0`,
`E\left[\left(\frac{1}{n}\sum_{j=1}^n (X_j + \alpha)^p\right)^{1/p}\right] =
\mu + \sigma i + \alpha`. -/
theorem expect_powerMean_cauchy_neg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ σ : ℝ} (hσ : 0 < σ) {α : ℂ} (hα : α ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} (hX_indep : ProbabilityTheory.iIndepFun X P)
    (hX_law : ∀ j : Fin n,
      Measure.map (X j) P = ProbabilityTheory.cauchyMeasure μ ⟨σ, hσ.le⟩) :
    ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P =
      ((μ : ℂ) + (σ : ℂ) * I) + α := by
  let γ₀ : ℝ≥0 := ⟨σ, hσ.le⟩
  have hX_law' : ∀ j : Fin n, Measure.map (X j) P = ProbabilityTheory.cauchyMeasure μ γ₀ := hX_law
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hγ_ne : γ₀ ≠ 0 := by
    intro h0; have : σ = 0 := congrArg NNReal.toReal h0; linarith
  have h_atom : ∀ x : ℝ, ProbabilityTheory.cauchyMeasure μ γ₀ {x} = 0 := by
    intro x
    rw [ProbabilityTheory.cauchyMeasure_of_scale_ne_zero μ hγ_ne,
      withDensity_apply _ (measurableSet_singleton x)]
    simp
  have hX_meas : ∀ j : Fin n, AEMeasurable (X j) P :=
    fun j ↦ aemeasurable_of_map_prob h_atom (hX_law' j)
  have hX_ident : ∀ j : Fin n, ProbabilityTheory.IdentDistrib (X j) (X ⟨0, hn_pos⟩) P P :=
    fun j ↦ ⟨hX_meas j, hX_meas ⟨0, hn_pos⟩, (hX_law' j).trans (hX_law' ⟨0, hn_pos⟩).symm⟩
  have hX_pos_prob : ∀ M : ℝ, 0 < M → P {ω | |X ⟨0, hn_pos⟩ ω| ≤ M} ≠ 0 := by
    intro M hM
    have hset : {ω | |X ⟨0, hn_pos⟩ ω| ≤ M} = X ⟨0, hn_pos⟩ ⁻¹' Icc (-M) M := by
      ext ω; simp [abs_le]
    rw [hset, ← Measure.map_apply_of_aemeasurable (hX_meas ⟨0, hn_pos⟩) measurableSet_Icc,
      hX_law' ⟨0, hn_pos⟩, ProbabilityTheory.cauchyMeasure_of_scale_ne_zero μ hγ_ne,
      withDensity_apply _ measurableSet_Icc]
    intro h0
    have hae : ∀ᵐ x ∂(volume.restrict (Icc (-M) M)),
        ProbabilityTheory.cauchyPDF μ γ₀ x = 0 :=
      (lintegral_eq_zero_iff (ProbabilityTheory.measurable_cauchyPDF μ γ₀)).mp h0
    have hne_ae : (volume.restrict (Icc (-M) M)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
      intro hvol; have : M - -M ≤ 0 := ENNReal.ofReal_eq_zero.mp hvol; linarith
    have : NeBot (ae (volume.restrict (Icc (-M) M))) := ae_neBot.mpr hne_ae
    obtain ⟨x, hx⟩ := hae.exists
    have hpos := ProbabilityTheory.cauchyPDF_pos μ hγ_ne x
    have hx_real : ProbabilityTheory.cauchyPDFReal μ γ₀ x ≤ 0 := by
      simpa [ProbabilityTheory.cauchyPDF] using hx
    linarith
  have hZ_int : Integrable (fun ω ↦ complexPowerMean p (fun j ↦ (X j ω : ℂ) + α)) P := by
    let K : ℝ := (2 + (1 + 2 * μ ^ 2) / σ ^ 2) * (σ / π)
    refine integrable_powerMean_real_shift_of_density_bound hn hp1 hp0 hα hX_indep hX_meas
      (f := ProbabilityTheory.cauchyPDFReal μ γ₀)
      (ProbabilityTheory.measurable_cauchyPDFReal μ γ₀)
      (fun x ↦ (ProbabilityTheory.cauchyPDF_pos μ hγ_ne x).le)
      (M := K) (by dsimp [K]; positivity) (fun x ↦ ?_) (fun j ↦ ?_)
    · rw [ProbabilityTheory.cauchyPDFReal_def]
      dsimp [γ₀]
      have h1 : x ^ 2 ≤ 2 * (x - μ) ^ 2 + 2 * μ ^ 2 := by
        nlinarith [sq_nonneg (x - 2 * μ)]
      have h2 : 1 + 2 * μ ^ 2 ≤ ((1 + 2 * μ ^ 2) / σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) := by
        have hinv : ((1 + 2 * μ ^ 2) / σ ^ 2) * σ ^ 2 = 1 + 2 * μ ^ 2 := by field_simp [hσ.ne']
        nlinarith [sq_nonneg (x - μ),
          div_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2 * μ ^ 2) (sq_nonneg σ)]
      have hden_ge : 1 + x ^ 2 ≤ (2 + (1 + 2 * μ ^ 2) / σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2) := by
        linarith [sq_nonneg σ]
      calc
        π⁻¹ * σ * ((x - μ) ^ 2 + σ ^ 2)⁻¹
            = (σ / π) / ((x - μ) ^ 2 + σ ^ 2) := by ring
        _ = ((σ / π) * (1 + x ^ 2)) / (((x - μ) ^ 2 + σ ^ 2) * (1 + x ^ 2)) := by
            rw [mul_div_mul_right _ _ (by positivity : (1 + x ^ 2) ≠ 0)]
        _ ≤ ((σ / π) * ((2 + (1 + 2 * μ ^ 2) / σ ^ 2) * ((x - μ) ^ 2 + σ ^ 2))) /
              (((x - μ) ^ 2 + σ ^ 2) * (1 + x ^ 2)) := by gcongr
        _ = K / (1 + x ^ 2) := by
            dsimp [K]
            have hden_ne : (x - μ) ^ 2 + σ ^ 2 ≠ 0 := by positivity
            field_simp [hden_ne, Real.pi_ne_zero]
    · rw [hX_law' j, ProbabilityTheory.cauchyMeasure_of_scale_ne_zero μ hγ_ne]; rfl
  let γ : ℂ := (μ : ℂ) + (σ : ℂ) * I
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (I * (t : ℂ) * (γ + α) ^ (p : ℂ))
  have hγα : γ + α ∈ upperHalfPlane := by
    rw [mem_upperHalfPlane_iff]; dsimp [γ]; simp; linarith [mem_upperHalfPlane_iff.mp hα]
  have hγα_p_low : (γ + α) ^ (p : ℂ) ∈ lowerHalfPlane :=
    cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane hγα hp1 hp0
  have hψ_eq : ∀ t : ℝ, t ≤ 0 →
      ∫ ω, Complex.exp (I * (t : ℂ) * ((X ⟨0, hn_pos⟩ ω : ℂ) + α) ^ (p : ℂ)) ∂P = ψ t := by
    intro t ht
    let g : ℝ → ℂ := fun x ↦ Complex.exp (I * (t : ℂ) * ((x : ℂ) + α) ^ (p : ℂ))
    have hg_meas : Measurable g :=
      Complex.measurable_exp.comp
        (((measurable_cpow_const_app (p : ℂ)).comp
          (Complex.measurable_ofReal.add_const α)).const_mul _)
    change ∫ ω, g (X ⟨0, hn_pos⟩ ω) ∂P = ψ t
    rw [← integral_map (hX_meas ⟨0, hn_pos⟩) hg_meas.aestronglyMeasurable, hX_law ⟨0, hn_pos⟩]
    exact charFun_add_cpow_cauchy hσ hα ht hp0
  have hψ_bound : ∀ t : ℝ, t ≤ 0 → ‖ψ t‖ ≤ 1 := by
    intro t ht
    dsimp [ψ]
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (I * (t : ℂ) * (γ + α) ^ (p : ℂ)).re = (-t) * ((γ + α) ^ (p : ℂ)).im := by
      simp [Complex.mul_re]
    rw [hre]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (le_of_lt (mem_lowerHalfPlane_iff.mp hγα_p_low))
  let c : ℝ := (((n : ℝ) - 1) / (n : ℝ)) * (-((γ + α) ^ (p : ℂ)).im)
  have hc_pos : 0 < c := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnum_pos : 0 < (n : ℝ) - 1 := by linarith
    have : 0 < ((n : ℝ) - 1) / (n : ℝ) := div_pos hnum_pos hn_rpos
    have : 0 < -((γ + α) ^ (p : ℂ)).im := neg_pos.mpr (mem_lowerHalfPlane_iff.mp hγα_p_low)
    dsimp [c]; positivity
  have h1p_pos : 0 < -1 / p := div_pos_of_neg_of_neg (by norm_num) hp0
  let dom : ℝ → ℝ := fun u ↦ u ^ (-1 / p - 1) * Real.exp (-(c * u))
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi h1p_pos hc_pos
  have hψ_dom : ∀ u : ℝ, 0 < u → u ^ (-1 / p - 1) * ‖ψ (-u / (n : ℝ))‖ ^ (n - 1) ≤ dom u := by
    intro u hu
    dsimp [dom, ψ]
    gcongr
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hre : (I * ((-u / (n : ℝ) : ℝ) : ℂ) * (γ + α) ^ (p : ℂ)).re =
        (u / (n : ℝ)) * ((γ + α) ^ (p : ℂ)).im := by
      simp [Complex.mul_re]; ring
    rw [hre]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ n)
    rw [hcast]
    dsimp [c]
    have h_alg_c :
        ((n : ℝ) - 1) * (u / (n : ℝ) * ((γ + α) ^ (p : ℂ)).im) =
          -(((n : ℝ) - 1) / (n : ℝ) * -((γ + α) ^ (p : ℂ)).im * u) := by
      field_simp [hn_rpos.ne']
    linarith
  have h_main := expect_powerMean_real_shift_of_charFun_cpow hn hp1 hp0 hα hX_indep hX_meas
    hX_ident hX_pos_prob hZ_int hψ_eq hψ_bound hdom_int hψ_dom
  have h_pow_n : ∀ u : ℝ,
      (ψ (-u / (n : ℝ))) ^ n = Complex.exp (-I * (u : ℂ) * (γ + α) ^ (p : ℂ)) := by
    intro u
    dsimp [ψ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast
    have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    calc
      (n : ℂ) * (I * (-(u : ℂ) / (n : ℂ)) * (γ + α) ^ (p : ℂ))
          = -(((n : ℂ) * (I * (u : ℂ) * (γ + α) ^ (p : ℂ))) / (n : ℂ)) := by ring
      _ = -(I * (u : ℂ) * (γ + α) ^ (p : ℂ)) := by rw [mul_div_cancel_left₀ _ hn_c]
      _ = -I * (u : ℂ) * (γ + α) ^ (p : ℂ) := by ring
  simp_rw [h_pow_n] at h_main
  have hlam : (1 / (p : ℂ)) ∈ leftHalfPlane := by
    have hcast : (1 / (p : ℂ)) = ((1 / p : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, mem_leftHalfPlane_iff, Complex.ofReal_re]
    exact one_div_neg.mpr hp0
  have h_eval := integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane hlam hγα_p_low
  rw [h_eval] at h_main
  have h_cpow_inv : ((γ + α) ^ (p : ℂ)) ^ (1 / (p : ℂ)) = γ + α := by
    have hcast : (1 / (p : ℂ)) = ((1 / p : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact cpow_ofReal_cpow_ofReal_inv_of_mem_upperHalfPlane hγα hp1 (by linarith) hp0.ne
  have hGamma_ne : Complex.Gamma (-1 / (p : ℂ)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    have hre_lhs : (-1 / (p : ℂ)).re = -1 / p := by simp
    simp [hre_lhs] at hre
    linarith
  have h_I_ne : (-I : ℂ) ^ (-(1 / (p : ℂ))) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (neg_ne_zero.mpr I_ne_zero))
  rw [h_cpow_inv] at h_main
  have h_cancel :
      (-I : ℂ) ^ (-(1 / (p : ℂ))) *
          ∫ ω, complexPowerMean p (fun j ↦ (X j ω : ℂ) + α) ∂P =
        (-I : ℂ) ^ (-(1 / (p : ℂ))) * (γ + α) := by
    rw [h_main]
    have harg_eq : -1 / (p : ℂ) = -(1 / (p : ℂ)) := by ring
    rw [← harg_eq]
    calc
      (Complex.Gamma (-1 / (p : ℂ)))⁻¹ *
          ((γ + α) * (-I : ℂ) ^ (-1 / (p : ℂ)) * Complex.Gamma (-1 / (p : ℂ)))
          = ((Complex.Gamma (-1 / (p : ℂ)))⁻¹ * Complex.Gamma (-1 / (p : ℂ))) *
              ((-I : ℂ) ^ (-1 / (p : ℂ)) * (γ + α)) := by ring
      _ = (-I : ℂ) ^ (-1 / (p : ℂ)) * (γ + α) := by
          rw [inv_mul_cancel₀ hGamma_ne, one_mul]
  exact mul_left_cancel₀ h_I_ne h_cancel

end Papers.arxiv_2312_02698
