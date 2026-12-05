module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, "Generalized Bohr
   inequalities for certain classes of functions and their applications", arXiv:2308.13188 (v1),
   https://arxiv.org/abs/2308.13188. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13188.BohrRogosinski
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.Complex.BohrInequality.KayumovPonnusamy
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.NhdsWithin

/-!
# Generalized and Refined Bohr Inequalities for $\mathcal{B}$

Formalizes Section 1 (classical Bohr inequality) and Section 2 (Theorem 2.1, Corollary 2.1,
Remark 2.1, and Section 2.1(I) refined Bohr applications) of Molla Basir Ahamed,
*Generalized Bohr inequalities for certain classes of functions and their applications*,
`arXiv:2308.13188v1`, under standard Lean axioms.

## Main declarations

- `classical_bohr_ineq`, `classical_bohr_ineq_sharp`: Bohr's classical inequality
  $M_f(r) \le 1$ for $0 \le r \le 1/3$ and sharpness of $1/3$.
- `generalized_bohr_ineq_C`, `generalized_bohr_sharp_of_linear_exceeds`,
  `generalized_bohr_ineq_A`, `generalized_bohr_ineq_A_sharp`,
  `generalized_bohr_deriv_sufficient`: generalized Bohr inequalities for
  $\mathcal{C}_f(\varphi, \Phi, p, r)$ and $A_f(\varphi, p, r)$ over $p \in (0, 2]$, sharpness,
  and the derivative sufficiency criterion.
- `generalized_bohr_C_counterexample_p_gt_two`, `generalized_bohr_A_counterexample_p_gt_two`,
  `generalized_bohr_C_sharpness_counterexample_pos_Phi`: counterexamples to the printed exponent
  range $p \in (0, 2\pi]$ when $p > 2$ and to the unadjusted $\Phi_k > 0$ sharpness condition.
- `app_I_i_a_refined`, `app_I_i_a_sharp`, `app_I_i_b_refined`, `app_I_i_b_sharp`,
  `app_I_ii_refined_schwarz`, `app_I_ii_sharp`, `app_I_ii_literal_counterexample`,
  `app_I_iii_refined_schwarz`, `app_I_iii_sharp`, `app_I_iii_literal_counterexample`,
  `app_I_iv_a_lacunary`, `app_I_iv_a_sharp`, `app_I_iv_b_lacunary`, `app_I_iv_b_sharp`:
  refined Bohr inequalities (Section 2.1(I)), sharpness, and counterexamples to printed index/origin
  typos.

## Source correspondence

- `main.tex`: Section 1 (line 249), `\label{B-thm-4.2}`
  (Theorem 2.1, lines 267–295, 444–491), `\label{Cor-2.1}` (Corollary 2.1, lines 297–307),
  Remark 2.1 (lines 308–313), and Section 2.1 Applications (I)(i)–(iv) (lines 314–389).

## Formalization notes

- `\label{B-thm-4.2}` (`main.tex:272, 287–290`) and `\label{Cor-2.1}` (`main.tex:298`):
  the printed exponent range $p \in (0, 2\pi]$ fails for $p \in (2, 2\pi]$
  (`generalized_bohr_C_counterexample_p_gt_two`, `generalized_bohr_A_counterexample_p_gt_two`);
  the repaired sharp range is $p \in (0, 2]$. In addition, when $\Phi_k > 0$, $(1 - a^2)^2 =
  O((1 - a)^2)$ as $a \to 1^-$, so $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) +
  \Phi_k(r)\varphi_k(r)^2)$ does not prevent improving $R$
  (`generalized_bohr_C_sharpness_counterexample_pos_Phi`); sharpness holds whenever
  $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$
  (`generalized_bohr_sharp_of_linear_exceeds`).
- Section 2.1 `(I)(ii)` (`main.tex:346`) and `(I)(iii)` (`main.tex:368`): both omit $f(0) = 0$;
  `(I)(ii)` prints $\sum_{k=1}^\infty$ for $\sum_{k=2}^\infty$ (`app_I_ii_literal_counterexample`),
  and `(I)(iii)` prints an extra $r^{-1}$ factor (`app_I_iii_literal_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real ENNReal NNReal BigOperators

namespace Papers.arxiv_2308_13188

/-! ### Private Helper Lemmas -/

section Helpers

private lemma summable_norm_taylorCoeffAtZero_succ_mul_pow {f : ℂ → ℂ}
    (hf : Complex.IsUnitDiscSelfMap f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) :=
  (summable_nat_add_iff (f := fun n ↦ ‖Complex.taylorCoeffAtZero f n‖ * r ^ n) 1).mpr
    (Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
      (abs_lt.mpr ⟨by linarith, hr1⟩))

private lemma taylorCoeffAtZero_eq_of_hasSum_ball {f : ℂ → ℂ} {c : ℕ → ℂ}
    (h : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z)) (k : ℕ) :
    Complex.taylorCoeffAtZero f k = c k := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp : HasFPowerSeriesAt f p 0 := hasFPowerSeriesAt_iff.mpr <|
    (eventually_of_mem (ball_mem_nhds (0 : ℂ) zero_lt_one) h).mono fun z hz ↦ by
      rw [zero_add]
      exact hz.congr_fun fun n ↦ by simp [p, mul_comm]
  simpa [p, Complex.taylorCoeffAtZero_def, div_eq_inv_mul, mul_comm] using congrArg
    (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q.coeff k)
    (hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp)

private lemma carlson_pvw_series {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 0‖ ^ 2) * (r / (1 - r)) := by
  have htail := lemma_3_2_carlson_pvw_tail hf (le_refl 1) hr0 hr1
  dsimp only at htail
  have h1 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (1 + k)‖ * r ^ (1 + k)) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1) :=
    tsum_congr fun k ↦ by rw [add_comm 1 k]
  have h2 : (∑' k : ℕ,
      ‖Complex.taylorCoeffAtZero f ((1 - 1) / 2 + 1 + k)‖ ^ 2 *
        r ^ (2 * ((1 - 1) / 2 + 1 + k))) =
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
    tsum_congr fun k ↦ by rw [show (1 - 1) / 2 + 1 + k = k + 1 by omega]
  rw [h1, h2, pow_one, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
    zero_mul, zero_mul, add_zero] at htail
  exact htail

private lemma tsum_bohrExtremal_sq_pow {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
      r ^ (2 * (k + 1))) = (1 - a ^ 2) ^ 2 * r ^ 2 / (1 - a ^ 2 * r ^ 2) := by
  have hsq := Complex.tsum_norm_taylorCoeffAtZero_succ_sq_mul_pow_bohrExtremal
    (abs_lt.mpr ⟨by linarith, ha1⟩) (sq_nonneg r) (pow_le_one₀ hr0 hr1.le)
  rw [tsum_congr fun k ↦ by rw [pow_mul], hsq]
  ring

private lemma carlson_pvw_bohrExtremal_eq {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + a) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            r ^ (2 * (k + 1))) = (1 - a ^ 2) * (r / (1 - r)) := by
  have hlin := Complex.tsum_norm_taylorCoeffAtZero_succ_mul_pow_bohrExtremal ⟨ha0, ha1⟩ hr0 hr1
  have hsq := tsum_bohrExtremal_sq_pow ha0 ha1 hr0 hr1
  rw [hlin, hsq]
  have h1a : 1 + a ≠ 0 := by linarith
  have h1r : 1 - r ≠ 0 := by linarith
  have h1ra : 1 - r * a ≠ 0 := by nlinarith
  have h1ra_p : 1 + r * a ≠ 0 := by nlinarith
  have h1a2r2 : 1 - a ^ 2 * r ^ 2 = (1 - r * a) * (1 + r * a) := by ring
  rw [h1a2r2]
  field_simp [h1a, h1r, h1ra, h1ra_p]
  ring

private lemma subseries_isUnitDiscSelfMap {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {q : ℕ} (hq : 1 ≤ q) :
    ∃ g : ℂ → ℂ, Complex.IsUnitDiscSelfMap g ∧
      ∀ k : ℕ, Complex.taylorCoeffAtZero g k = Complex.taylorCoeffAtZero f (q * k) := by
  have hq_pos : 0 < q := hq
  let c : ℕ → ℂ := fun k ↦ Complex.taylorCoeffAtZero f (q * k)
  have hc_le : ∀ k : ℕ, ‖c k‖ ≤ 1 := by
    intro k
    cases k with
    | zero => simpa [c] using hf.norm_apply_zero_le_one
    | succ k =>
      have hpos : 1 ≤ q * (k + 1) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hq_pos.ne' k.succ_ne_zero)
      exact (hf.norm_taylorCoeffAtZero_le hpos).trans (sub_le_self _ (sq_nonneg _))
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 (r := 1) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simpa using hc_le k
  have hp_pos : 0 < p.radius := zero_lt_one.trans_le hp_rad
  let g : ℂ → ℂ := p.sum
  have mem_eball_rad : ∀ z ∈ ball (0 : ℂ) 1, z ∈ Metric.eball (0 : ℂ) p.radius := fun z hz ↦ by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact (ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)).trans_le hp_rad
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (p.hasFPowerSeriesOnBall hp_pos).differentiableOn.mono mem_eball_rad
  have hg_sum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (g z) := fun z hz ↦
    (p.hasSum (mem_eball_rad z hz)).congr_fun fun k ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have hg_coeff : ∀ k : ℕ, Complex.taylorCoeffAtZero g k = c k :=
    taylorCoeffAtZero_eq_of_hasSum_ball hg_sum
  refine ⟨g, Complex.isUnitDiscSelfMap_iff.mpr ⟨hg_diff, fun z hz ↦ ?_⟩, hg_coeff⟩
  rw [mem_ball_zero_iff]
  by_cases hz0 : z = 0
  · subst hz0
    have hg0 : g 0 = f 0 := by simpa [c] using hg_coeff 0
    rw [hg0]
    exact hf.norm_apply_zero_lt_one
  · have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let w : ℂ := ((‖z‖ ^ ((1 : ℝ) / q) : ℝ) : ℂ) *
      Complex.exp (((Complex.arg z / q : ℝ) : ℂ) * Complex.I)
    have hw_lt : ‖w‖ < 1 := by
      dsimp [w]
      rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact Real.rpow_lt_one (norm_nonneg z) hz_lt (by positivity)
    have hwq : w ^ q = z := by
      dsimp [w]
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      rw [mul_pow, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_one, ← Complex.exp_nat_mul,
        show (q : ℂ) * (((Complex.arg z / q : ℝ) : ℂ) * Complex.I) =
          (Complex.arg z : ℂ) * Complex.I by push_cast; field_simp [hqC],
        Complex.norm_mul_exp_arg_mul_I]
    let ω : ℂ := Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I)
    have hω_norm : ‖ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hωq : ω ^ q = 1 := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul,
        show (q : ℂ) * (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I) =
          (2 * Real.pi : ℂ) * Complex.I by
            push_cast; field_simp [Nat.cast_ne_zero.mpr hq_pos.ne'],
        Complex.exp_two_pi_mul_I]
    have hu_mem : ∀ j : ℕ, ω ^ j * w ∈ ball (0 : ℂ) 1 := fun j ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, hω_norm, one_pow, one_mul]
      exact hw_lt
    have hsum_j : ∀ j ∈ Finset.range q,
        HasSum (fun n : ℕ ↦ Complex.taylorCoeffAtZero f n * (ω ^ j * w) ^ n) (f (ω ^ j * w)) :=
      fun j _ ↦ Complex.hasSum_taylorCoeffAtZero_mul_pow hf.differentiableOn (hu_mem j)
    have hsum_avg : HasSum
        (fun n : ℕ ↦ (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q,
          Complex.taylorCoeffAtZero f n * (ω ^ j * w) ^ n)
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ω ^ j * w)) :=
      (hasSum_sum hsum_j).mul_left (q : ℂ)⁻¹
    have hgeom : ∀ n : ℕ, (∑ j ∈ Finset.range q, (ω ^ n) ^ j) = if q ∣ n then (q : ℂ) else 0 := by
      intro n
      by_cases hdvd : q ∣ n
      · obtain ⟨k, rfl⟩ := hdvd
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (dvd_mul_right q k))]
        have hωn : ω ^ (q * k) = 1 := by rw [pow_mul, hωq, one_pow]
        simp [hωn]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hdvd h)]
        have hne : ω ^ n ≠ 1 := by
          intro h1
          dsimp [ω] at h1
          rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
          obtain ⟨m, hm⟩ := h1
          have him : (n : ℝ) * (2 * Real.pi / q) = (m : ℝ) * (2 * Real.pi) := by
            simpa [Complex.mul_im] using congrArg Complex.im hm
          have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
          have hnm : (n : ℝ) = (m : ℝ) * (q : ℝ) := by
            have := mul_right_cancel₀ h2pi (by linear_combination him :
              ((n : ℝ) / q) * (2 * Real.pi) = (m : ℝ) * (2 * Real.pi))
            exact (div_eq_iff hqR).mp this
          have hnmZ : (n : ℤ) = m * (q : ℤ) := by exact_mod_cast hnm
          have hm0 : 0 ≤ m := by
            have hn0 : (0 : ℤ) ≤ m * (q : ℤ) := hnmZ ▸ Int.natCast_nonneg n
            exact nonneg_of_mul_nonneg_left hn0 (by exact_mod_cast hq_pos)
          lift m to ℕ using hm0
          exact hdvd ⟨m, by exact_mod_cast (by linarith : (n : ℤ) = (q : ℤ) * (m : ℤ))⟩
        rw [geom_sum_eq hne, ← pow_mul, mul_comm n q, pow_mul, hωq, one_pow, sub_self, zero_div]
    have hcongr_term : ∀ n : ℕ,
        (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, Complex.taylorCoeffAtZero f n * (ω ^ j * w) ^ n =
          if q ∣ n then Complex.taylorCoeffAtZero f n * w ^ n else 0 := fun n ↦ by
      have hfac : (∑ j ∈ Finset.range q, Complex.taylorCoeffAtZero f n * (ω ^ j * w) ^ n) =
          Complex.taylorCoeffAtZero f n * w ^ n * ∑ j ∈ Finset.range q, (ω ^ n) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j n]; ring
      rw [hfac, hgeom n]
      split_ifs with hdvd
      · have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        rw [← mul_assoc, mul_comm (q : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hqC, mul_one]
      · simp
    have hinj : Function.Injective (fun k : ℕ ↦ q * k) := fun _ _ h ↦ mul_left_cancel₀ hq_pos.ne' h
    have hzero : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ q * k) →
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, Complex.taylorCoeffAtZero f n * (ω ^ j * w) ^ n) = 0 :=
      fun n hn ↦ by
        have hndvd : ¬ (q ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
        rw [hcongr_term n, ite_eq_right_iff.mpr fun h ↦ False.elim (hndvd h)]
    have hsub := (hinj.hasSum_iff hzero).mpr hsum_avg
    have hsub' : HasSum (fun k : ℕ ↦ c k * z ^ k)
        ((q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ω ^ j * w)) :=
      hsub.congr_fun fun k ↦ by
        dsimp only [Function.comp_apply, c]
        rw [hcongr_term (q * k), ite_eq_left_iff.mpr fun h ↦ False.elim (h (dvd_mul_right q k)),
          pow_mul, hwq]
    have hg_eq : g z = (q : ℂ)⁻¹ * ∑ j ∈ Finset.range q, f (ω ^ j * w) :=
      (hg_sum z hz).unique hsub'
    rw [hg_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_lt : ‖∑ j ∈ Finset.range q, f (ω ^ j * w)‖ < ∑ _j ∈ Finset.range q, (1 : ℝ) :=
      (norm_sum_le _ _).trans_lt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hq_pos⟩
        fun j _ ↦ hf.norm_lt_one (hu_mem j))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_lt
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
    calc (q : ℝ)⁻¹ * ‖∑ j ∈ Finset.range q, f (ω ^ j * w)‖
        < (q : ℝ)⁻¹ * (q : ℝ) := mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hqR)
      _ = 1 := inv_mul_cancel₀ hqR.ne'

private lemma comp_pow_taylorCoeffAtZero {g : ℂ → ℂ} (hg : Complex.IsUnitDiscSelfMap g)
    {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    Complex.taylorCoeffAtZero (fun z ↦ g (z ^ q)) n =
      if q ∣ n then Complex.taylorCoeffAtZero g (n / q) else 0 := by
  have hq_pos : 0 < q := hq
  let c : ℕ → ℂ := fun k ↦ if q ∣ k then Complex.taylorCoeffAtZero g (k / q) else 0
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (g (z ^ q)) := by
    intro z hz
    have hzq : z ^ q ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) hq_pos.ne'
    have hgs := Complex.hasSum_taylorCoeffAtZero_mul_pow hg.differentiableOn hzq
    have hinj : Function.Injective (fun m : ℕ ↦ q * m) :=
      fun _ _ h ↦ mul_left_cancel₀ hq_pos.ne' h
    have hzero : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ q * m) → c k * z ^ k = 0 := by
      intro k hk
      have hndvd : ¬ (q ∣ k) := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
      simp [c, hndvd]
    refine (hinj.hasSum_iff hzero).mp (hgs.congr_fun fun m ↦ ?_)
    simp [c, Nat.mul_div_right m hq_pos, ← pow_mul]
  exact taylorCoeffAtZero_eq_of_hasSum_ball hsum n

end Helpers

/-! ### Generalized Bohr Inequalities (`\label{B-thm-4.2}` and `\label{Cor-2.1}`) -/

section GeneralizedBohr

private lemma half_mul_one_sub_sq_le_one_sub_rpow {p x : ℝ}
    (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hx0 : 0 ≤ x) :
    p / 2 * (1 - x ^ 2) ≤ 1 - x ^ p := by
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := p / 2) (w₂ := 1 - p / 2)
    (p₁ := x ^ 2) (p₂ := 1) (by linarith) (by linarith) (sq_nonneg x) zero_le_one (by ring)
  have hxpow : (x ^ 2) ^ (p / 2) = x ^ p := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx0]
    congr 1; push_cast; ring
  rw [hxpow, Real.one_rpow, mul_one] at hamgm
  linarith

/-- **Generalized weighted Bohr inequality** (`\label{B-thm-4.2}`, repaired exponent range
$p \in (0, 2]$): if $\varphi_k(r), \Phi_k(r) \ge 0$, $\sum_{k=1}^\infty \varphi_k(r)$ and
$\sum_{k=1}^\infty \Phi_k(r) \varphi_k(r)^2$ are summable, $f \in \mathcal{B}$, $p \in (0, 2]$,
and $\varphi_0(r) \ge \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) + \Phi_k(r) \varphi_k(r)^2)$,
then $\mathcal{C}_f(\varphi, \Phi, p, r) \le \varphi_0(r)$. -/
theorem generalized_bohr_ineq_C {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {φ Φ : ℕ → ℝ → ℝ} {p r : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hφ_nn : ∀ k : ℕ, 0 ≤ φ k r) (hΦ_nn : ∀ k : ℕ, 0 ≤ Φ (k + 1) r)
    (hφ_summ : Summable fun k : ℕ ↦ φ (k + 1) r)
    (hΦ_summ : Summable fun k : ℕ ↦ Φ (k + 1) r * φ (k + 1) r ^ 2)
    (hcond : (2 / p) * ∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2) ≤ φ 0 r) :
    bohrFunctionalC f φ Φ p r ≤ φ 0 r := by
  rw [bohrFunctionalC_def]
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
  have ha2_nn : 0 ≤ 1 - a ^ 2 := by nlinarith
  have ha2_sq_le : (1 - a ^ 2) ^ 2 ≤ 1 - a ^ 2 := by nlinarith
  have hw : ∀ k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ≤ 1 - a ^ 2 := fun k ↦ by
    simpa [a] using hf.norm_taylorCoeffAtZero_le (Nat.succ_le_succ (Nat.zero_le k))
  have hlin_s : Summable fun k : ℕ ↦ ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r :=
    (hφ_summ.mul_left (1 - a ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (hφ_nn (k + 1)))
      fun k ↦ mul_le_mul_of_nonneg_right (hw k) (hφ_nn (k + 1))
  have hlin_le : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r) ≤
      (1 - a ^ 2) * ∑' k : ℕ, φ (k + 1) r := by
    rw [← tsum_mul_left]
    exact hlin_s.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (hw k) (hφ_nn (k + 1)))
      (hφ_summ.mul_left (1 - a ^ 2))
  have hquad_term : ∀ k : ℕ,
      Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2 ≤
        (1 - a ^ 2) ^ 2 * (Φ (k + 1) r * φ (k + 1) r ^ 2) := fun k ↦ by
    have hsq : ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ (1 - a ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hw k) 2
    calc Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2
        = ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * (Φ (k + 1) r * φ (k + 1) r ^ 2) := by ring
      _ ≤ (1 - a ^ 2) ^ 2 * (Φ (k + 1) r * φ (k + 1) r ^ 2) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg (hΦ_nn k) (sq_nonneg _))
  have hquad_s : Summable fun k : ℕ ↦
      Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2 :=
    (hΦ_summ.mul_left ((1 - a ^ 2) ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (hΦ_nn k) (sq_nonneg _)) (sq_nonneg _)) hquad_term
  have hquad_le :
      (∑' k : ℕ, Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2) ≤
        (1 - a ^ 2) * ∑' k : ℕ, Φ (k + 1) r * φ (k + 1) r ^ 2 := by
    calc (∑' k : ℕ, Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2)
        ≤ ∑' k : ℕ, (1 - a ^ 2) ^ 2 * (Φ (k + 1) r * φ (k + 1) r ^ 2) :=
          hquad_s.tsum_le_tsum hquad_term (hΦ_summ.mul_left ((1 - a ^ 2) ^ 2))
      _ = (1 - a ^ 2) ^ 2 * ∑' k : ℕ, Φ (k + 1) r * φ (k + 1) r ^ 2 := tsum_mul_left
      _ ≤ (1 - a ^ 2) * ∑' k : ℕ, Φ (k + 1) r * φ (k + 1) r ^ 2 :=
          mul_le_mul_of_nonneg_right ha2_sq_le
            (tsum_nonneg fun k ↦ mul_nonneg (hΦ_nn k) (sq_nonneg _))
  have hp_ineq := mul_le_mul_of_nonneg_right
    (half_mul_one_sub_sq_le_one_sub_rpow hp0.le hp2 ha0) (hφ_nn 0)
  have hsum_add := hφ_summ.tsum_add hΦ_summ
  have hcond' : (∑' k : ℕ, φ (k + 1) r) + (∑' k : ℕ, Φ (k + 1) r * φ (k + 1) r ^ 2) ≤
      (p / 2) * φ 0 r := by
    rw [← hsum_add]
    have hmul := mul_le_mul_of_nonneg_left hcond (by positivity : 0 ≤ p / 2)
    rwa [show (p / 2) * ((2 / p) * ∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2)) =
      ∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2) by field_simp [hp0.ne']] at hmul
  have hpsi := mul_le_mul_of_nonneg_left hcond' ha2_nn
  linarith

/-- **Generalized unweighted Bohr inequality** (`\label{Cor-2.1}`, Kayumov–Khammatova–Ponnusamy,
repaired exponent range $p \in (0, 2]$): setting $\Phi_k = 0$ in `generalized_bohr_ineq_C`,
if $\varphi_0(r) \ge \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$, then
$A_f(\varphi, p, r) \le \varphi_0(r)$. -/
theorem generalized_bohr_ineq_A {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {φ : ℕ → ℝ → ℝ} {p r : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2)
    (hφ_nn : ∀ k : ℕ, 0 ≤ φ k r) (hφ_summ : Summable fun k : ℕ ↦ φ (k + 1) r)
    (hcond : (2 / p) * ∑' k : ℕ, φ (k + 1) r ≤ φ 0 r) :
    bohrFunctionalA f φ p r ≤ φ 0 r := by
  have hC := generalized_bohr_ineq_C hf hp0 hp2 hφ_nn (Φ := fun _ _ ↦ 0) (fun _ ↦ le_rfl)
    hφ_summ (by simp) (by simpa using hcond)
  simpa [bohrFunctionalC_def, bohrFunctionalA_def] using hC

/-- **Sharpness when $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$**
(`\label{Cor-2.1}` and Remark 2.1): for any $p > 0$ and non-negative summable $\varphi_k(r)$
satisfying $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$, there exists $a \in (0, 1)$
such that $f_a \in \mathcal{B}$ satisfies $A_{f_a}(\varphi, p, r) > \varphi_0(r)$. -/
theorem generalized_bohr_ineq_A_sharp {φ : ℕ → ℝ → ℝ} {p r : ℝ} (hp0 : 0 < p)
    (hφ_nn : ∀ k : ℕ, 0 ≤ φ k r) (hφ_summ : Summable fun k : ℕ ↦ φ (k + 1) r)
    (hgt : φ 0 r < (2 / p) * ∑' k : ℕ, φ (k + 1) r) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      Complex.IsUnitDiscSelfMap (Complex.bohrExtremal a) ∧
        φ 0 r < bohrFunctionalA (Complex.bohrExtremal a) φ p r := by
  set S : ℝ := ∑' k : ℕ, φ (k + 1) r
  have hgap : 0 < 2 * S - p * φ 0 r := by
    have hmul := mul_lt_mul_of_pos_left hgt hp0
    rw [show p * ((2 / p) * S) = 2 * S by field_simp [hp0.ne']] at hmul
    linarith
  set ε : ℝ := (2 * S - p * φ 0 r) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hhas : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, φ (k + 1) r) atTop (𝓝 S) :=
    hφ_summ.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (hhas.eventually (Ioi_mem_nhds (by linarith : S - ε < S))).exists
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)
  have hslope : Tendsto (fun a : ℝ ↦ (1 - a ^ p) / (1 - a)) (𝓝[<] (1 : ℝ)) (𝓝 p) := by
    refine (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)).congr' ?_
    refine Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun a ha ↦ ?_
    rw [slope_def_field, Real.one_rpow]
    have h1a : a - 1 ≠ 0 := sub_ne_zero.mpr ha.2.ne
    have h1a' : 1 - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    field_simp [h1a, h1a']; ring
  let F : ℝ → ℝ := fun a ↦
    (1 + a) * (∑ k ∈ Finset.range N, a ^ k * φ (k + 1) r) - ((1 - a ^ p) / (1 - a)) * φ 0 r
  have hF_lim : Tendsto F (𝓝[<] (1 : ℝ))
      (𝓝 ((1 + 1) * (∑ k ∈ Finset.range N, (1 : ℝ) ^ k * φ (k + 1) r) - p * φ 0 r)) := by
    have hc1 : Continuous fun a : ℝ ↦ (1 + a) * ∑ k ∈ Finset.range N, a ^ k * φ (k + 1) r := by
      fun_prop
    exact ((hc1.tendsto 1).mono_left nhdsWithin_le_nhds).sub (hslope.mul_const (φ 0 r))
  simp only [one_pow, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at hF_lim
  have hlim_pos : 0 < 2 * (∑ k ∈ Finset.range N, φ (k + 1) r) - p * φ 0 r := by
    linarith [show ε = (2 * S - p * φ 0 r) / 4 from rfl]
  obtain ⟨a, haF, ha_mem⟩ :=
    ((hF_lim.eventually (lt_mem_nhds hlim_pos)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  have ha0 : 0 < a := ha_mem.1
  have ha1 : a < 1 := ha_mem.2
  have hfB := Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  refine ⟨a, ha_mem, hfB, ?_⟩
  rw [bohrFunctionalA_def, Complex.taylorCoeffAtZero_bohrExtremal_zero,
    Complex.norm_of_nonneg ha0.le]
  have hterm_s : Summable fun k : ℕ ↦
      ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * φ (k + 1) r := by
    refine (hφ_summ.mul_left (1 - a ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (norm_nonneg _) (hφ_nn (k + 1))) fun k ↦ ?_
    rw [Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by nlinarith) (pow_le_one₀ ha0.le ha1.le)) (hφ_nn (k + 1))
  have hpart_le : (1 - a ^ 2) * (∑ k ∈ Finset.range N, a ^ k * φ (k + 1) r) ≤
      ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * φ (k + 1) r := by
    calc (1 - a ^ 2) * (∑ k ∈ Finset.range N, a ^ k * φ (k + 1) r)
        = ∑ k ∈ Finset.range N,
            ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * φ (k + 1) r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Complex.norm_taylorCoeffAtZero_bohrExtremal_succ ⟨ha0.le, ha1⟩]; ring
      _ ≤ ∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ * φ (k + 1) r :=
          hterm_s.sum_le_tsum (Finset.range N) fun k _ ↦
            mul_nonneg (norm_nonneg _) (hφ_nn (k + 1))
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha1
  have hmul_pos : 0 < (1 - a) * F a := mul_pos h1a_pos haF
  have hid : φ 0 r + (1 - a) * F a =
      a ^ p * φ 0 r + (1 - a ^ 2) * ∑ k ∈ Finset.range N, a ^ k * φ (k + 1) r := by
    dsimp [F]; field_simp [h1a_pos.ne']; ring
  linarith

/-- **Sharpness for $\mathcal{C}_f$ whenever the linear term exceeds $\varphi_0(r)$**:
for non-negative $\Phi_k(r)$, if $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$, then
there exists $a \in (0, 1)$ with $\mathcal{C}_{f_a}(\varphi, \Phi, p, r) > \varphi_0(r)$. -/
theorem generalized_bohr_sharp_of_linear_exceeds {φ Φ : ℕ → ℝ → ℝ} {p r : ℝ} (hp0 : 0 < p)
    (hφ_nn : ∀ k : ℕ, 0 ≤ φ k r) (hΦ_nn : ∀ k : ℕ, 0 ≤ Φ (k + 1) r)
    (hφ_summ : Summable fun k : ℕ ↦ φ (k + 1) r)
    (hgt : φ 0 r < (2 / p) * ∑' k : ℕ, φ (k + 1) r) :
    ∃ a ∈ Ioo (0 : ℝ) 1,
      Complex.IsUnitDiscSelfMap (Complex.bohrExtremal a) ∧
        φ 0 r < bohrFunctionalC (Complex.bohrExtremal a) φ Φ p r := by
  obtain ⟨a, ha_mem, hfB, hA⟩ := generalized_bohr_ineq_A_sharp hp0 hφ_nn hφ_summ hgt
  refine ⟨a, ha_mem, hfB, hA.trans_le ?_⟩
  rw [bohrFunctionalA_def, bohrFunctionalC_def]
  have hnn : 0 ≤ ∑' k : ℕ, Φ (k + 1) r *
      ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (mul_nonneg (hΦ_nn k) (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- **Derivative sufficiency criterion** (`main.tex:291–294, 306`): if at a root $R$ of
$\varphi_0(R) = \frac{2}{p} S(R)$ we have $d_0 < \frac{2}{p} d_1$ for the derivatives of
$\varphi_0$ and $S$, then $\varphi_0(r) < \frac{2}{p} S(r)$ holds on $(R, R + \varepsilon)$ for
some $\varepsilon > 0$. -/
theorem generalized_bohr_deriv_sufficient {φ0 S : ℝ → ℝ} {p R d0 d1 : ℝ}
    (hroot : φ0 R = (2 / p) * S R)
    (hd0 : HasDerivAt φ0 d0 R) (hd1 : HasDerivAt S d1 R)
    (hderiv_lt : d0 < (2 / p) * d1) :
    ∃ ε > 0, ∀ r ∈ Ioo R (R + ε), φ0 r < (2 / p) * S r := by
  let G : ℝ → ℝ := fun r ↦ (2 / p) * S r - φ0 r
  have hG_deriv : HasDerivAt G ((2 / p) * d1 - d0) R := (hd1.const_mul (2 / p)).sub hd0
  have hG_R : G R = 0 := by dsimp [G]; linarith
  have hd_pos : 0 < (2 / p) * d1 - d0 := sub_pos.mpr hderiv_lt
  have hslope := hG_deriv.tendsto_slope.mono_left (nhdsGT_le_nhdsNE R)
  have hev := hslope.eventually (lt_mem_nhds hd_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  refine ⟨ε, hε, fun r hr ↦ ?_⟩
  have hr_dist : dist r R < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.1)]; linarith [hr.2]
  have hsl := hball hr_dist (mem_Ioi.mpr hr.1)
  rw [slope_def_field, hG_R, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hr.1)] at hsl
  dsimp [G] at hsl; linarith

/-- **Counterexample to `\label{Cor-2.1}` (`main.tex:298`) for $p \in (2, 2\pi]$**:
at $p = 4 \in (0, 2\pi]$, there exist continuous non-negative $\varphi_k$ with minimal positive
root $R_1 = 2/3 \in (0, 1)$ of $\varphi_0(r) = \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$,
$\varphi_0(r) > \frac{2}{p} \sum_{k=1}^\infty \varphi_k(r)$ on $[0, R_1)$, and $f \in \mathcal{B}$
with $A_f(\varphi, 4, R_1) > \varphi_0(R_1)$. -/
theorem generalized_bohr_A_counterexample_p_gt_two :
    let p : ℝ := 4
    let φ : ℕ → ℝ → ℝ := fun k r ↦ if k = 0 then 1 else if k = 1 then 3 * r else 0
    let R₁ : ℝ := 2 / 3
    p ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧
      (∀ k : ℕ, Continuous (φ k) ∧ ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ φ k r) ∧
      (∀ r ∈ Ico (0 : ℝ) R₁, (2 / p) * (∑' k : ℕ, φ (k + 1) r) < φ 0 r) ∧
      φ 0 R₁ = (2 / p) * (∑' k : ℕ, φ (k + 1) R₁) ∧
      ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ φ 0 R₁ < bohrFunctionalA f φ p R₁ := by
  intro p φ R₁
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have htsum : ∀ r : ℝ, (∑' k : ℕ, φ (k + 1) r) = 3 * r := fun r ↦ by
    rw [tsum_eq_single 0]
    · simp [φ]
    · intro k hk; dsimp [φ]
      rw [ite_eq_right (by omega)]
  refine ⟨⟨by dsimp [p]; norm_num, by dsimp [p]; linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, fun r hr ↦ ?_⟩
    · dsimp [φ]; split_ifs <;> fun_prop
    · dsimp [φ]; split_ifs <;> linarith [hr.1]
  · intro r hr
    rw [htsum r]; dsimp [φ, p, R₁] at hr ⊢; linarith [hr.2]
  · rw [htsum R₁]; dsimp [φ, p, R₁]; norm_num
  · let f : ℂ → ℂ := fun z ↦ (9 / 10 : ℂ) * z
    have hfB : Complex.IsUnitDiscSelfMap f := by
      rw [Complex.isUnitDiscSelfMap_iff]
      refine ⟨(differentiableOn_const _).mul differentiableOn_id, fun z hz ↦ ?_⟩
      rw [mem_ball_zero_iff] at hz ⊢
      dsimp [f]; rw [norm_mul, show ‖(9 / 10 : ℂ)‖ = 9 / 10 by norm_num]; linarith
    refine ⟨f, hfB, ?_⟩
    rw [bohrFunctionalA_def]
    have hf0 : Complex.taylorCoeffAtZero f 0 = 0 := by simp [f]
    have hf1 : Complex.taylorCoeffAtZero f 1 = (9 / 10 : ℂ) := by
      rw [Complex.taylorCoeffAtZero_one]
      have hd : HasDerivAt f (9 / 10 : ℂ) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (9 / 10 : ℂ)
      exact hd.deriv
    have hsum_f : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) R₁) =
        (9 / 10) * (3 * R₁) := by
      rw [tsum_eq_single 0]
      · simp [φ, hf1]
      · intro k hk; dsimp [φ]
        rw [ite_eq_right (by omega), mul_zero]
    rw [hf0, hsum_f]
    dsimp [φ, p, R₁]
    norm_num

/-- **Counterexample to `\label{B-thm-4.2}` (`main.tex:272`) for $p \in (2, 2\pi]$**. -/
theorem generalized_bohr_C_counterexample_p_gt_two :
    let p : ℝ := 4
    let φ : ℕ → ℝ → ℝ := fun k r ↦ if k = 0 then 1 else if k = 1 then 3 * r else 0
    let Φ : ℕ → ℝ → ℝ := fun _ _ ↦ 0
    let R : ℝ := 2 / 3
    p ∈ Ioc (0 : ℝ) (2 * Real.pi) ∧
      (∀ r ∈ Ico (0 : ℝ) R,
        (2 / p) * (∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2)) < φ 0 r) ∧
      φ 0 R = (2 / p) * (∑' k : ℕ, (φ (k + 1) R + Φ (k + 1) R * φ (k + 1) R ^ 2)) ∧
      ∃ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f ∧ φ 0 R < bohrFunctionalC f φ Φ p R := by
  intro p φ Φ R
  obtain ⟨hp, _, hlt, heq, f, hfB, hA⟩ := generalized_bohr_A_counterexample_p_gt_two
  refine ⟨hp, ?_, ?_, f, hfB, ?_⟩
  · intro r hr; simpa [p, φ, Φ, R] using hlt r hr
  · simpa [p, φ, Φ, R] using heq
  · simpa [bohrFunctionalC_def, bohrFunctionalA_def, p, φ, Φ, R] using hA

/-- **Counterexample to the $\Phi_k > 0$ sharpness claim in `\label{B-thm-4.2}`
(`main.tex:287–290`)**: for $p = 1$, $\varphi_0 = 1$, $\varphi_1(r) = r$, $\Phi_1(r) = 4$, and
$\varphi_{k \ge 2} = \Phi_{k \ge 2} = 0$, the minimal positive root of
$\varphi_0(r) = \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) + \Phi_k(r) \varphi_k(r)^2)$ is
$R = 1/4$, $\varphi_0(r) < \frac{2}{p} \sum_{k=1}^\infty (\varphi_k(r) + \Phi_k(r)\varphi_k(r)^2)$
for all $r > 1/4$, yet $\mathcal{C}_f(\varphi, \Phi, 1, r) \le \varphi_0(r)$ holds for **every**
$f \in \mathcal{B}$ on $[0, 1/3]$. -/
theorem generalized_bohr_C_sharpness_counterexample_pos_Phi :
    let p : ℝ := 1
    let φ : ℕ → ℝ → ℝ := fun k r ↦ if k = 0 then 1 else if k = 1 then r else 0
    let Φ : ℕ → ℝ → ℝ := fun k _ ↦ if k = 1 then 4 else 0
    let R : ℝ := 1 / 4
    (∀ r ∈ Ico (0 : ℝ) R,
      (2 / p) * (∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2)) < φ 0 r) ∧
      φ 0 R = (2 / p) * (∑' k : ℕ, (φ (k + 1) R + Φ (k + 1) R * φ (k + 1) R ^ 2)) ∧
      (∀ r > R, φ 0 r < (2 / p) * (∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2))) ∧
      R < 1 / 3 ∧
      ∀ f : ℂ → ℂ, Complex.IsUnitDiscSelfMap f → ∀ r ∈ Icc (0 : ℝ) (1 / 3),
        bohrFunctionalC f φ Φ p r ≤ φ 0 r := by
  intro p φ Φ R
  have htsum : ∀ r : ℝ,
      (∑' k : ℕ, (φ (k + 1) r + Φ (k + 1) r * φ (k + 1) r ^ 2)) = r + 4 * r ^ 2 := fun r ↦ by
    rw [tsum_eq_single 0]
    · simp [φ, Φ]
    · intro k hk; dsimp [φ, Φ]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  refine ⟨?_, ?_, ?_, by dsimp [R]; norm_num, ?_⟩
  · intro r hr; rw [htsum r]; dsimp [φ, p, R] at hr ⊢
    have hfac : 2 / 1 * (r + 4 * r ^ 2) - 1 = (4 * r - 1) * (2 * r + 1) := by ring
    have hneg : (4 * r - 1) * (2 * r + 1) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [hr.2]) (by linarith [hr.1])
    linarith
  · rw [htsum R]; dsimp [φ, p, R]; norm_num
  · intro r hr; rw [htsum r]; dsimp [φ, p, R] at hr ⊢
    have hfac : 2 / 1 * (r + 4 * r ^ 2) - 1 = (4 * r - 1) * (2 * r + 1) := by ring
    have hpos : 0 < (4 * r - 1) * (2 * r + 1) := mul_pos (by linarith) (by linarith)
    linarith
  · intro f hf r hr
    rw [bohrFunctionalC_def]
    have hlin : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * φ (k + 1) r) =
        ‖Complex.taylorCoeffAtZero f 1‖ * r := by
      rw [tsum_eq_single 0]
      · simp [φ]
      · intro k hk; dsimp [φ]
        rw [ite_eq_right (by omega), mul_zero]
    have hquad : (∑' k : ℕ,
        Φ (k + 1) r * ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * φ (k + 1) r ^ 2) =
        4 * ‖Complex.taylorCoeffAtZero f 1‖ ^ 2 * r ^ 2 := by
      rw [tsum_eq_single 0]
      · simp [φ, Φ]
      · intro k hk; dsimp [φ, Φ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    rw [hlin, hquad]
    dsimp [φ, p]
    rw [Real.rpow_one, mul_one]
    set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
    have hw : ‖Complex.taylorCoeffAtZero f 1‖ ≤ 1 - a ^ 2 := by
      simpa [a] using hf.norm_taylorCoeffAtZero_le (le_refl 1)
    have h1 : ‖Complex.taylorCoeffAtZero f 1‖ * r ≤ (1 - a ^ 2) * (1 / 3) :=
      (mul_le_mul_of_nonneg_right hw hr.1).trans
        (mul_le_mul_of_nonneg_left hr.2 (by nlinarith))
    have h2 : 4 * ‖Complex.taylorCoeffAtZero f 1‖ ^ 2 * r ^ 2 ≤ (4 / 9) * (1 - a ^ 2) ^ 2 := by
      have hsq1 : ‖Complex.taylorCoeffAtZero f 1‖ ^ 2 ≤ (1 - a ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw 2
      have hsq2 : r ^ 2 ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ hr.1 hr.2 2
      calc 4 * ‖Complex.taylorCoeffAtZero f 1‖ ^ 2 * r ^ 2
          ≤ 4 * (1 - a ^ 2) ^ 2 * (1 / 3 : ℝ) ^ 2 := by
            have := mul_le_mul hsq1 hsq2 (sq_nonneg r) (sq_nonneg _)
            linarith
        _ = (4 / 9) * (1 - a ^ 2) ^ 2 := by ring
    have hpoly : a + (1 - a ^ 2) * (1 / 3) + (4 / 9) * (1 - a ^ 2) ^ 2 ≤ 1 := by
      have hid : 1 - (a + (1 - a ^ 2) * (1 / 3) + (4 / 9) * (1 - a ^ 2) ^ 2) =
          (1 - a) * (2 * a - 1) ^ 2 * (a + 2) / 9 := by ring
      have hnn : 0 ≤ (1 - a) * (2 * a - 1) ^ 2 * (a + 2) / 9 :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by linarith))
          (by norm_num)
      linarith
    linarith

end GeneralizedBohr

/-! ### Classical Bohr Inequality (Section 1) -/

section ClassicalBohr

/-- **Classical Bohr inequality** (`main.tex:249`): for every $f \in \mathcal{B}$ and
$0 \le r \le 1/3$, $M_f(r) = \sum_{n=0}^\infty |a_n| r^n \le 1$. -/
theorem classical_bohr_ineq {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    Complex.bohrMajorant f r ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
    (abs_lt.mpr ⟨by linarith, hr1⟩)
  rw [Complex.bohrMajorant_def, ← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  let φ : ℕ → ℝ → ℝ := fun k x ↦ x ^ k
  have hA := generalized_bohr_ineq_A hf (φ := φ) (p := 1) (r := r) zero_lt_one (by norm_num)
    (fun k ↦ pow_nonneg hr0 k)
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective)
    (by
      dsimp [φ]; rw [pow_zero]
      have hgeo : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
        simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
      rw [hgeo, div_one, mul_div_assoc', div_le_one (by linarith)]
      linarith)
  rw [bohrFunctionalA_def, Real.rpow_one] at hA
  dsimp [φ] at hA
  rw [pow_zero, mul_one] at hA
  simpa [add_comm 1] using hA

/-- **Sharpness of $1/3$ in the classical Bohr inequality**: for every $r \in (1/3, 1)$, there
exists $a \in (0, 1)$ with $M_{f_a}(r) > 1$. -/
theorem classical_bohr_ineq_sharp {r : ℝ} (hr_gt : 1 / 3 < r) (hr1 : r < 1) :
    ∃ a ∈ Ioo (0 : ℝ) 1, Complex.IsUnitDiscSelfMap (Complex.bohrExtremal a) ∧
      1 < Complex.bohrMajorant (Complex.bohrExtremal a) r := by
  have hr0 : 0 ≤ r := by linarith
  let φ : ℕ → ℝ → ℝ := fun k x ↦ x ^ k
  have hgeo : (∑' k : ℕ, φ (k + 1) r) = r / (1 - r) := by
    dsimp [φ]; simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  obtain ⟨a, ha_mem, hfB, hA⟩ := generalized_bohr_ineq_A_sharp (φ := φ) (p := 1) (r := r)
    zero_lt_one (fun k ↦ pow_nonneg hr0 k)
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective)
    (by
      rw [hgeo]; dsimp [φ]; rw [pow_zero, div_one, mul_div_assoc', one_lt_div (by linarith)]
      linarith)
  refine ⟨a, ha_mem, hfB, ?_⟩
  have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
    (abs_lt.mpr ⟨by linarith, hr1⟩)
  rw [Complex.bohrMajorant_def, ← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  rw [bohrFunctionalA_def, Real.rpow_one] at hA
  dsimp [φ] at hA
  rw [pow_zero, mul_one] at hA
  simpa [add_comm 1] using hA

end ClassicalBohr

/-! ### Section 2.1(I): Refined Bohr Inequalities and Sharpness -/

section RefinedApplications

/-- **Section 2.1 `(I)(i)(a)`** (`main.tex:321–325`, Ponnusamy–Vijayakumar–Wirths):
for $f \in \mathcal{B}$, $a = |a_0|$, and $0 \le r \le 1 / (2 + a)$,
$\sum_{k=0}^\infty |a_k| r^k + \left(\frac{1}{1+a} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k} \le 1$. -/
theorem app_I_i_a_refined {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (2 + ‖Complex.taylorCoeffAtZero f 0‖)) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
  have hr_half : r ≤ 1 / 2 := hr.trans (by gcongr; linarith)
  have hr1 : r < 1 := by linarith
  have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hf.differentiableOn
    (abs_lt.mpr ⟨by linarith, hr1⟩)
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  have hcpvw := carlson_pvw_series hf hr0 hr1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h2a : 0 < 2 + a := by linarith
  have hr_mul : (2 + a) * r ≤ 1 := by rwa [le_div_iff₀ h2a, mul_comm] at hr
  have hbound : a + (1 - a ^ 2) * (r / (1 - r)) ≤ 1 := by
    have hid : 1 - (a + (1 - a ^ 2) * (r / (1 - r))) =
        (1 - a) * (1 - (2 + a) * r) / (1 - r) := by field_simp [h1r.ne']; ring
    have hnn : 0 ≤ 1 - (a + (1 - a ^ 2) * (r / (1 - r))) := by
      rw [hid]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h1r.le
    linarith
  linarith

/-- **Sharpness of $1/(2+a)$ and $1/(1+a)$ in Section 2.1 `(I)(i)(a)`** (`main.tex:325`). -/
theorem app_I_i_a_sharp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let f := Complex.bohrExtremal a
    Complex.IsUnitDiscSelfMap f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      (∀ r ∈ Ioo (1 / (2 + a)) 1,
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
          (1 / (1 + a) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))) ∧
      (∀ C > 1 / (1 + a),
        let r := 1 / (2 + a)
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f k‖ * r ^ k) +
          (C + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))) := by
  intro f
  have hfB : Complex.IsUnitDiscSelfMap f :=
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hf0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    dsimp only [f]
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0]
  refine ⟨hfB, hf0, ?_, ?_⟩
  · intro r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr.1
    have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
      (abs_lt.mpr ⟨by linarith, hr.2⟩)
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, hf0]
    dsimp only [f]
    rw [add_assoc, carlson_pvw_bohrExtremal_eq ha0 ha1 hr0.le hr.2]
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have h2a_gt : 1 < (2 + a) * r := by
      have := hr.1; rwa [div_lt_iff₀ (by linarith : 0 < 2 + a), mul_comm] at this
    have hid : a + (1 - a ^ 2) * (r / (1 - r)) - 1 =
        (1 - a) * ((2 + a) * r - 1) / (1 - r) := by field_simp [h1r.ne']; ring
    have hpos : 0 < (1 - a) * ((2 + a) * r - 1) / (1 - r) :=
      div_pos (mul_pos (by linarith) (by linarith)) h1r
    linarith
  · intro C hC r
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
    have hs := Complex.summable_norm_taylorCoeffAtZero_mul_pow hfB.differentiableOn
      (abs_lt.mpr ⟨by linarith, hr1⟩)
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, hf0]
    dsimp only [f]
    have hbase := carlson_pvw_bohrExtremal_eq ha0 ha1 hr0.le hr1
    have hval : a + (1 - a ^ 2) * (r / (1 - r)) = 1 := by
      have h2a : 2 + a ≠ 0 := by linarith
      have hr_mul : (2 + a) * r = 1 := by dsimp [r]; exact mul_one_div_cancel h2a
      have hr_div : r / (1 - r) = 1 / (1 + a) := by
        rw [div_eq_div_iff (sub_pos.mpr hr1).ne' (by linarith : 1 + a ≠ 0)]
        linarith
      rw [hr_div]
      have h1a : 1 + a ≠ 0 := by linarith
      rw [show (1 - a ^ 2) * (1 / (1 + a)) = 1 - a by
        rw [mul_one_div, div_eq_iff h1a]; ring]
      ring
    have hsq_pos : 0 < ∑' k : ℕ,
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) := by
      rw [tsum_bohrExtremal_sq_pow ha0 ha1 hr0.le hr1]
      have har2 : a ^ 2 * r ^ 2 < 1 := by
        rw [← mul_pow]; exact pow_lt_one₀ (mul_nonneg ha0 hr0.le) (by nlinarith) two_ne_zero
      exact div_pos (mul_pos (sq_pos_of_pos (by nlinarith)) (sq_pos_of_pos hr0)) (by linarith)
    have hextra : 0 < (C - 1 / (1 + a)) *
        ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
          r ^ (2 * (k + 1)) :=
      mul_pos (sub_pos.mpr hC) hsq_pos
    have hsplit_C : (C + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            r ^ (2 * (k + 1))) =
        (1 / (1 + a) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            r ^ (2 * (k + 1))) +
        (C - 1 / (1 + a)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            r ^ (2 * (k + 1))) := by ring
    linarith

/-- **Section 2.1 `(I)(i)(b)`** (`main.tex:326–330`, Ponnusamy–Vijayakumar–Wirths):
for $f \in \mathcal{B}$, $a = |a_0|$, and $0 \le r \le 1/2$,
$a^2 + \sum_{k=1}^\infty |a_k| r^k + \left(\frac{1}{1+a} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k} \le 1$. -/
theorem app_I_i_b_refined {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1))) ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have hcpvw := carlson_pvw_series hf hr0 hr1
  set a : ℝ := ‖Complex.taylorCoeffAtZero f 0‖
  have ha1 : a < 1 := by simpa [a] using hf.norm_apply_zero_lt_one
  have hr_div : r / (1 - r) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hmul : (1 - a ^ 2) * (r / (1 - r)) ≤ 1 - a ^ 2 :=
    mul_le_of_le_one_right (by nlinarith [norm_nonneg (Complex.taylorCoeffAtZero f 0)]) hr_div
  linarith

/-- **Sharpness of $1/2$ and $1/(1+a)$ in Section 2.1 `(I)(i)(b)`** (`main.tex:330`). -/
theorem app_I_i_b_sharp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    let f := Complex.bohrExtremal a
    Complex.IsUnitDiscSelfMap f ∧ ‖Complex.taylorCoeffAtZero f 0‖ = a ∧
      (∀ r ∈ Ioo (1 / 2 : ℝ) 1,
        1 < a ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + a) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)))) ∧
      (∀ C > 1 / (1 + a),
        1 < a ^ 2 +
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * (1 / 2 : ℝ) ^ (k + 1)) +
          (C + (1 / 2 : ℝ) / (1 - 1 / 2)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * (1 / 2 : ℝ) ^ (2 * (k + 1)))) := by
  intro f
  have hfB : Complex.IsUnitDiscSelfMap f :=
    Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hf0 : ‖Complex.taylorCoeffAtZero f 0‖ = a := by
    dsimp only [f]
    rw [Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0]
  refine ⟨hfB, hf0, ?_, ?_⟩
  · intro r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    dsimp only [f]
    rw [add_assoc, carlson_pvw_bohrExtremal_eq ha0 ha1 hr0 hr.2]
    have hgt1 : 1 < r / (1 - r) := by rw [one_lt_div (by linarith [hr.2])]; linarith [hr.1]
    have hpos : 0 < 1 - a ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hgt1 hpos]
  · intro C hC
    dsimp only [f]
    have hbase := carlson_pvw_bohrExtremal_eq ha0 ha1 (r := 1 / 2) (by norm_num) (by norm_num)
    have hr_one : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [hr_one, mul_one] at hbase
    have hsq_pos : 0 < ∑' k : ℕ,
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (k + 1)) := by
      rw [tsum_bohrExtremal_sq_pow ha0 ha1 (by norm_num) (by norm_num)]
      exact div_pos (mul_pos (sq_pos_of_pos (by nlinarith)) (by norm_num))
        (by nlinarith [sq_nonneg a])
    have hextra : 0 < (C - 1 / (1 + a)) *
        ∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
          (1 / 2 : ℝ) ^ (2 * (k + 1)) :=
      mul_pos (sub_pos.mpr hC) hsq_pos
    have hsplit_C : (C + (1 / 2 : ℝ) / (1 - 1 / 2)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            (1 / 2 : ℝ) ^ (2 * (k + 1))) =
        (1 / (1 + a) + (1 / 2 : ℝ) / (1 - 1 / 2)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            (1 / 2 : ℝ) ^ (2 * (k + 1))) +
        (C - 1 / (1 + a)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (k + 1)‖ ^ 2 *
            (1 / 2 : ℝ) ^ (2 * (k + 1))) := by ring
    rw [hr_one] at hsplit_C ⊢
    linarith

private lemma carlson_pvw_dslope_zero {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f)
    (hf0 : f 0 = 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1))) ≤
      (1 - ‖Complex.taylorCoeffAtZero f 1‖ ^ 2) * (r / (1 - r)) := by
  have ⟨hf_diff, hf_maps⟩ := Complex.isUnitDiscSelfMap_iff.mp hf
  let g : ℂ → ℂ := dslope f 0
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 zero_lt_one)).mpr hf_diff
  have hg_le : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; dsimp [g]; rw [dslope_same, ← Complex.taylorCoeffAtZero_one]
      simpa [hf0] using hf.norm_taylorCoeffAtZero_le (le_refl 1)
    · dsimp [g]
      rw [dslope_of_ne _ hz0, slope_def_module, sub_zero, hf0, sub_zero, smul_eq_mul, norm_mul,
        norm_inv]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hsch : ‖f z‖ ≤ ‖z‖ :=
        Complex.norm_le_norm_of_mapsTo_ball hf_diff (fun w hw ↦ ball_subset_closedBall (hf_maps hw))
          hf0 (mem_ball_zero_iff.mp hz)
      exact (inv_mul_le_iff₀ hz_pos).mpr (by linarith)
  have hg_coeff : ∀ m : ℕ, Complex.taylorCoeffAtZero g m = Complex.taylorCoeffAtZero f (m + 1) := by
    intro m
    let c : ℕ → ℂ := fun k ↦ Complex.taylorCoeffAtZero f (k + 1)
    have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (g z) := by
      intro z hz
      have hfs := Complex.hasSum_taylorCoeffAtZero_mul_pow hf.differentiableOn hz
      by_cases hz0 : z = 0
      · subst hz0; dsimp [g, c]; rw [dslope_same, ← Complex.taylorCoeffAtZero_one]
        have hite : (fun k : ℕ ↦ Complex.taylorCoeffAtZero f (k + 1) * (0 : ℂ) ^ k) =
            fun k ↦ if k = 0 then Complex.taylorCoeffAtZero f 1 else 0 := by
          ext k; cases k <;> simp
        rw [hite]; exact hasSum_ite_eq 0 _
      · dsimp [g, c]
        rw [dslope_of_ne _ hz0, slope_def_module, sub_zero, hf0, sub_zero, smul_eq_mul]
        have h1 : HasSum (fun k : ℕ ↦ Complex.taylorCoeffAtZero f (k + 1) * z ^ (k + 1))
            (f z) := by
          simpa [Finset.sum_range_one, hf0] using (hasSum_nat_add_iff' 1).mpr hfs
        refine (h1.mul_left z⁻¹).congr_fun fun k ↦ ?_
        rw [pow_succ']; field_simp [hz0]
    exact taylorCoeffAtZero_eq_of_hasSum_ball hsum m
  have hfin : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑ m ∈ Finset.range N,
            ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1))) ≤
        (1 - ‖Complex.taylorCoeffAtZero f 1‖ ^ 2) * (r / (1 - r)) := fun N ↦ by
    let LHS : ℝ → ℝ := fun ρ ↦
      (∑ m ∈ Finset.range N, (ρ * ‖Complex.taylorCoeffAtZero f (m + 2)‖) * r ^ (m + 1)) +
        (1 / (1 + ρ * ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑ m ∈ Finset.range N,
            (ρ * ‖Complex.taylorCoeffAtZero f (m + 2)‖) ^ 2 * r ^ (2 * (m + 1)))
    let RHS : ℝ → ℝ := fun ρ ↦ (1 - (ρ * ‖Complex.taylorCoeffAtZero f 1‖) ^ 2) * (r / (1 - r))
    have hcontL : ContinuousAt LHS 1 := by
      dsimp [LHS]; fun_prop (disch := positivity)
    have hcontR : ContinuousAt RHS 1 := by dsimp [RHS]; fun_prop
    have hle_rho : ∀ ρ ∈ Ioo (0 : ℝ) 1, LHS ρ ≤ RHS ρ := fun ρ hρ ↦ by
      let gρ : ℂ → ℂ := fun z ↦ (ρ : ℂ) * g z
      have hgρ_B : Complex.IsUnitDiscSelfMap gρ := by
        rw [Complex.isUnitDiscSelfMap_iff]
        refine ⟨(differentiableOn_const _).mul hg_diff, fun z hz ↦ ?_⟩
        rw [mem_ball_zero_iff]; dsimp [gρ]
        rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
        exact (mul_le_of_le_one_right hρ.1.le (hg_le z hz)).trans_lt hρ.2
      have hgρ_coeff : ∀ k : ℕ,
          ‖Complex.taylorCoeffAtZero gρ k‖ = ρ * ‖Complex.taylorCoeffAtZero f (k + 1)‖ :=
        fun k ↦ by
        have hc : Complex.taylorCoeffAtZero gρ k = (ρ : ℂ) * Complex.taylorCoeffAtZero g k := by
          rw [Complex.taylorCoeffAtZero_def, Complex.taylorCoeffAtZero_def]
          dsimp [gρ]
          rw [iteratedDeriv_const_mul_field]; ring
        rw [hc, hg_coeff k, norm_mul, Complex.norm_of_nonneg hρ.1.le]
      have hcp := carlson_pvw_series hgρ_B hr0 hr1
      have hs1 := summable_norm_taylorCoeffAtZero_succ_mul_pow hgρ_B hr0 hr1
      have hs2 : Summable fun k : ℕ ↦
          ‖Complex.taylorCoeffAtZero gρ (k + 1)‖ ^ 2 * r ^ (2 * (k + 1)) :=
        (summable_nat_add_iff
          (f := fun n ↦ ‖Complex.taylorCoeffAtZero gρ n‖ ^ 2 * r ^ (2 * n)) 1).mpr
          (Complex.summable_norm_taylorCoeffAtZero_sq_mul_pow hgρ_B.differentiableOn
            (abs_lt.mpr ⟨by linarith, hr1⟩))
      have hp1 := hs1.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      have hp2 := hs2.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      have hwt : 0 ≤ 1 / (1 + ‖Complex.taylorCoeffAtZero gρ 0‖) + r / (1 - r) :=
        add_nonneg (by positivity) (div_nonneg hr0 (by linarith))
      have hmul2 := mul_le_mul_of_nonneg_left hp2 hwt
      simp_rw [hgρ_coeff] at hp1 hmul2 hcp
      simp only [Nat.zero_add, Nat.add_assoc] at hp1 hmul2 hcp
      dsimp [LHS, RHS]
      linarith
    have hlim := le_of_tendsto_of_tendsto (hcontL.tendsto.mono_left nhdsWithin_le_nhds)
      (hcontR.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hle_rho)
    simpa [LHS, RHS] using hlim
  have hle_one : ∀ m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ≤ 1 := fun m ↦
    (hf.norm_taylorCoeffAtZero_le (Nat.succ_le_succ (Nat.zero_le _))).trans
      (sub_le_self _ (sq_nonneg _))
  have hs_lin : Summable fun m : ℕ ↦ ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1) :=
    ((summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective).of_nonneg_of_le
      (fun _ ↦ by positivity) fun m ↦ mul_le_of_le_one_left (pow_nonneg hr0 _) (hle_one m)
  have hs_sq : Summable fun m : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    have hr2 : r ^ 2 < 1 := by nlinarith
    refine ((summable_geometric_of_lt_one (sq_nonneg r) hr2).comp_injective
      Nat.succ_injective).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg hr0 _)
      (pow_le_one₀ (norm_nonneg _) (hle_one m))
  have htend : Tendsto (fun N : ℕ ↦
      (∑ m ∈ Finset.range N, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑ m ∈ Finset.range N,
            ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1))))
      atTop (𝓝 ((∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1))))) :=
    hs_lin.hasSum.tendsto_sum_nat.add (hs_sq.hasSum.tendsto_sum_nat.const_mul _)
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

/-- **Section 2.1 `(I)(ii)`** (`main.tex:346`, Ponnusamy–Vijayakumar–Wirths Theorem 3(a), repaired):
for $f \in \mathcal{B}$ with $f(0) = 0$ and $0 \le r \le 3/5$,
$\sum_{k=1}^\infty |a_k| r^k + \left(\frac{1}{1+|a_1|} + \frac{r}{1-r}\right)
\sum_{k=2}^\infty |a_k|^2 r^{2k-1} \le 1$. -/
theorem app_I_ii_refined_schwarz {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 3 / 5) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 2) - 1)) ≤ 1 := by
  have hr1 : r < 1 := by linarith
  have hs1 := summable_norm_taylorCoeffAtZero_succ_mul_pow hf hr0 hr1
  rw [← hs1.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.zero_add, pow_one]
  have hlin_rew : (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 1 + 1)‖ * r ^ (m + 1 + 1)) =
      r * ∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + 1 + 1 = m + 2 by omega, show r ^ (m + 2) = r * r ^ (m + 1) by rw [pow_succ']]
    ring
  have hsq_rew : (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 2) - 1)) =
      r * ∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show 2 * (m + 2) - 1 = 1 + 2 * (m + 1) by omega, pow_add, pow_one]; ring
  rw [hlin_rew, hsq_rew]
  have hdsl := mul_le_mul_of_nonneg_left (carlson_pvw_dslope_zero hf hf0 hr0 hr1) hr0
  set b : ℝ := ‖Complex.taylorCoeffAtZero f 1‖
  have h1r : 0 < 1 - r := by linarith
  have hquad : b * r + r * ((1 - b ^ 2) * (r / (1 - r))) ≤ 1 := by
    have hid : 1 - (b * r + r * ((1 - b ^ 2) * (r / (1 - r)))) =
        ((b * r - (1 - r) / 2) ^ 2 + (3 - 5 * r) * (1 + r) / 4) / (1 - r) := by
      field_simp [h1r.ne']; ring
    have hnn : 0 ≤ 1 - (b * r + r * ((1 - b ^ 2) * (r / (1 - r)))) := by
      rw [hid]; exact div_nonneg (add_nonneg (sq_nonneg _) (by nlinarith)) h1r.le
    linarith
  linarith

/-- **Sharpness of $3/5$ in Section 2.1 `(I)(ii)`** (`main.tex:348`). -/
theorem app_I_ii_sharp :
    let f : ℂ → ℂ := fun z ↦ z * Complex.bohrExtremal (1 / 3) z
    Complex.IsUnitDiscSelfMap f ∧ f 0 = 0 ∧
      ∀ r ∈ Ioo (3 / 5 : ℝ) 1,
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
            (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 2) - 1)) := by
  intro f
  have hgB := Complex.isUnitDiscSelfMap_bohrExtremal (a := 1 / 3) (by norm_num)
  have ⟨hg_diff, hg_maps⟩ := Complex.isUnitDiscSelfMap_iff.mp hgB
  have hfB : Complex.IsUnitDiscSelfMap f := by
    rw [Complex.isUnitDiscSelfMap_iff]
    refine ⟨differentiableOn_id.mul hg_diff, fun z hz ↦ ?_⟩
    rw [mem_ball_zero_iff] at hz ⊢
    change ‖z * Complex.bohrExtremal (1 / 3) z‖ < 1
    rw [norm_mul]
    have hgz : ‖Complex.bohrExtremal (1 / 3) z‖ < 1 :=
      mem_ball_zero_iff.mp (hg_maps (mem_ball_zero_iff.mpr hz))
    nlinarith [norm_nonneg z, norm_nonneg (Complex.bohrExtremal (1 / 3) z)]
  have hf_coeff : ∀ m : ℕ,
      Complex.taylorCoeffAtZero f (m + 1) =
        Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) m := by
    intro m
    let c : ℕ → ℂ := fun k ↦
      if k = 0 then 0 else Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) (k - 1)
    have hsum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ c k * z ^ k) (f z) := by
      intro z hz
      have hgs := (Complex.hasSum_taylorCoeffAtZero_mul_pow hgB.differentiableOn hz).mul_left z
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, c, ↓reduceIte, zero_mul, sub_zero, Nat.add_sub_cancel]
      refine hgs.congr_fun fun k ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ']; ring
    rw [taylorCoeffAtZero_eq_of_hasSum_ball hsum (m + 1)]
    simp [c]
  refine ⟨hfB, by simp [f], fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := by linarith [hr.1]
  have hs1 := summable_norm_taylorCoeffAtZero_succ_mul_pow hfB hr0 hr.2
  rw [← hs1.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.zero_add, pow_one]
  have hf1 : ‖Complex.taylorCoeffAtZero f 1‖ = 1 / 3 := by
    rw [hf_coeff 0, Complex.taylorCoeffAtZero_bohrExtremal_zero,
      Complex.norm_of_nonneg (by norm_num)]
  have hlin_rew : (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 1 + 1)‖ * r ^ (m + 1 + 1)) =
      r * ∑' m : ℕ,
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) (m + 1)‖ * r ^ (m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, hf_coeff (m + 1), pow_succ']; ring
  have hsq_rew : (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 2) - 1)) =
      r * ∑' m : ℕ,
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) (m + 1)‖ ^ 2 *
          r ^ (2 * (m + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + 2 = (m + 1) + 1 by omega, hf_coeff (m + 1),
      show 2 * (m + 1 + 1) - 1 = 1 + 2 * (m + 1) by omega, pow_add, pow_one]; ring
  rw [hf1, hlin_rew, hsq_rew]
  have hcp := carlson_pvw_bohrExtremal_eq (a := 1 / 3) (r := r) (by norm_num) (by norm_num)
    hr0 hr.2
  have hcomb : (1 / 3) * r + r * (∑' m : ℕ,
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) (m + 1)‖ * r ^ (m + 1)) +
      (1 / (1 + 1 / 3) + r / (1 - r)) *
        (r * ∑' m : ℕ,
          ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal (1 / 3)) (m + 1)‖ ^ 2 *
            r ^ (2 * (m + 1))) =
      (1 / 3) * r + r * ((1 - (1 / 3 : ℝ) ^ 2) * (r / (1 - r))) := by
    linear_combination r * hcp
  rw [hcomb]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hid : (1 / 3) * r + r * ((1 - (1 / 3 : ℝ) ^ 2) * (r / (1 - r))) - 1 =
      (5 * r - 3) * (r + 3) / (9 * (1 - r)) := by field_simp [h1r.ne']; ring
  have hpos : 0 < (5 * r - 3) * (r + 3) / (9 * (1 - r)) :=
    div_pos (mul_pos (by linarith [hr.1]) (by linarith [hr.1])) (by positivity)
  linarith

/-- **Counterexample to the literal `k = 1` lower summation index in `(I)(ii)` (`main.tex:346`)**:
for $f(z) = z \in \mathcal{B}$ (even with $f(0) = 0$) at $r = 3/5$, including $k = 1$ in
$\sum_{k=1}^\infty |a_k|^2 r^{2k-1}$ yields $9/5 > 1$. -/
theorem app_I_ii_literal_counterexample :
    Complex.IsUnitDiscSelfMap id ∧ (id : ℂ → ℂ) 0 = 0 ∧
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * (3 / 5 : ℝ) ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero id 1‖) + (3 / 5 : ℝ) / (1 - 3 / 5)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero id (k + 1)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 1) - 1)) := by
  refine ⟨Complex.isUnitDiscSelfMap_id, rfl, ?_⟩
  have hs1 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * (3 / 5 : ℝ) ^ (k + 1)) =
      3 / 5 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have hs2 :
      (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ ^ 2 * (3 / 5 : ℝ) ^ (2 * (k + 1) - 1)) =
      3 / 5 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have hc1 : ‖Complex.taylorCoeffAtZero id 1‖ = 1 := by simp
  rw [hs1, hs2, hc1]; norm_num

/-- **Section 2.1 `(I)(iii)`** (`main.tex:368`, Ponnusamy–Vijayakumar–Wirths Theorem 3(b),
repaired): for $f \in \mathcal{B}$ with $f(0) = 0$ and $0 \le r \le (5 - \sqrt{17}) / 2$,
$\sum_{k=1}^\infty |a_k| r^k + \left(\frac{1}{1+|a_1|} + \frac{r}{1-r}\right)
\sum_{k=1}^\infty |a_k|^2 r^{2k-1} \le 1$. -/
theorem app_I_iii_refined_schwarz {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) (hf0 : f 0 = 0)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (5 - Real.sqrt 17) / 2) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ * r ^ (k + 1)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 1‖) + r / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1) - 1)) ≤ 1 := by
  have hs17_gt : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr1 : r < 1 := by linarith
  have hs_lin := summable_norm_taylorCoeffAtZero_succ_mul_pow hf hr0 hr1
  have hs_sq : Summable fun k : ℕ ↦
      ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 * r ^ (2 * (k + 1) - 1) := by
    have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hr1 two_ne_zero
    refine (((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left r)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun k ↦ ?_
    rw [show 2 * (k + 1) - 1 = 1 + 2 * k by omega, pow_add, pow_one, pow_mul]
    have h1 : ‖Complex.taylorCoeffAtZero f (k + 1)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _)
        ((hf.norm_taylorCoeffAtZero_le (Nat.succ_le_succ (Nat.zero_le _))).trans
          (sub_le_self _ (sq_nonneg _)))
    exact mul_le_of_le_one_left (by positivity) h1
  rw [← hs_lin.sum_add_tsum_nat_add 1, ← hs_sq.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.zero_add, pow_one]
  have hlin_rew : (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 1 + 1)‖ * r ^ (m + 1 + 1)) =
      r * ∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ * r ^ (m + 1) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + 1 + 1 = m + 2 by omega, pow_succ']; ring
  have hsq_rew :
      (∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 1 + 1)‖ ^ 2 * r ^ (2 * (m + 1 + 1) - 1)) =
      r * ∑' m : ℕ, ‖Complex.taylorCoeffAtZero f (m + 2)‖ ^ 2 * r ^ (2 * (m + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
    rw [show m + 1 + 1 = m + 2 by omega, show 2 * (m + 2) - 1 = 1 + 2 * (m + 1) by omega,
      pow_add, pow_one]; ring
  rw [hlin_rew, hsq_rew]
  have hdsl := mul_le_mul_of_nonneg_left (carlson_pvw_dslope_zero hf hf0 hr0 hr1) hr0
  set b : ℝ := ‖Complex.taylorCoeffAtZero f 1‖
  have hb0 : 0 ≤ b := norm_nonneg _
  have hb1 : b ≤ 1 := by simpa [b, hf0] using hf.norm_taylorCoeffAtZero_le (le_refl 1)
  have h1b : 0 < 1 + b := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hb_step : b * r + (1 / (1 + b) + r / (1 - r)) * (b ^ 2 * r) +
      r * ((1 - b ^ 2) * (r / (1 - r))) ≤ (3 / 2) * r + r ^ 2 / (1 - r) := by
    have hid : (3 / 2) * r + r ^ 2 / (1 - r) -
        (b * r + (1 / (1 + b) + r / (1 - r)) * (b ^ 2 * r) +
          r * ((1 - b ^ 2) * (r / (1 - r)))) =
        r * (1 - b) * (3 + 4 * b) / (2 * (1 + b)) := by
      have hcancel : (1 / (1 + b) + r / (1 - r)) * (b ^ 2 * r) +
          r * ((1 - b ^ 2) * (r / (1 - r))) =
          b ^ 2 * r * (1 / (1 + b)) + r * (r / (1 - r)) := by ring
      rw [add_assoc (b * r), hcancel,
        show r ^ 2 / (1 - r) = r * (r / (1 - r)) by rw [sq, mul_div_assoc']]
      have hsub_eq : 3 / 2 * r + r * (r / (1 - r)) -
          (b * r + (b ^ 2 * r * (1 / (1 + b)) + r * (r / (1 - r)))) =
          3 / 2 * r - b * r - b ^ 2 * r * (1 / (1 + b)) := by ring
      have h2b : 2 * (1 + b) ≠ 0 := by positivity
      rw [hsub_eq, eq_div_iff h2b]
      have hmul1 : (1 / (1 + b)) * (2 * (1 + b)) = 2 := by
        rw [one_div_mul_eq_div, mul_div_cancel_right₀ 2 h1b.ne']
      calc (3 / 2 * r - b * r - b ^ 2 * r * (1 / (1 + b))) * (2 * (1 + b))
          = (3 / 2 * r - b * r) * (2 * (1 + b)) - b ^ 2 * r * ((1 / (1 + b)) * (2 * (1 + b))) := by
            ring
        _ = r * (1 - b) * (3 + 4 * b) := by rw [hmul1]; ring
    have hnn : 0 ≤ r * (1 - b) * (3 + 4 * b) / (2 * (1 + b)) :=
      div_nonneg (mul_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)) (by positivity)
    linarith
  have hr_step : (3 / 2) * r + r ^ 2 / (1 - r) ≤ 1 := by
    have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have hquad_nn : 0 ≤ r ^ 2 - 5 * r + 2 := by
      have hfac : r ^ 2 - 5 * r + 2 =
          (r - (5 - Real.sqrt 17) / 2) * (r - (5 + Real.sqrt 17) / 2) := by nlinarith [hsq17]
      rw [hfac]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have hid : 1 - ((3 / 2) * r + r ^ 2 / (1 - r)) = (r ^ 2 - 5 * r + 2) / (2 * (1 - r)) := by
      field_simp [h1r.ne']; ring
    have hnn : 0 ≤ 1 - ((3 / 2) * r + r ^ 2 / (1 - r)) := by
      rw [hid]; exact div_nonneg hquad_nn (by positivity)
    linarith
  linarith

/-- **Sharpness of $(5 - \sqrt{17}) / 2$ in Section 2.1 `(I)(iii)`** (`main.tex:370`). -/
theorem app_I_iii_sharp :
    Complex.IsUnitDiscSelfMap id ∧ (id : ℂ → ℂ) 0 = 0 ∧
      ∀ r ∈ Ioo ((5 - Real.sqrt 17) / 2) 1,
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * r ^ (k + 1)) +
          (1 / (1 + ‖Complex.taylorCoeffAtZero id 1‖) + r / (1 - r)) *
            (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ ^ 2 * r ^ (2 * (k + 1) - 1)) := by
  refine ⟨Complex.isUnitDiscSelfMap_id, rfl, fun r hr ↦ ?_⟩
  have hs1 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * r ^ (k + 1)) = r := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have hs2 :
      (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ ^ 2 * r ^ (2 * (k + 1) - 1)) = r := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have hc1 : ‖Complex.taylorCoeffAtZero id 1‖ = 1 := by simp
  rw [hs1, hs2, hc1]
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs17_gt : (4 : ℝ) < Real.sqrt 17 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hquad_neg : r ^ 2 - 5 * r + 2 < 0 := by
    have hfac : r ^ 2 - 5 * r + 2 =
        (r - (5 - Real.sqrt 17) / 2) * (r - (5 + Real.sqrt 17) / 2) := by nlinarith [hsq17]
    rw [hfac]
    exact mul_neg_of_pos_of_neg (by linarith [hr.1]) (by linarith [hr.2])
  have hid : r + (1 / (1 + 1) + r / (1 - r)) * r - 1 =
      -(r ^ 2 - 5 * r + 2) / (2 * (1 - r)) := by field_simp [h1r.ne']; ring
  have hpos : 0 < -(r ^ 2 - 5 * r + 2) / (2 * (1 - r)) :=
    div_pos (by linarith) (by positivity)
  linarith

/-- **Counterexample to the literal double-$r^{-1}$ print in `(I)(iii)` (`main.tex:368`)**:
for $f(z) = z \in \mathcal{B}$ (with $f(0) = 0$) at $r = 2/5 < (5 - \sqrt{17})/2$,
$\sum_{k=1}^\infty |a_k| r^k + \left(\frac{r^{-1}}{1+|a_1|} + \frac{1}{1-r}\right)
\sum_{k=0}^\infty |a_k|^2 r^{2k-1} = \frac{47}{30} > 1$. -/
theorem app_I_iii_literal_counterexample :
    let r : ℝ := 2 / 5
    Complex.IsUnitDiscSelfMap id ∧ (id : ℂ → ℂ) 0 = 0 ∧
      r ∈ Ioo (0 : ℝ) ((5 - Real.sqrt 17) / 2) ∧
      1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * r ^ (k + 1)) +
        (r⁻¹ / (1 + ‖Complex.taylorCoeffAtZero id 1‖) + 1 / (1 - r)) *
          (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id k‖ ^ 2 * r ^ ((2 * (k : ℤ)) - 1)) := by
  intro r
  have hs17_lt : Real.sqrt 17 < 21 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 21 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨Complex.isUnitDiscSelfMap_id, rfl, ⟨by dsimp [r]; norm_num, by dsimp [r]; linarith⟩, ?_⟩
  have hs1 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id (k + 1)‖ * r ^ (k + 1)) = r := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk; simp [hk]
  have hs2 : (∑' k : ℕ, ‖Complex.taylorCoeffAtZero id k‖ ^ 2 * r ^ ((2 * (k : ℤ)) - 1)) = r := by
    rw [tsum_eq_single 1]
    · simp
    · intro k hk; simp [hk]
  have hc1 : ‖Complex.taylorCoeffAtZero id 1‖ = 1 := by simp
  rw [hs1, hs2, hc1]; dsimp [r]; norm_num

/-- **Section 2.1 `(I)(iv)(a)`** (`main.tex:378–382`, Liu–Liu–Ponnusamy):
for any $f \in \mathcal{B}$, $q \ge 1$, $a = |a_0|$, and $0 \le r$ with $r^q \le 1 / (2 + a)$,
$\sum_{k=0}^\infty |a_{qk}| r^{qk} + \left(\frac{1}{1+a} + \frac{r^q}{1-r^q}\right)
\sum_{k=1}^\infty |a_{qk}|^2 r^{2qk} \le 1$. -/
theorem app_I_iv_a_lacunary {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {q : ℕ} (hq : 1 ≤ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ q ≤ 1 / (2 + ‖Complex.taylorCoeffAtZero f 0‖)) :
    (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (q * k)‖ * r ^ (q * k)) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r ^ q / (1 - r ^ q)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (q * (k + 1))‖ ^ 2 * r ^ (2 * (q * (k + 1)))) ≤ 1 := by
  obtain ⟨g, hg_B, hg_coeff⟩ := subseries_isUnitDiscSelfMap hf hq
  have hg0 := hg_coeff 0
  rw [mul_zero] at hg0
  have hbase := app_I_i_a_refined hg_B (pow_nonneg hr0 q) (by rwa [hg0])
  rw [hg0] at hbase
  refine (le_of_eq ?_).trans hbase
  congr 1
  · refine tsum_congr fun k ↦ ?_
    rw [hg_coeff k, pow_mul r q k]
  · congr 1; refine tsum_congr fun k ↦ ?_
    rw [hg_coeff (k + 1), show 2 * (q * (k + 1)) = q * (2 * (k + 1)) by ring, pow_mul r q]

/-- **Sharpness of $1/(2+a)^{1/q}$ and $1/(1+a)$ in Section 2.1 `(I)(iv)(a)`** (`main.tex:382`)
on the $q$-symmetric map $z \mapsto f_a(z^q) \in \mathcal{B}$. -/
theorem app_I_iv_a_sharp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {q : ℕ} (hq : 1 ≤ q) :
    let F : ℂ → ℂ := fun z ↦ Complex.bohrExtremal a (z ^ q)
    Complex.IsUnitDiscSelfMap F ∧ ‖Complex.taylorCoeffAtZero F 0‖ = a ∧
      (∀ n : ℕ, ¬ (q ∣ n) → Complex.taylorCoeffAtZero F n = 0) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → 1 / (2 + a) < r ^ q →
        1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * k)‖ * r ^ (q * k)) +
          (1 / (1 + a) + r ^ q / (1 - r ^ q)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ ^ 2 * r ^ (2 * (q * (k + 1))))) ∧
      (∀ C > 1 / (1 + a),
        let r : ℝ := (1 / (2 + a)) ^ ((1 : ℝ) / q)
        0 ≤ r ∧ r < 1 ∧ r ^ q = 1 / (2 + a) ∧
          1 < (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * k)‖ * r ^ (q * k)) +
            (C + r ^ q / (1 - r ^ q)) *
              (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ ^ 2 *
                r ^ (2 * (q * (k + 1))))) := by
  intro F
  have hq_pos : 0 < q := hq
  have hgB := Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hF_B : Complex.IsUnitDiscSelfMap F := hgB.comp_pow hq
  have hF_coeff : ∀ n : ℕ, Complex.taylorCoeffAtZero F n =
      if q ∣ n then Complex.taylorCoeffAtZero (Complex.bohrExtremal a) (n / q) else 0 :=
    comp_pow_taylorCoeffAtZero hgB hq
  have hF_mul : ∀ k : ℕ,
      Complex.taylorCoeffAtZero F (q * k) =
        Complex.taylorCoeffAtZero (Complex.bohrExtremal a) k := fun k ↦ by
    rw [hF_coeff (q * k), ite_eq_left_iff.mpr fun h ↦ False.elim (h (dvd_mul_right q k)),
      Nat.mul_div_right k hq_pos]
  refine ⟨hF_B, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : ℕ) = q * 0 by rw [mul_zero], hF_mul 0,
      Complex.taylorCoeffAtZero_bohrExtremal_zero, Complex.norm_of_nonneg ha0]
  · intro n hndvd; rw [hF_coeff n, ite_eq_right_iff.mpr fun h ↦ False.elim (hndvd h)]
  · intro r hr0 hr1 hrq_gt
    have hrq1 : r ^ q < 1 := pow_lt_one₀ hr0 hr1 hq_pos.ne'
    obtain ⟨_, _, hsh_r, _⟩ := app_I_i_a_sharp ha0 ha1
    have hgt := hsh_r (r ^ q) ⟨hrq_gt, hrq1⟩
    refine hgt.trans_eq ?_
    congr 1
    · refine tsum_congr fun k ↦ by rw [hF_mul k, ← pow_mul r q k]
    · congr 1; refine tsum_congr fun k ↦ by
        rw [hF_mul (k + 1), ← pow_mul r q, show q * (2 * (k + 1)) = 2 * (q * (k + 1)) by ring]
  · intro C hC r
    have hbase_nn : 0 ≤ (1 / (2 + a) : ℝ) := by positivity
    have hbase_lt : (1 / (2 + a) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hr0 : 0 ≤ r := Real.rpow_nonneg hbase_nn _
    have hr1 : r < 1 := Real.rpow_lt_one hbase_nn hbase_lt (by positivity)
    have hrq : r ^ q = 1 / (2 + a) := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn,
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_one]
    refine ⟨hr0, hr1, hrq, ?_⟩
    obtain ⟨_, _, _, hsh_C⟩ := app_I_i_a_sharp ha0 ha1
    have hgt := hsh_C C hC
    dsimp only at hgt
    rw [← hrq] at hgt
    refine hgt.trans_eq ?_
    congr 1
    · refine tsum_congr fun k ↦ by rw [hF_mul k, ← pow_mul r q k]
    · congr 1; refine tsum_congr fun k ↦ by
        rw [hF_mul (k + 1), ← pow_mul r q, show q * (2 * (k + 1)) = 2 * (q * (k + 1)) by ring]

/-- **Section 2.1 `(I)(iv)(b)`** (`main.tex:383–388`, Liu–Liu–Ponnusamy):
for any $f \in \mathcal{B}$, $q \ge 1$, $a = |a_0|$, and $0 \le r$ with $r^q \le 1 / 2$,
$a^2 + \sum_{k=1}^\infty |a_{qk}| r^{qk} + \left(\frac{1}{1+a} + \frac{r^q}{1-r^q}\right)
\sum_{k=1}^\infty |a_{qk}|^2 r^{2qk} \le 1$. -/
theorem app_I_iv_b_lacunary {f : ℂ → ℂ} (hf : Complex.IsUnitDiscSelfMap f) {q : ℕ} (hq : 1 ≤ q)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ^ q ≤ 1 / 2) :
    ‖Complex.taylorCoeffAtZero f 0‖ ^ 2 +
        (∑' k : ℕ, ‖Complex.taylorCoeffAtZero f (q * (k + 1))‖ * r ^ (q * (k + 1))) +
        (1 / (1 + ‖Complex.taylorCoeffAtZero f 0‖) + r ^ q / (1 - r ^ q)) *
          (∑' k : ℕ,
            ‖Complex.taylorCoeffAtZero f (q * (k + 1))‖ ^ 2 * r ^ (2 * (q * (k + 1)))) ≤ 1 := by
  obtain ⟨g, hg_B, hg_coeff⟩ := subseries_isUnitDiscSelfMap hf hq
  have hg0 := hg_coeff 0
  rw [mul_zero] at hg0
  have hbase := app_I_i_b_refined hg_B (pow_nonneg hr0 q) hr
  rw [hg0] at hbase
  refine (le_of_eq ?_).trans hbase
  congr 1
  · congr 1; refine tsum_congr fun k ↦ ?_
    rw [hg_coeff (k + 1), pow_mul r q]
  · congr 1; refine tsum_congr fun k ↦ ?_
    rw [hg_coeff (k + 1), show 2 * (q * (k + 1)) = q * (2 * (k + 1)) by ring, pow_mul r q]

/-- **Sharpness of $1/2^{1/q}$ and $1/(1+a)$ in Section 2.1 `(I)(iv)(b)`** (`main.tex:387`). -/
theorem app_I_iv_b_sharp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {q : ℕ} (hq : 1 ≤ q) :
    let F : ℂ → ℂ := fun z ↦ Complex.bohrExtremal a (z ^ q)
    Complex.IsUnitDiscSelfMap F ∧ ‖Complex.taylorCoeffAtZero F 0‖ = a ∧
      (∀ n : ℕ, ¬ (q ∣ n) → Complex.taylorCoeffAtZero F n = 0) ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → 1 / 2 < r ^ q →
        1 < a ^ 2 + (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ * r ^ (q * (k + 1))) +
          (1 / (1 + a) + r ^ q / (1 - r ^ q)) *
            (∑' k : ℕ,
              ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ ^ 2 * r ^ (2 * (q * (k + 1))))) ∧
      (∀ C > 1 / (1 + a),
        let r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / q)
        0 ≤ r ∧ r < 1 ∧ r ^ q = 1 / 2 ∧
          1 < a ^ 2 +
              (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ * r ^ (q * (k + 1))) +
            (C + r ^ q / (1 - r ^ q)) *
              (∑' k : ℕ, ‖Complex.taylorCoeffAtZero F (q * (k + 1))‖ ^ 2 *
                r ^ (2 * (q * (k + 1))))) := by
  intro F
  obtain ⟨hF_B, hF0, hF_lac, _, _⟩ := app_I_iv_a_sharp ha0 ha1 hq
  have hq_pos : 0 < q := hq
  have hgB := Complex.isUnitDiscSelfMap_bohrExtremal (abs_lt.mpr ⟨by linarith, ha1⟩)
  have hsub_eq : ∀ k : ℕ,
      ‖Complex.taylorCoeffAtZero F (q * k)‖ =
        ‖Complex.taylorCoeffAtZero (Complex.bohrExtremal a) k‖ := fun k ↦ by
    rw [comp_pow_taylorCoeffAtZero hgB hq (q * k),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (dvd_mul_right q k)),
      Nat.mul_div_right k hq_pos]
  refine ⟨hF_B, hF0, hF_lac, ?_, ?_⟩
  · intro r hr0 hr1 hrq_gt
    have hrq1 : r ^ q < 1 := pow_lt_one₀ hr0 hr1 hq_pos.ne'
    obtain ⟨_, _, hsh_b, _⟩ := app_I_i_b_sharp ha0 ha1
    have hgt := hsh_b (r ^ q) ⟨hrq_gt, hrq1⟩
    refine hgt.trans_eq ?_
    congr 1
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [hsub_eq (k + 1), ← pow_mul r q]
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [hsub_eq (k + 1), ← pow_mul r q, show q * (2 * (k + 1)) = 2 * (q * (k + 1)) by ring]
  · intro C hC r
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    have hrq : r ^ q = 1 / 2 := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hq_pos.ne'), Real.rpow_one]
    refine ⟨hr0, hr1, hrq, ?_⟩
    obtain ⟨_, _, _, hsh_C⟩ := app_I_i_b_sharp ha0 ha1
    have hgt := hsh_C C hC
    rw [← hrq] at hgt
    refine hgt.trans_eq ?_
    congr 1
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [hsub_eq (k + 1), ← pow_mul r q]
    · congr 1; refine tsum_congr fun k ↦ ?_
      rw [hsub_eq (k + 1), ← pow_mul r q, show q * (2 * (k + 1)) = 2 * (q * (k + 1)) by ring]

end RefinedApplications

end Papers.arxiv_2308_13188

