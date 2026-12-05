module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miklos Bona, Ovidiu Costin, Boris Pittel,
   "The likely maximum size of twin subtrees in a large random tree", arXiv:2312.01190,
   https://arxiv.org/abs/2312.01190. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01190.Defs
public import Papers.arxiv_2312_01190.GenFun
public import Papers.arxiv_2312_01190.PartAEstimates
public import Papers.arxiv_2312_01190.CauchyFormula
public import Papers.arxiv_2312_01190.LowerBoundOuter
public import Papers.arxiv_2312_01190.LowerBoundInner
public import Papers.arxiv_2312_01190.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Theorem `\ref{thmStar}` Part (b), Note (i), and Bundled Main Theorem

This module completes the proof of Part (b) of Theorem `\ref{thmStar}`, Note `(i)`, and the
bundled main theorem for Bóna–Costin–Pittel (`arXiv:2312.01190`, lines 108–120 and Section 2.2,
lines 614–648) under standard Lean axioms.

## Main declarations

* `kLowerCut`, `kLowerCut_def`, `one_le_kLowerCut`, `tendsto_kLowerCut_atTop`,
  `eventually_four_mul_kLowerCut_le`:
  the lower-tail subtree size cut-off
  $k_n(\delta) = \lfloor \exp((2 - \delta)\sqrt{\log n \cdot \log \log n}) \rfloor$ and its
  basic growth and smallness properties.
* `inner_gaussian_lower_bound`:
  Gaussian integral lower bound $\Omega(k^{-1})$ on the inner disk
  $\xi_1^2 + \xi_2^2 \le r(k, \varepsilon)^2$ via the inscribed square
  $[-1/\sqrt{k}, 1/\sqrt{k}]^2$.
* `twinCountDegLT_dCutB_lower_bound`, `twinCountDegLT_dCutB_asymp_lower_bound`,
  `twinCount_asymp_lower_bound`:
  lower bounds on the degree-restricted and unrestricted twin-pair counts $N_{< d(k)}(k)$ and
  $N(k)$ combining the inner-disk Laplace asymptotics with the outer-region bound
  `\eqref{onestar}`.
* `stirling_combinatorial_ratio_ge`:
  lower Stirling bound on the combinatorial ratio $\binom{n}{k}\binom{n-k}{k}(n-2k)^{n-2k+1} /
  n^{n-1}$ times $(k!)^4 e^{4k} / k^{2k+3}$.
* `note_i_expectedTwinsDegLT_tendsto`, `theorem_star_part_b`, `theorem_star`:
  divergence of `expectedTwinsDegLT` (Note `(i)`), divergence of `expectedTwins` (Part (b)), and
  the complete bundled Theorem `\ref{thmStar}`.

## Source correspondence

* `arXiv:2312.01190`, `main.tex`:
  * Theorem `\ref{thmStar}` (b) and Note `(i)` (lines 113–120): `kLowerCut`,
    `note_i_expectedTwinsDegLT_tendsto`, `theorem_star_part_b`, `theorem_star`.
  * Section 2.2 (lines 622–648): `inner_gaussian_lower_bound`,
    `twinCountDegLT_dCutB_lower_bound`, `twinCountDegLT_dCutB_asymp_lower_bound`,
    `twinCount_asymp_lower_bound`, `stirling_combinatorial_ratio_ge`.

## Formalization Notes

* In `main.tex` lines 622–644, evaluating the 2D Gaussian integral on $\|\boldsymbol{\xi}\| \le
  k^{-1/2+\varepsilon}$ and writing $(k!)^4$ in place of $(k!(k-1)!)^2$ omits the factors $k^{-1}$
  and $k^{-2}$, yielding $k^{-2k}$ and $n^2$ instead of the sharp $k^{-(2k+3)}$ and $n^2/k^2$
  factors proved here. Since $\log k_n(\delta) = o(\log n)$, the $n^2/k_n^2$ bound still diverges
  to $\infty$ for every $\delta \in (0, 2)$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Nat

namespace Papers.arxiv_2312_01190

/-! ### 1. Lower-tail cut-off `kLowerCut` -/

/-- Lower-tail subtree size cut-off
$k_n(\delta) = \lfloor \exp((2 - \delta)\sqrt{\log n \cdot \log \log n}) \rfloor$. -/
noncomputable def kLowerCut (n : ℕ) (δ : ℝ) : ℕ :=
  ⌊Real.exp ((2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))⌋₊

/-- Definitional formula for `kLowerCut`. -/
theorem kLowerCut_def (n : ℕ) (δ : ℝ) :
    kLowerCut n δ =
      ⌊Real.exp ((2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))))⌋₊ := by
  rfl

/-- Evaluation of `kLowerCut` at `n = 0`. -/
@[simp]
theorem kLowerCut_zero (δ : ℝ) : kLowerCut 0 δ = 1 := by
  simp [kLowerCut_def]

/-- Evaluation of `kLowerCut` at `n = 1`. -/
@[simp]
theorem kLowerCut_one (δ : ℝ) : kLowerCut 1 δ = 1 := by
  simp [kLowerCut_def]

/-- Lower bound `1 ≤ kLowerCut n δ` whenever `δ ≤ 2`. -/
theorem one_le_kLowerCut (n : ℕ) {δ : ℝ} (hδ : δ ≤ 2) : 1 ≤ kLowerCut n δ := by
  rw [kLowerCut_def]
  exact Nat.le_floor
    (by simpa using Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hδ) (Real.sqrt_nonneg _)))

/-- Divergence `kLowerCut n δ → ∞` as `n → ∞` for `δ < 2`. -/
theorem tendsto_kLowerCut_atTop {δ : ℝ} (hδ : δ < 2) :
    Tendsto (fun n : ℕ ↦ kLowerCut n δ) atTop atTop := by
  have hexp :
      Tendsto
        (fun n : ℕ ↦
          Real.exp ((2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))))
        atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((Real.tendsto_sqrt_atTop.comp tendsto_log_mul_log_log_atTop).const_mul_atTop
        (sub_pos.mpr hδ))
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [hexp.eventually_ge_atTop (M : ℝ)] with n hn
  rw [kLowerCut_def]
  exact Nat.le_floor hn

private theorem tendsto_sqrt_log_log_div_log_zero :
    Tendsto
      (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      atTop (nhds 0) := by
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_div_L :
      Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp hlog_nat
  have hsqrt_lim :
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hll_div_L
  refine hsqrt_lim.congr' ?_
  filter_upwards [hlog_nat.eventually_gt_atTop 1] with n hL_gt1
  have hL_pos : 0 < Real.log (n : ℝ) := by linarith
  have hLL_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := Real.log_nonneg hL_gt1.le
  rw [Real.sqrt_div hLL_nn, Real.sqrt_mul hL_pos.le,
    div_eq_div_iff (Real.sqrt_pos.mpr hL_pos).ne' hL_pos.ne']
  calc
    Real.sqrt (Real.log (Real.log (n : ℝ))) * Real.log (n : ℝ)
        = Real.sqrt (Real.log (Real.log (n : ℝ))) *
            (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
          rw [Real.mul_self_sqrt hL_pos.le]
    _ = Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (Real.log (n : ℝ))) *
          Real.sqrt (Real.log (n : ℝ)) := by ring

/-- Eventually `4 * kLowerCut n δ ≤ n` as `n → ∞` for `δ ∈ (0, 2)`. -/
theorem eventually_four_mul_kLowerCut_le {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 2) :
    ∀ᶠ n : ℕ in atTop, 4 * kLowerCut n δ ≤ n := by
  have h2δ : 0 < 2 - δ := sub_pos.mpr hδ.2
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1 : Tendsto (fun n : ℕ ↦ Real.log 4 / Real.log (n : ℝ)) atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hlog_nat).const_mul (Real.log 4)
  have hterm2 :
      Tendsto
        (fun n : ℕ ↦
          (2 - δ) * (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) /
            Real.log (n : ℝ)))
        atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_sqrt_log_log_div_log_zero.const_mul (2 - δ)
  have hsum :
      Tendsto
        (fun n : ℕ ↦
          Real.log 4 / Real.log (n : ℝ) +
            (2 - δ) * (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) /
              Real.log (n : ℝ)))
        atTop (nhds 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  filter_upwards [eventually_ge_atTop 2, hlog_nat.eventually_gt_atTop 0,
    (tendsto_order.mp hsum).2 1 one_pos] with n hn2 hL_pos hsum_lt1
  have hmul_le :
      Real.log 4 + (2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        Real.log (n : ℝ) := by
    have h1 := (div_lt_one hL_pos).mp (by
      have heq :
          (Real.log 4 + (2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) /
              Real.log (n : ℝ) =
            Real.log 4 / Real.log (n : ℝ) +
              (2 - δ) * (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) /
                Real.log (n : ℝ)) := by
        field_simp [hL_pos.ne']
      rwa [heq])
    exact h1.le
  have hexp_le :
      4 * Real.exp ((2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) ≤
        (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h4 : (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
    rw [h4, ← Real.exp_add]
    exact (Real.exp_le_exp.mpr hmul_le).trans_eq (Real.exp_log hn_pos)
  have hk_le :
      (kLowerCut n δ : ℝ) ≤
        Real.exp ((2 - δ) * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
    rw [kLowerCut_def]
    exact Nat.floor_le (Real.exp_nonneg _)
  have h4k_le : (4 * kLowerCut n δ : ℝ) ≤ (n : ℝ) := by nlinarith
  exact_mod_cast h4k_le

/-! ### 2. Inner-disk Gaussian lower bound -/

private noncomputable def gaussBoxIntegrand (k : ℕ) (ε ξ₁ ξ₂ : ℝ) : ℝ :=
  if ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 then
    Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂)
  else 0

private lemma gaussBoxIntegrand_nonneg (k : ℕ) (ε ξ₁ ξ₂ : ℝ) :
    0 ≤ gaussBoxIntegrand k ε ξ₁ ξ₂ := by
  dsimp only [gaussBoxIntegrand]
  split_ifs <;> positivity

private lemma gaussBoxIntegrand_le_one (k : ℕ) (ε ξ₁ ξ₂ : ℝ) :
    gaussBoxIntegrand k ε ξ₁ ξ₂ ≤ 1 := by
  dsimp only [gaussBoxIntegrand]
  split_ifs
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) zero_le_four)
      (quadFormB_nonneg k ξ₁ ξ₂))
  · exact zero_le_one

private lemma gaussBoxIntegrand_measurable (k : ℕ) (ε : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ gaussBoxIntegrand k ε p.1 p.2) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-(k : ℝ) / 4 * quadFormB k p.1 p.2)) := by
    simp_rw [quadFormB_def]
    fun_prop
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2} :=
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      continuous_const).measurableSet
  have hind : (fun p : ℝ × ℝ ↦ gaussBoxIntegrand k ε p.1 p.2) =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2}.indicator
        (fun p : ℝ × ℝ ↦ Real.exp (-(k : ℝ) / 4 * quadFormB k p.1 p.2)) := by
    ext p; simp [gaussBoxIntegrand, Set.indicator_apply]
  rw [hind]
  exact hcont.measurable.indicator hS

private lemma gaussBoxIntegrand_inner_intervalIntegrable (k : ℕ) (ε ξ₁ : ℝ) :
    IntervalIntegrable (fun ξ₂ ↦ gaussBoxIntegrand k ε ξ₁ ξ₂) volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  refine Integrable.of_bound ((gaussBoxIntegrand_measurable k ε).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun ξ₂ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussBoxIntegrand_nonneg k ε ξ₁ ξ₂)]
  exact gaussBoxIntegrand_le_one k ε ξ₁ ξ₂

private lemma gaussBoxIntegrand_outer_intervalIntegrable (k : ℕ) (ε : ℝ) :
    IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, gaussBoxIntegrand k ε ξ₁ ξ₂)
      volume (-Real.pi) Real.pi := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi, IntegrableOn]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hprod : Integrable (fun p : ℝ × ℝ ↦ gaussBoxIntegrand k ε p.1 p.2)
      ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    refine Integrable.of_bound (gaussBoxIntegrand_measurable k ε).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (gaussBoxIntegrand_nonneg k ε p.1 p.2)]
    exact gaussBoxIntegrand_le_one k ε p.1 p.2
  simpa only [intervalIntegral.integral_of_le hpi] using hprod.integral_prod_left

/-- Inner-disk Gaussian integral lower bound `\Omega(k^{-1})` for `ε ∈ (0, 1/6)`. -/
theorem inner_gaussian_lower_bound {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6)) :
    ∃ c_g > 0, ∀ᶠ k : ℕ in atTop,
      c_g / (k : ℝ) ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          if ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 then
            Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂)
          else 0 := by
  refine ⟨4 * Real.exp (-2), by positivity, ?_⟩
  have hr_lim := tendsto_rCut_zero (by linarith [hε.2] : ε < 1 / 2)
  have hkeps_lim : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε.1).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_order.mp hr_lim).2 Real.pi Real.pi_pos,
    hkeps_lim.eventually_ge_atTop 2] with k hk1 hr_pi hkeps_ge2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let r : ℝ := rCut k ε
  let a : ℝ := r / 2
  let s : ℝ := 1 / Real.sqrt (k : ℝ)
  have hs_pos : 0 < s := by positivity
  have hs_le_a : s ≤ a := by
    have hmul_eq : Real.sqrt (k : ℝ) * r = (k : ℝ) ^ ε := by
      dsimp only [r]
      rw [Real.sqrt_eq_rpow, rCut_def, ← Real.rpow_add hk_pos]
      congr 1; ring
    have h2_le : 2 ≤ Real.sqrt (k : ℝ) * r := hmul_eq.symm ▸ hkeps_ge2
    dsimp only [s, a]
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk_pos) zero_lt_two]
    linarith
  have ha_lt_pi : a < Real.pi := by dsimp [a]; linarith [Real.pi_pos]
  have hs_lt_pi : s < Real.pi := hs_le_a.trans_lt ha_lt_pi
  let g : ℝ → ℝ := fun ξ ↦ if |ξ| ≤ a then Real.exp (-(k : ℝ) * ξ ^ 2) else 0
  have hg_nn : ∀ ξ : ℝ, 0 ≤ g ξ := fun ξ ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_le1 : ∀ ξ : ℝ, g ξ ≤ 1 := fun ξ ↦ by
    dsimp only [g]; split_ifs
    · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ξ))
    · exact zero_le_one
  have hg_meas : Measurable g := by
    have hS : MeasurableSet {ξ : ℝ | |ξ| ≤ a} :=
      (isClosed_le continuous_abs continuous_const).measurableSet
    have hind : g = {ξ : ℝ | |ξ| ≤ a}.indicator (fun ξ : ℝ ↦ Real.exp (-(k : ℝ) * ξ ^ 2)) := by
      ext ξ; simp [g, Set.indicator_apply]
    rw [hind]
    exact (by fun_prop : Continuous fun ξ : ℝ ↦ Real.exp (-(k : ℝ) * ξ ^ 2)).measurable.indicator
      hS
  have hg_int : IntervalIntegrable g volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn ξ)]; exact hg_le1 ξ
  have hpt : ∀ ξ₁ ξ₂ : ℝ, g ξ₁ * g ξ₂ ≤ gaussBoxIntegrand k ε ξ₁ ξ₂ := by
    intro ξ₁ ξ₂
    by_cases h1 : |ξ₁| ≤ a
    · by_cases h2 : |ξ₂| ≤ a
      · have hsq1 : ξ₁ ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs ξ₁]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hsq2 : ξ₂ ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs ξ₂]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have hr_nn : 0 ≤ r := rCut_nonneg k ε
        have hdisk : ξ₁ ^ 2 + ξ₂ ^ 2 ≤ r ^ 2 := by
          have ha2 : a ^ 2 + a ^ 2 = r ^ 2 / 2 := by dsimp [a]; ring
          nlinarith [sq_nonneg r]
        have hq := quadFormB_le hk1 ξ₁ ξ₂
        have hexp_le : -(k : ℝ) * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤ -(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂ := by
          nlinarith
        dsimp only [g, gaussBoxIntegrand]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hdisk h), ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      · dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
        exact gaussBoxIntegrand_nonneg k ε ξ₁ ξ₂
    · dsimp only [g]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
      exact gaussBoxIntegrand_nonneg k ε ξ₁ ξ₂
  have hg_prod_int :
      IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₁ * g ξ₂)
        volume (-Real.pi) Real.pi := by
    simpa only [intervalIntegral.integral_const_mul] using
      hg_int.mul_const (∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₂)
  have hmono_int :
      (∫ ξ in (-Real.pi)..Real.pi, g ξ) ^ 2 ≤
        ∫ ξ₁ in (-Real.pi)..Real.pi,
          ∫ ξ₂ in (-Real.pi)..Real.pi, gaussBoxIntegrand k ε ξ₁ ξ₂ := by
    have hinner : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi,
        ∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₁ * g ξ₂ ≤
          ∫ ξ₂ in (-Real.pi)..Real.pi, gaussBoxIntegrand k ε ξ₁ ξ₂ := fun ξ₁ _ ↦
      intervalIntegral.integral_mono_on hpi (hg_int.const_mul _)
        (gaussBoxIntegrand_inner_intervalIntegrable k ε ξ₁) fun ξ₂ _ ↦ hpt ξ₁ ξ₂
    have houter := intervalIntegral.integral_mono_on hpi hg_prod_int
      (gaussBoxIntegrand_outer_intervalIntegrable k ε) hinner
    have hfac : ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, g ξ₁ * g ξ₂ =
        (∫ ξ in (-Real.pi)..Real.pi, g ξ) ^ 2 := by
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, sq]
    exact hfac ▸ houter
  have h1d_ge : 2 * s * Real.exp (-1) ≤ ∫ ξ in (-Real.pi)..Real.pi, g ξ := by
    rw [intervalIntegral.integral_of_le hpi]
    have hsub : Set.Ioc (-s) s ⊆ Set.Ioc (-Real.pi) Real.pi := fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hset_mono :
        ∫ x in Set.Ioc (-s) s, g x ≤ ∫ x in Set.Ioc (-Real.pi) Real.pi, g x :=
      setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hg_int)
        (ae_of_all _ hg_nn) hsub.eventuallySubset
    have hc_int : IntegrableOn (fun _ : ℝ ↦ Real.exp (-1)) (Set.Ioc (-s) s) volume :=
      integrableOn_const (by simp)
    have hg_Ioc : IntegrableOn g (Set.Ioc (-s) s) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mp hg_int).mono_set hsub
    have hpt_s : ∀ x ∈ Set.Ioc (-s) s, Real.exp (-1) ≤ g x := fun x hx ↦ by
      have hx_abs : |x| ≤ s := abs_le.mpr ⟨hx.1.le, hx.2⟩
      have hx_le_a : |x| ≤ a := hx_abs.trans hs_le_a
      have hx_sq : x ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx_abs 2
      have hs_sq : (k : ℝ) * s ^ 2 = 1 := by
        dsimp only [s]; rw [one_div, inv_pow, Real.sq_sqrt hk_pos.le, mul_inv_cancel₀ hk_pos.ne']
      dsimp only [g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx_le_a h]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hconst_eq : ∫ _x in Set.Ioc (-s) s, Real.exp (-1) = 2 * s * Real.exp (-1) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ s - -s)]; ring
    exact hconst_eq.symm.trans_le
      ((setIntegral_mono_on hc_int hg_Ioc measurableSet_Ioc hpt_s).trans hset_mono)
  have hsq_ge : 4 * Real.exp (-2) / (k : ℝ) ≤ (∫ ξ in (-Real.pi)..Real.pi, g ξ) ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1d_ge 2)
    have hs_sq : s ^ 2 = (k : ℝ)⁻¹ := by
      dsimp only [s]; rw [one_div, inv_pow, Real.sq_sqrt hk_pos.le]
    have hexp2 : Real.exp (-1) ^ 2 = Real.exp (-2) := by rw [sq, ← Real.exp_add]; norm_num
    rw [mul_pow, mul_pow, hs_sq, hexp2, div_eq_mul_inv]; ring_nf; exact le_rfl
  change 4 * Real.exp (-2) / (k : ℝ) ≤
    ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, gaussBoxIntegrand k ε ξ₁ ξ₂
  exact hsq_ge.trans hmono_int

/-! ### 3. Lower bounds on `twinCountDegLT (dCutB k) k` and `twinCount k` -/

private noncomputable def cauchyIntegrandB (k : ℕ) (ξ₁ ξ₂ : ℝ) : ℂ :=
  (z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹ *
    ∏ j ∈ Finset.range (dCutB k), H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))

private noncomputable def innerCauchyIntegrand (k : ℕ) (ε ξ₁ ξ₂ : ℝ) : ℂ :=
  if ξ₁ ^ 2 + ξ₂ ^ 2 ≤ (rCut k ε) ^ 2 then cauchyIntegrandB k ξ₁ ξ₂ else 0

private noncomputable def outerCauchyIntegrand (k : ℕ) (ε ξ₁ ξ₂ : ℝ) : ℂ :=
  if (rCut k ε) ^ 2 < ξ₁ ^ 2 + ξ₂ ^ 2 then cauchyIntegrandB k ξ₁ ξ₂ else 0

private lemma continuous_cauchyIntegrandB {k : ℕ} (hk2 : 2 ≤ k) :
    Continuous (fun p : ℝ × ℝ ↦ cauchyIntegrandB k p.1 p.2) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hz1 : Continuous (fun p : ℝ × ℝ ↦ z1Ang k p.1) := by
    simp_rw [z1Ang_def]
    fun_prop
  have hz2 : Continuous (fun p : ℝ × ℝ ↦ z2Ang k p.2) := by
    simp_rw [z2Ang_def]
    fun_prop
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (z1Ang k p.1 ^ k)⁻¹) :=
    Continuous.inv₀ (hz1.pow k) fun p ↦ pow_ne_zero k (z1Ang_ne_zero hk1 p.1)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ (z2Ang k p.2 ^ (k - 1))⁻¹) :=
    Continuous.inv₀ (hz2.pow (k - 1)) fun p ↦ pow_ne_zero (k - 1) (z2Ang_ne_zero hk2 p.2)
  have hprod : ∀ d : ℕ, Continuous (fun p : ℝ × ℝ ↦
      ∏ j ∈ Finset.range d, H (z1Ang k p.1 * z2Ang k p.2 ^ j / ((j ! : ℂ) ^ 2))) := by
    intro d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      exact continuous_const
    | succ d ih =>
      simp_rw [Finset.prod_range_succ]
      exact ih.mul (continuous_H.comp ((hz1.mul (hz2.pow d)).div_const _))
  exact (h1.mul h2).mul (hprod (dCutB k))

private lemma cauchyIntegrandB_norm_le {k : ℕ} (hk2 : 2 ≤ k) (ξ₁ ξ₂ : ℝ) :
    ‖cauchyIntegrandB k ξ₁ ξ₂‖ ≤
      (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ * Real.exp (2 * (k : ℝ)) := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  have hnorm_pref :
      ‖(z1Ang k ξ₁ ^ k)⁻¹ * (z2Ang k ξ₂ ^ (k - 1))⁻¹‖ =
        (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ := by
    rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, norm_z1Ang, norm_z2Ang, ← mul_inv]
  have hnorm_prod :
      ‖∏ j ∈ Finset.range (dCutB k),
          H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖ ≤
        Real.exp (2 * (k : ℝ)) := by
    rw [norm_prod]
    calc
      ∏ j ∈ Finset.range (dCutB k),
          ‖H (z1Ang k ξ₁ * z2Ang k ξ₂ ^ j / ((j ! : ℂ) ^ 2))‖
          ≤ ∏ j ∈ Finset.range (dCutB k),
              Real.exp (2 * XSqrt k j * phaseHalfCos (ξ₁ + (j : ℝ) * ξ₂)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
              (fun j _ ↦ norm_H_z1Ang_mul_z2Ang_pow_le k ξ₁ ξ₂ j)
      _ ≤ ∏ j ∈ Finset.range (dCutB k), Real.exp (2 * XSqrt k j) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦
              Real.exp_le_exp.mpr (mul_le_of_le_one_right
                (mul_nonneg zero_le_two (XSqrt_nonneg k j)) (phaseHalfCos_le_one _))
      _ = Real.exp (∑ j ∈ Finset.range (dCutB k), 2 * XSqrt k j) :=
            (Real.exp_sum (Finset.range (dCutB k)) _).symm
      _ ≤ Real.exp (2 * (k : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            rw [← Finset.mul_sum]
            have hs := hasSum_XSqrt hk1
            have hle := (hs.summable.sum_le_tsum (Finset.range (dCutB k))
              fun j _ ↦ XSqrt_nonneg k j).trans_eq hs.tsum_eq
            linarith
  dsimp only [cauchyIntegrandB]
  rw [norm_mul, hnorm_pref]
  exact mul_le_mul_of_nonneg_left hnorm_prod (inv_nonneg.mpr hx_pos.le)

private lemma cauchySlice_measurable {k : ℕ} (hk2 : 2 ≤ k) {P : ℝ × ℝ → Prop}
    [DecidablePred P] (hP : MeasurableSet {p : ℝ × ℝ | P p}) :
    Measurable (fun p : ℝ × ℝ ↦ if P p then cauchyIntegrandB k p.1 p.2 else 0) := by
  have hind : (fun p : ℝ × ℝ ↦ if P p then cauchyIntegrandB k p.1 p.2 else 0) =
      {p : ℝ × ℝ | P p}.indicator (fun p : ℝ × ℝ ↦ cauchyIntegrandB k p.1 p.2) := by
    ext p; simp [Set.indicator_apply]
  rw [hind]
  exact (continuous_cauchyIntegrandB hk2).measurable.indicator hP

private lemma cauchySlice_inner_intervalIntegrable {k : ℕ} (hk2 : 2 ≤ k) {P : ℝ × ℝ → Prop}
    [DecidablePred P] (hP : MeasurableSet {p : ℝ × ℝ | P p}) (ξ₁ : ℝ) :
    IntervalIntegrable (fun ξ₂ ↦ if P (ξ₁, ξ₂) then cauchyIntegrandB k ξ₁ ξ₂ else 0)
      volume (-Real.pi) Real.pi := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  refine Integrable.of_bound ((cauchySlice_measurable hk2 hP).comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ((x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ * Real.exp (2 * (k : ℝ))) (ae_of_all _ fun ξ₂ ↦ ?_)
  split_ifs
  · exact cauchyIntegrandB_norm_le hk2 ξ₁ ξ₂
  · rw [norm_zero]; positivity

private lemma cauchySlice_outer_intervalIntegrable {k : ℕ} (hk2 : 2 ≤ k) {P : ℝ × ℝ → Prop}
    [DecidablePred P] (hP : MeasurableSet {p : ℝ × ℝ | P p}) :
    IntervalIntegrable
      (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi,
        if P (ξ₁, ξ₂) then cauchyIntegrandB k ξ₁ ξ₂ else 0)
      volume (-Real.pi) Real.pi := by
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi, IntegrableOn]
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp⟩
  have hprod : Integrable (fun p : ℝ × ℝ ↦ if P p then cauchyIntegrandB k p.1 p.2 else 0)
      ((volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    refine Integrable.of_bound (cauchySlice_measurable hk2 hP).aestronglyMeasurable
      ((x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ * Real.exp (2 * (k : ℝ))) (ae_of_all _ fun p ↦ ?_)
    split_ifs
    · exact cauchyIntegrandB_norm_le hk2 p.1 p.2
    · rw [norm_zero]; positivity
  simpa only [intervalIntegral.integral_of_le hpi] using hprod.integral_prod_left

private lemma intervalIntegrable_re {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x).re) volume a b := by
  change IntervalIntegrable (fun x ↦ Complex.reCLM (f x)) volume a b
  exact ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩

private lemma intervalIntegral_re_eq {f : ℝ → ℂ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x).re = ∫ x in a..b, (f x).re := by
  simpa only [Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hf).symm

private lemma outer_eventually_le_quarter_inner {C_out c_out c_g : ℝ}
    (hC_out : 0 < C_out) (hc_out : 0 < c_out) (hc_g : 0 < c_g) :
    ∀ᶠ k : ℕ in atTop,
      C_out * Real.exp (-c_out * (k : ℝ) ^ (1 / 6 : ℝ)) ≤
        (1 / 4 : ℝ) * c_g * innerRealProd k := by
  obtain ⟨C_prod, hC_prod, hprod_bd⟩ := innerRealProd_ge_of_eventually
  have hlog_nat : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_nat : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_nat
  have hlog_sq_div :
      Tendsto (fun k : ℕ ↦ (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ (1 / 6 : ℝ)) atTop (nhds 0) := by
    have ho : Tendsto (fun x : ℝ ↦ (Real.log x / x ^ (1 / 12 : ℝ)) ^ 2) atTop (nhds 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using
        ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero).pow 2
    refine (ho.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk1
    dsimp only [Function.comp_def]
    rw [div_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1 / 12 : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg k)]
    congr 2; norm_num
  let K_c : ℝ := |Real.log (4 * C_out / c_g)| + 1 + C_prod
  have hK_c : 0 < K_c := by positivity
  have hK_lim :
      Tendsto (fun k : ℕ ↦ K_c * ((Real.log (k : ℝ)) ^ 2 / (k : ℝ) ^ (1 / 6 : ℝ)))
        atTop (nhds 0) := by
    simpa only [mul_zero] using hlog_sq_div.const_mul K_c
  filter_upwards [eventually_ge_atTop 3, hprod_bd,
    hlog_nat.eventually_ge_atTop 1, hll_nat.eventually_ge_atTop 1,
    (tendsto_order.mp hK_lim).2 c_out hc_out] with k hk3 hinner_ge hL1 hLL1 hK_lt
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let L : ℝ := Real.log (k : ℝ)
  let LL : ℝ := Real.log L
  let LLL : ℝ := Real.log LL
  have hLLL_le_LL : LLL ≤ LL := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < LL); linarith
  have hLLL_nn : 0 ≤ LLL := Real.log_nonneg hLL1
  have h1 : L ^ 2 / (4 * LL) ≤ L ^ 2 := div_le_self (sq_nonneg L) (by linarith)
  have h2 : C_prod * L ^ 2 * LLL / LL ^ 2 ≤ C_prod * L ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hLLL_le_LL (by positivity) :
        C_prod * L ^ 2 * LLL ≤ C_prod * L ^ 2 * LL) (sq_nonneg LL)
    have heq : (C_prod * L ^ 2 * LL) / LL ^ 2 = C_prod * L ^ 2 / LL := by
      field_simp [(by linarith : LL ≠ 0)]
    exact hdiv.trans (heq ▸ div_le_self (by positivity) hLL1)
  have h3 : Real.log (4 * C_out / c_g) ≤ |Real.log (4 * C_out / c_g)| * L ^ 2 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    nlinarith [le_abs_self (Real.log (4 * C_out / c_g)), abs_nonneg (Real.log (4 * C_out / c_g))]
  have hK_mul_le : K_c * L ^ 2 ≤ c_out * (k : ℝ) ^ (1 / 6 : ℝ) :=
    ((div_lt_iff₀ (Real.rpow_pos_of_pos hk_pos _)).mp (by
      simpa only [mul_div_assoc'] using hK_lt)).le
  have hexp_cmp :
      Real.log (4 * C_out / c_g) + -(c_out * (k : ℝ) ^ (1 / 6 : ℝ)) ≤
        -(L ^ 2 / (4 * LL)) - C_prod * L ^ 2 * LLL / LL ^ 2 := by
    have hsum_le : Real.log (4 * C_out / c_g) + L ^ 2 / (4 * LL) +
        C_prod * L ^ 2 * LLL / LL ^ 2 ≤ K_c * L ^ 2 := by dsimp only [K_c]; linarith
    linarith
  have hratio_le :
      (4 * C_out / c_g) * Real.exp (-c_out * (k : ℝ) ^ (1 / 6 : ℝ)) ≤
        Real.exp (-L ^ 2 / (4 * LL) - C_prod * L ^ 2 * LLL / LL ^ 2) := by
    have hconst : 4 * C_out / c_g = Real.exp (Real.log (4 * C_out / c_g)) :=
      (Real.exp_log (by positivity)).symm
    rw [hconst, neg_mul, ← Real.exp_add, neg_div]
    exact Real.exp_le_exp.mpr hexp_cmp
  have hmul_pos := mul_le_mul_of_nonneg_left (hratio_le.trans hinner_ge)
    (by positivity : 0 ≤ (1 / 4 : ℝ) * c_g)
  refine le_trans ?_ hmul_pos
  have heq : (1 / 4 : ℝ) * c_g * ((4 * C_out / c_g) * Real.exp (-c_out * (k : ℝ) ^ (1 / 6 : ℝ))) =
      C_out * Real.exp (-c_out * (k : ℝ) ^ (1 / 6 : ℝ)) := by
    field_simp [hc_g.ne']
  rw [heq]

/-- Lower bound on the degree-restricted twin count `twinCountDegLT (dCutB k) k` in terms of
`innerRealProd k`. -/
theorem twinCountDegLT_dCutB_lower_bound :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      c * ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          innerRealProd k ≤
        (twinCountDegLT (dCutB k) k : ℝ) := by
  let ε : ℝ := 1 / 12
  have hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 6) := by constructor <;> norm_num [ε]
  have hε2 : ε ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hε.1, by linarith [hε.2]⟩
  obtain ⟨c_g, hc_g, hgauss⟩ := inner_gaussian_lower_bound hε
  obtain ⟨c_out, hc_out, C_out, hC_out, houter⟩ := outer_integral_norm_le hε2
  obtain ⟨E_tot, hE_lim, hinner⟩ := inner_integrand_eq_main_mul_one_add_err hε
  refine ⟨c_g * Real.exp (-1) / (16 * Real.pi ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hgauss, houter, hinner,
    (tendsto_order.mp hE_lim).2 (1 / 2 : ℝ) (by norm_num),
    outer_eventually_le_quarter_inner hC_out hc_out hc_g]
    with k hk2 hk_gauss hk_outer hk_inner hE_lt hk_cmp
  have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hk2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hx_pos : 0 < x1Opt k ^ k * x2Opt k ^ (k - 1) :=
    mul_pos (pow_pos (x1Opt_pos hk1) k) (pow_pos (x2Opt_pos hk2) (k - 1))
  have hS_in : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (rCut k ε) ^ 2} :=
    (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
      continuous_const).measurableSet
  have hS_out : MeasurableSet {p : ℝ × ℝ | (rCut k ε) ^ 2 < p.1 ^ 2 + p.2 ^ 2} :=
    (isOpen_lt continuous_const
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)).measurableSet
  have hinner_int' (ξ₁ : ℝ) :
      IntervalIntegrable (fun ξ₂ ↦ innerCauchyIntegrand k ε ξ₁ ξ₂) volume (-Real.pi) Real.pi :=
    cauchySlice_inner_intervalIntegrable hk2 hS_in ξ₁
  have houter_int' (ξ₁ : ℝ) :
      IntervalIntegrable (fun ξ₂ ↦ outerCauchyIntegrand k ε ξ₁ ξ₂) volume (-Real.pi) Real.pi :=
    cauchySlice_inner_intervalIntegrable hk2 hS_out ξ₁
  have hinner_outer_int :
      IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, innerCauchyIntegrand k ε ξ₁ ξ₂)
        volume (-Real.pi) Real.pi :=
    cauchySlice_outer_intervalIntegrable hk2 hS_in
  have houter_outer_int :
      IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, outerCauchyIntegrand k ε ξ₁ ξ₂)
        volume (-Real.pi) Real.pi :=
    cauchySlice_outer_intervalIntegrable hk2 hS_out
  have hcauchy := twinCountDegLT_eq_cauchy_ang (d := dCutB k) hk1 (x1Opt_pos hk1) (x2Opt_pos hk2)
  have hcauchy_eq :
      (twinCountDegLT (dCutB k) k : ℂ) =
        ((((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2) : ℝ) : ℂ) *
          ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            cauchyIntegrandB k ξ₁ ξ₂ := by
    rw [hcauchy]
    have hcast : ((k ! * (k - 1)! : ℝ) : ℂ) ^ 2 / ((2 * Real.pi : ℂ) ^ 2) =
        ((((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    congr 1
    refine intervalIntegral.integral_congr fun ξ₁ _ ↦
      intervalIntegral.integral_congr fun ξ₂ _ ↦ ?_
    dsimp only [cauchyIntegrandB]
    simp_rw [← z1Ang_def, ← z2Ang_def, genFunDegLT_def]
  have hre_formula :
      (twinCountDegLT (dCutB k) k : ℝ) =
        ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2) *
          (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            cauchyIntegrandB k ξ₁ ξ₂).re := by
    simpa only [Complex.natCast_re] using
      (congrArg Complex.re hcauchy_eq).trans (Complex.re_ofReal_mul _ _)
  have hsplit_int :
      ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, cauchyIntegrandB k ξ₁ ξ₂ =
        (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            innerCauchyIntegrand k ε ξ₁ ξ₂) +
          (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            outerCauchyIntegrand k ε ξ₁ ξ₂) := by
    have hinner_add : ∀ ξ₁ : ℝ,
        ∫ ξ₂ in (-Real.pi)..Real.pi, cauchyIntegrandB k ξ₁ ξ₂ =
          (∫ ξ₂ in (-Real.pi)..Real.pi, innerCauchyIntegrand k ε ξ₁ ξ₂) +
            (∫ ξ₂ in (-Real.pi)..Real.pi, outerCauchyIntegrand k ε ξ₁ ξ₂) := by
      intro ξ₁
      rw [← intervalIntegral.integral_add (hinner_int' ξ₁) (houter_int' ξ₁)]
      refine intervalIntegral.integral_congr fun ξ₂ _ ↦ ?_
      dsimp only [innerCauchyIntegrand, outerCauchyIntegrand]
      split_ifs with h1 h2 h2
      · linarith
      · rw [add_zero]
      · rw [zero_add]
      · exfalso; exact (lt_or_ge (rCut k ε ^ 2) (ξ₁ ^ 2 + ξ₂ ^ 2)).elim h2 h1
    simp_rw [hinner_add]
    exact intervalIntegral.integral_add hinner_outer_int houter_outer_int
  let I_in : ℂ :=
    ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, innerCauchyIntegrand k ε ξ₁ ξ₂
  let I_out : ℂ :=
    ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, outerCauchyIntegrand k ε ξ₁ ξ₂
  have hre_Iin :
      I_in.re =
        ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
          (innerCauchyIntegrand k ε ξ₁ ξ₂).re := by
    rw [intervalIntegral_re_eq hinner_outer_int]
    exact intervalIntegral.integral_congr fun ξ₁ _ ↦ intervalIntegral_re_eq (hinner_int' ξ₁)
  let M_k : ℝ := Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1)) * innerRealProd k
  have hM_nn : 0 ≤ M_k := by have := innerRealProd_pos k; positivity
  have hpt_in : ∀ ξ₁ ξ₂ : ℝ,
      (1 / 2 : ℝ) * M_k * gaussBoxIntegrand k ε ξ₁ ξ₂ ≤
        (innerCauchyIntegrand k ε ξ₁ ξ₂).re := by
    intro ξ₁ ξ₂
    dsimp only [innerCauchyIntegrand, gaussBoxIntegrand]
    split_ifs with hξ
    · obtain ⟨h_eq, h_err⟩ := hk_inner ξ₁ ξ₂ hξ
      have hre_eq : (cauchyIntegrandB k ξ₁ ξ₂).re =
          M_k * Real.exp (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂) *
            (1 + (innerErr k ξ₁ ξ₂).re) := by
        dsimp only [cauchyIntegrandB, M_k]
        rw [h_eq, Complex.re_ofReal_mul]; simp only [Complex.add_re, Complex.one_re]; ring
      have hre_ge_half : (1 / 2 : ℝ) ≤ 1 + (innerErr k ξ₁ ξ₂).re := by
        have h1 : |(innerErr k ξ₁ ξ₂).re| ≤ ‖innerErr k ξ₁ ξ₂‖ := Complex.abs_re_le_norm _
        linarith [(abs_le.mp (h1.trans (h_err.trans hE_lt.le))).1]
      rw [hre_eq]
      nlinarith [mul_nonneg hM_nn (Real.exp_pos (-(k : ℝ) / 4 * quadFormB k ξ₁ ξ₂)).le]
    · simp
  have hIin_ge : (1 / 2 : ℝ) * M_k * (c_g / (k : ℝ)) ≤ I_in.re := by
    have houter_int :
        IntervalIntegrable (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi,
            (innerCauchyIntegrand k ε ξ₁ ξ₂).re) volume (-Real.pi) Real.pi := by
      have heq :
          (fun ξ₁ ↦ ∫ ξ₂ in (-Real.pi)..Real.pi, (innerCauchyIntegrand k ε ξ₁ ξ₂).re) =
            fun ξ₁ ↦ (∫ ξ₂ in (-Real.pi)..Real.pi, innerCauchyIntegrand k ε ξ₁ ξ₂).re := by
        ext ξ₁; exact (intervalIntegral_re_eq (hinner_int' ξ₁)).symm
      rw [heq]; exact intervalIntegrable_re hinner_outer_int
    have hmono1 : ∀ ξ₁ ∈ Set.Icc (-Real.pi) Real.pi,
        (1 / 2 : ℝ) * M_k * ∫ ξ₂ in (-Real.pi)..Real.pi, gaussBoxIntegrand k ε ξ₁ ξ₂ ≤
          ∫ ξ₂ in (-Real.pi)..Real.pi, (innerCauchyIntegrand k ε ξ₁ ξ₂).re := fun ξ₁ _ ↦ by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hpi
        ((gaussBoxIntegrand_inner_intervalIntegrable k ε ξ₁).const_mul _)
        (intervalIntegrable_re (hinner_int' ξ₁)) fun ξ₂ _ ↦ hpt_in ξ₁ ξ₂
    have hmono2 :
        (1 / 2 : ℝ) * M_k * ∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi,
            gaussBoxIntegrand k ε ξ₁ ξ₂ ≤ I_in.re := by
      rw [hre_Iin, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hpi
        ((gaussBoxIntegrand_outer_intervalIntegrable k ε).const_mul _) houter_int hmono1
    exact (mul_le_mul_of_nonneg_left hk_gauss
      (by positivity : 0 ≤ (1 / 2 : ℝ) * M_k)).trans hmono2
  have hIout_le : ‖I_out‖ ≤ (1 / 4 : ℝ) * M_k * (c_g / (k : ℝ)) := by
    have h2ε : 2 * ε = (1 / 6 : ℝ) := by norm_num [ε]
    have hnorm_bd :
        ‖I_out‖ ≤ C_out * Real.exp (2 * (k : ℝ) - c_out * (k : ℝ) ^ (1 / 6 : ℝ)) /
            (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ)) := by
      simpa only [I_out, outerCauchyIntegrand, cauchyIntegrandB, h2ε] using hk_outer
    refine hnorm_bd.trans ?_
    have heq_lhs :
        C_out * Real.exp (2 * (k : ℝ) - c_out * (k : ℝ) ^ (1 / 6 : ℝ)) /
            (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ)) =
          (Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ))) *
            (C_out * Real.exp (-c_out * (k : ℝ) ^ (1 / 6 : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    have heq_rhs :
        (1 / 4 : ℝ) * M_k * (c_g / (k : ℝ)) =
          (Real.exp (2 * (k : ℝ)) / (x1Opt k ^ k * x2Opt k ^ (k - 1) * (k : ℝ))) *
            ((1 / 4 : ℝ) * c_g * innerRealProd k) := by dsimp only [M_k]; ring
    rw [heq_lhs, heq_rhs]
    exact mul_le_mul_of_nonneg_left hk_cmp (by positivity)
  have hre_total :
      (1 / 4 : ℝ) * M_k * (c_g / (k : ℝ)) ≤
        (∫ ξ₁ in (-Real.pi)..Real.pi,
          ∫ ξ₂ in (-Real.pi)..Real.pi, cauchyIntegrandB k ξ₁ ξ₂).re := by
    have hre_out : -‖I_out‖ ≤ I_out.re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm I_out)).1]
    have hsum_re :
        (∫ ξ₁ in (-Real.pi)..Real.pi, ∫ ξ₂ in (-Real.pi)..Real.pi, cauchyIntegrandB k ξ₁ ξ₂).re =
          I_in.re + I_out.re := by rw [hsplit_int, Complex.add_re]
    linarith
  have hkm1_fac : ((k - 1)! : ℝ) = (k ! : ℝ) / (k : ℝ) := by
    have hk_fac : (k : ℝ) * ((k - 1)! : ℝ) = (k ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega : k ≠ 0)
    exact eq_div_of_mul_eq hk_pos.ne' (by linarith)
  have hx_ub := x1Opt_pow_mul_x2Opt_pow_le hk2
  have hM_ge :
      Real.exp (-1) * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k) * innerRealProd k ≤ M_k := by
    have hinv :
        (Real.exp 1 * (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)))⁻¹ ≤
          (x1Opt k ^ k * x2Opt k ^ (k - 1))⁻¹ :=
      inv_anti₀ hx_pos hx_ub
    have hexp4 : Real.exp (2 * (k : ℝ)) * Real.exp (2 * (k : ℝ)) = Real.exp (4 * (k : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have heq_lhs :
        Real.exp (-1) * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k) =
          Real.exp (2 * (k : ℝ)) *
            (Real.exp 1 * (k : ℝ) ^ (2 * k) * Real.exp (-2 * (k : ℝ)))⁻¹ := by
      rw [Real.exp_neg, ← hexp4, show -2 * (k : ℝ) = -(2 * (k : ℝ)) by ring, Real.exp_neg]
      have hk2k_ne : (k : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hk2k_ne, (Real.exp_pos 1).ne', (Real.exp_pos (2 * (k : ℝ))).ne']
    dsimp only [M_k]
    rw [heq_lhs, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le) (innerRealProd_pos k).le
  have hcomb :
      ((k ! * (k - 1)! : ℝ) ^ 2) / ((2 * Real.pi) ^ 2) *
          ((1 / 4 : ℝ) *
            (Real.exp (-1) * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k) * innerRealProd k) *
            (c_g / (k : ℝ))) =
        (c_g * Real.exp (-1) / (16 * Real.pi ^ 2)) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          innerRealProd k := by
    rw [hkm1_fac, show (k : ℝ) ^ (2 * k + 3) = (k : ℝ) ^ (2 * k) * (k : ℝ) ^ 3 by rw [pow_add]]
    have hk2k_ne : (k : ℝ) ^ (2 * k) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hk_pos.ne', hk2k_ne]
    ring
  rw [hre_formula, ← hcomb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM_ge (by positivity)) (by positivity)).trans hre_total

/-- Explicit asymptotic lower bound on `twinCountDegLT (dCutB k) k`. -/
theorem twinCountDegLT_dCutB_asymp_lower_bound :
    ∃ C > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      c * ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
            C * (Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
              (Real.log (Real.log (k : ℝ))) ^ 2) ≤
        (twinCountDegLT (dCutB k) k : ℝ) := by
  obtain ⟨c, hc, htc⟩ := twinCountDegLT_dCutB_lower_bound
  obtain ⟨C, hC, hprod⟩ := innerRealProd_ge_of_eventually
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [htc, hprod] with k htc_k hprod_k
  exact (mul_le_mul_of_nonneg_left hprod_k (by positivity)).trans htc_k

/-- Explicit asymptotic lower bound on the unrestricted twin-pair count `twinCount k`. -/
theorem twinCount_asymp_lower_bound :
    ∃ C > 0, ∃ c > 0, ∀ᶠ k : ℕ in atTop,
      c * ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) *
          Real.exp (-(Real.log (k : ℝ)) ^ 2 / (4 * Real.log (Real.log (k : ℝ))) -
            C * (Real.log (k : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k : ℝ))) /
              (Real.log (Real.log (k : ℝ))) ^ 2) ≤
        (twinCount k : ℝ) := by
  obtain ⟨C, hC, c, hc, hbd⟩ := twinCountDegLT_dCutB_asymp_lower_bound
  refine ⟨C, hC, c, hc, ?_⟩
  filter_upwards [hbd] with k hk_bd
  exact hk_bd.trans (Nat.cast_le.mpr (twinCountDegLT_le_twinCount (dCutB k) k))

/-! ### 4. Lower Stirling combinatorial ratio bound -/

/-- Stirling lower bound on the combinatorial ratio appearing in `expectedTwinsDegLT`:
there exists `c > 0` such that for all `1 ≤ k` and `4 * k ≤ n`,
$$
  c \frac{n^2}{k^2} \le
    \frac{\binom{n}{k}\binom{n - k}{k} (n - 2k)^{n - 2k + 1}}{n^{n - 1}}
    \cdot \frac{(k!)^4 e^{4k}}{k^{2k + 3}}.
$$ -/
theorem stirling_combinatorial_ratio_ge :
    ∃ c > 0, ∀ n k : ℕ, 1 ≤ k → 4 * k ≤ n →
      c * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤
        ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
          ((n - 2 * k : ℕ) : ℝ) ^ (n - 2 * k + 1) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) /
        (n : ℝ) ^ (n - 1) := by
  refine ⟨Real.pi * Real.exp (-1 / 12), by positivity, fun n k hk hkn ↦ ?_⟩
  let m : ℕ := n - 2 * k
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hn : 1 ≤ n := by omega
  have hmn : m ≤ n := Nat.sub_le n (2 * k)
  have hm_half_n : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have hnat : n ≤ 2 * m := by dsimp [m]; omega
    have hreal : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hch_nat :
      Nat.choose n k * Nat.choose (n - k) k * (k ! ^ 2 * m !) = n ! := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n - k)
    have hsub : n - k - k = m := by dsimp [m]; omega
    rw [hsub] at h2
    calc
      Nat.choose n k * Nat.choose (n - k) k * (k ! ^ 2 * m !)
          = (Nat.choose n k * k !) * (Nat.choose (n - k) k * k ! * m !) := by ring
      _ = Nat.choose n k * k ! * (n - k)! := by rw [h2]
      _ = n ! := h1
  have hch_real :
      ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) =
        (n ! : ℝ) / ((k ! : ℝ) ^ 2 * (m ! : ℝ)) := by
    have hcast : ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) *
        ((k ! : ℝ) ^ 2 * (m ! : ℝ)) = (n ! : ℝ) := by exact_mod_cast hch_nat
    exact eq_div_of_mul_eq (by positivity) hcast
  have hrhs_simp :
      ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) * (m : ℝ) ^ (m + 1) *
          ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) /
        (n : ℝ) ^ (n - 1) =
      (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) /
        ((m ! : ℝ) * (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) := by
    rw [hch_real]
    have h1 : (k ! : ℝ) ≠ 0 := by positivity
    have h2 : (m ! : ℝ) ≠ 0 := by positivity
    have h3 : (k : ℝ) ^ (2 * k + 3) ≠ 0 := by positivity
    have h4 : (n : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4]
  have hn_st := stirling_factorial_lower n
  have hk_st := stirling_factorial_lower k
  have hm_st := stirling_factorial_upper hm
  have hk_sq :
      (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 ≤ (k ! : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hk_st 2
  have hnum_ge :
      (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) * (m : ℝ) ^ (m + 1) *
          (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
          Real.exp (4 * (k : ℝ)) ≤
        (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) := by gcongr
  have hden_le :
      ((m ! : ℝ) * (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) ≤
        (Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1) := by gcongr
  have hratio_ge :
      ((Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) * (m : ℝ) ^ (m + 1) *
          (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
          Real.exp (4 * (k : ℝ))) /
        ((Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) ≤
      (n ! : ℝ) * (m : ℝ) ^ (m + 1) * (k ! : ℝ) ^ 2 * Real.exp (4 * (k : ℝ)) /
        ((m ! : ℝ) * (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) :=
    div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
  have hexp_cancel :
      Real.exp (4 * (k : ℝ)) * (Real.exp 1) ^ m =
        (Real.exp 1) ^ n * ((Real.exp 1) ^ k) ^ 2 := by
    have hmnk : 4 * k + m = n + 2 * k := by dsimp [m]; omega
    have hexp_m : (Real.exp 1) ^ m = Real.exp (m : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_n : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_k : ((Real.exp 1) ^ k) ^ 2 = Real.exp (2 * (k : ℝ)) := by
      rw [← pow_mul, ← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one, mul_comm]
    rw [hexp_m, hexp_n, hexp_k, ← Real.exp_add, ← Real.exp_add]
    congr 1; exact_mod_cast hmnk
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ (n - 1) * (n : ℝ) := by
    have hpow_n : n = n - 1 + 1 := by omega
    conv_lhs => rhs; rw [hpow_n]
    exact pow_succ (n : ℝ) (n - 1)
  have hlhs_eq :
      ((Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) * (m : ℝ) ^ (m + 1) *
          (Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1) ^ k) ^ 2 *
          Real.exp (4 * (k : ℝ))) /
        ((Real.exp (1 / 12) * Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (k : ℝ) ^ (2 * k + 3) * (n : ℝ) ^ (n - 1)) =
        2 * Real.pi * Real.exp (-1 / 12) *
          ((n : ℝ) * Real.sqrt n * Real.sqrt m) / (k : ℝ) ^ 2 := by
    have hsqrt2pi_n : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
      Real.sqrt_mul hpi_pos.le _
    have hsqrt2pi_m : Real.sqrt (2 * Real.pi * m) = Real.sqrt (2 * Real.pi) * Real.sqrt m :=
      Real.sqrt_mul hpi_pos.le _
    have hsqrt2pi_k : Real.sqrt (2 * Real.pi * k) ^ 2 = 2 * Real.pi * k :=
      Real.sq_sqrt (by positivity)
    have hexp_neg : (Real.exp (1 / 12))⁻¹ = Real.exp (-1 / 12) := by
      rw [← Real.exp_neg]; congr 1; norm_num
    have hsqrt_2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    have hsqrt_m_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have hsplit_k : (k : ℝ) ^ (2 * k + 3) = ((k : ℝ) ^ k) ^ 2 * (k : ℝ) * (k : ℝ) ^ 2 := by
      rw [pow_add, pow_mul, show (k : ℝ) ^ 3 = (k : ℝ) * (k : ℝ) ^ 2 by ring]; ring
    have hm_div : (m : ℝ) / Real.sqrt m = Real.sqrt m := by
      rw [div_eq_iff hsqrt_m_ne, Real.mul_self_sqrt hm_pos.le]
    rw [hsqrt2pi_n, hsqrt2pi_m, mul_pow, hsqrt2pi_k]
    simp only [div_pow]
    rw [hn_pow, pow_succ (m : ℝ) m, hsplit_k]
    have hrearr :
        ((Real.sqrt (2 * Real.pi) * Real.sqrt n *
            ((n : ℝ) ^ (n - 1) * (n : ℝ) / Real.exp 1 ^ n)) * ((m : ℝ) ^ m * (m : ℝ)) *
            ((2 * Real.pi * (k : ℝ)) * (((k : ℝ) ^ k) ^ 2 / (Real.exp 1 ^ k) ^ 2)) *
            Real.exp (4 * (k : ℝ))) /
          ((Real.exp (1 / 12) * (Real.sqrt (2 * Real.pi) * Real.sqrt m) *
              ((m : ℝ) ^ m / Real.exp 1 ^ m)) *
            (((k : ℝ) ^ k) ^ 2 * (k : ℝ) * (k : ℝ) ^ 2) * (n : ℝ) ^ (n - 1)) =
        (Real.exp (1 / 12))⁻¹ * (2 * Real.pi) *
            ((n : ℝ) * Real.sqrt n * ((m : ℝ) / Real.sqrt m)) *
            (Real.exp (4 * (k : ℝ)) * Real.exp 1 ^ m /
              (Real.exp 1 ^ n * (Real.exp 1 ^ k) ^ 2)) / (k : ℝ) ^ 2 := by
      field_simp [(Real.exp_pos 1).ne', hsqrt_2pi_ne, hsqrt_m_ne, hm_pos.ne', hk_pos.ne',
        hn_pos.ne', (Real.exp_pos (1 / 12 : ℝ)).ne']
    rw [hrearr, hexp_neg, hexp_cancel, div_self (by positivity), mul_one, hm_div]
    ring
  have hsqrt_mn_ge : (n : ℝ) / 2 ≤ Real.sqrt n * Real.sqrt m := by
    have hle : Real.sqrt m ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hmn)
    calc
      (n : ℝ) / 2 ≤ (m : ℝ) := hm_half_n
      _ = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
      _ ≤ Real.sqrt n * Real.sqrt m := by gcongr
  have hfinal_ge :
      Real.pi * Real.exp (-1 / 12) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤
        2 * Real.pi * Real.exp (-1 / 12) *
          ((n : ℝ) * Real.sqrt n * Real.sqrt m) / (k : ℝ) ^ 2 := by
    have hmul : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * Real.sqrt n * Real.sqrt m := by
      calc
        (n : ℝ) ^ 2 / 2 = (n : ℝ) * ((n : ℝ) / 2) := by ring
        _ ≤ (n : ℝ) * (Real.sqrt n * Real.sqrt m) := by gcongr
        _ = (n : ℝ) * Real.sqrt n * Real.sqrt m := by ring
    have hmul_c :
        Real.pi * Real.exp (-1 / 12) * (n : ℝ) ^ 2 ≤
          2 * Real.pi * Real.exp (-1 / 12) * ((n : ℝ) * Real.sqrt n * Real.sqrt m) := by
      have := mul_le_mul_of_nonneg_left hmul
        (by positivity : 0 ≤ 2 * Real.pi * Real.exp (-1 / 12))
      linarith
    exact div_le_div_of_nonneg_right hmul_c (sq_nonneg _)
  change Real.pi * Real.exp (-1 / 12) * (n : ℝ) ^ 2 / (k : ℝ) ^ 2 ≤
    ((Nat.choose n k * Nat.choose (n - k) k : ℕ) : ℝ) * (m : ℝ) ^ (m + 1) *
      ((k ! : ℝ) ^ 4 * Real.exp (4 * (k : ℝ)) / (k : ℝ) ^ (2 * k + 3)) / (n : ℝ) ^ (n - 1)
  rw [hrhs_simp]
  exact hfinal_ge.trans (hlhs_eq.symm.trans_le hratio_ge)

/-! ### 5. Note (i), Theorem `\ref{thmStar}` Part (b), and Bundled Main Theorem -/

/-- **Note (i)** of `arXiv:2312.01190`: for every `δ ∈ (0, 2)`, even the degree-restricted
expected number of twin pairs `expectedTwinsDegLT (dCutB (kLowerCut n δ)) n (kLowerCut n δ)`
diverges to `∞` as `n → ∞`. -/
theorem note_i_expectedTwinsDegLT_tendsto {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 2) :
    Tendsto (fun n : ℕ ↦ expectedTwinsDegLT (dCutB (kLowerCut n δ)) n (kLowerCut n δ))
      atTop atTop := by
  let k : ℕ → ℕ := fun n ↦ kLowerCut n δ
  have hk_lim : Tendsto k atTop atTop := tendsto_kLowerCut_atTop hδ.2
  obtain ⟨C, hC, c₁, hc₁, htc⟩ := twinCountDegLT_dCutB_asymp_lower_bound
  obtain ⟨c₀, hc₀, hst⟩ := stirling_combinatorial_ratio_ge
  have hlog_nat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_k_nat : Tendsto (fun n : ℕ ↦ Real.log (Real.log (k n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_lim))
  have hlog_k_div :
      Tendsto (fun n : ℕ ↦ Real.log (k n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hdom :
        Tendsto (fun n : ℕ ↦ (2 - δ) *
          (Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)))
          atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_sqrt_log_log_div_log_zero.const_mul (2 - δ)
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [hlog_nat.eventually_gt_atTop 0] with n hL_pos
      exact div_nonneg (Real.log_natCast_nonneg (k n)) hL_pos.le
    · filter_upwards [hlog_nat.eventually_gt_atTop 0] with n hL_pos
      have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr (one_le_kLowerCut n hδ.2.le)
      have hfl_le : (k n : ℝ) ≤ Real.exp ((2 - δ) *
          Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)))) := by
        dsimp only [k, kLowerCut]; exact Nat.floor_le (Real.exp_nonneg _)
      have hlog_le := Real.log_le_log hk_pos hfl_le
      rw [Real.log_exp] at hlog_le
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlog_le hL_pos.le
  have hL :
      Tendsto
        (fun n : ℕ ↦
          (Real.log (k n : ℝ)) ^ 2 / (Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ)))
        atTop (nhds (2 * (2 - δ) ^ 2)) := by
    simpa only [k, kLowerCut_def] using log_log_asymptotic (sub_pos.mpr hδ.2)
  have hLLL_div :
      Tendsto
        (fun n : ℕ ↦ Real.log (Real.log (Real.log (k n : ℝ))) / Real.log (Real.log (k n : ℝ)))
        atTop (nhds 0) :=
    tendsto_log_div_self_atTop.comp hll_k_nat
  let E : ℕ → ℝ := fun n ↦
    2 - 2 * (Real.log (k n : ℝ) / Real.log (n : ℝ)) -
      (Real.log (k n : ℝ)) ^ 2 / (4 * Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ)) -
      C * ((Real.log (k n : ℝ)) ^ 2 / (Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ))) *
        (Real.log (Real.log (Real.log (k n : ℝ))) / Real.log (Real.log (k n : ℝ)))
  have hE_lim : Tendsto E atTop (nhds (2 - (2 - δ) ^ 2 / 2)) := by
    have h1 : Tendsto (fun n : ℕ ↦ 2 - 2 * (Real.log (k n : ℝ) / Real.log (n : ℝ)))
        atTop (nhds 2) := by
      simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlog_k_div.const_mul 2)
    have h2 :
        Tendsto
          (fun n : ℕ ↦
            (Real.log (k n : ℝ)) ^ 2 / (4 * Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ)))
          atTop (nhds ((2 - δ) ^ 2 / 2)) := by
      have heq :
          (fun n : ℕ ↦
            (Real.log (k n : ℝ)) ^ 2 / (4 * Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ))) =
          fun n ↦ (1 / 4 : ℝ) *
            ((Real.log (k n : ℝ)) ^ 2 / (Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ))) := by
        ext n; ring
      rw [heq, show (2 - δ) ^ 2 / 2 = (1 / 4 : ℝ) * (2 * (2 - δ) ^ 2) by ring]
      exact hL.const_mul (1 / 4)
    have h3 :
        Tendsto
          (fun n : ℕ ↦
            C * ((Real.log (k n : ℝ)) ^ 2 / (Real.log (Real.log (k n : ℝ)) * Real.log (n : ℝ))) *
              (Real.log (Real.log (Real.log (k n : ℝ))) / Real.log (Real.log (k n : ℝ))))
          atTop (nhds 0) := by
      simpa only [mul_zero] using (hL.const_mul C).mul hLLL_div
    simpa only [E, sub_zero] using (h1.sub h2).sub h3
  let η : ℝ := (2 - (2 - δ) ^ 2 / 2) / 2
  have hη_pos : 0 < η := half_pos (two_sub_sq_pos hδ.1 hδ.2)
  have hdom_atTop :
      Tendsto (fun n : ℕ ↦ (c₁ * c₀) * Real.exp (η * Real.log (n : ℝ))) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hlog_nat.const_mul_atTop hη_pos)).const_mul_atTop
      (mul_pos hc₁ hc₀)
  refine tendsto_atTop_mono' atTop ?_ hdom_atTop
  filter_upwards [hk_lim.eventually htc, eventually_four_mul_kLowerCut_le hδ,
    hlog_nat.eventually_gt_atTop 0, hll_k_nat.eventually_gt_atTop 0,
    (tendsto_order.mp hE_lim).1 η (half_lt_self (two_sub_sq_pos hδ.1 hδ.2))]
    with n htc_n h4kn hL_pos hLL_pos hE_gt
  change 4 * k n ≤ n at h4kn
  have hk1 : 1 ≤ k n := one_le_kLowerCut n hδ.2.le
  have h2kn : 2 * k n < n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
  have hst_n := hst n (k n) hk1 h4kn
  rw [expectedTwinsDegLT_eq_formula hk1 h2kn]
  have hnum_nn :
      0 ≤ (Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
        ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1) / (n : ℝ) ^ (n - 1) := by positivity
  let Qk : ℝ :=
    -(Real.log (k n : ℝ)) ^ 2 / (4 * Real.log (Real.log (k n : ℝ))) -
      C * (Real.log (k n : ℝ)) ^ 2 * Real.log (Real.log (Real.log (k n : ℝ))) /
        (Real.log (Real.log (k n : ℝ))) ^ 2
  have hmid :
      (c₁ * c₀) * ((n : ℝ) ^ 2 / (k n : ℝ) ^ 2 * Real.exp Qk) ≤
        ((Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
          (twinCountDegLT (dCutB (k n)) (k n) : ℝ) *
          ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1)) / (n : ℝ) ^ (n - 1) := by
    calc
      (c₁ * c₀) * ((n : ℝ) ^ 2 / (k n : ℝ) ^ 2 * Real.exp Qk)
          = c₁ * (c₀ * (n : ℝ) ^ 2 / (k n : ℝ) ^ 2) * Real.exp Qk := by ring
      _ ≤ c₁ * (((Nat.choose n (k n) * Nat.choose (n - k n) (k n) : ℕ) : ℝ) *
              ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1) *
              (((k n)! : ℝ) ^ 4 * Real.exp (4 * (k n : ℝ)) / (k n : ℝ) ^ (2 * k n + 3)) /
              (n : ℝ) ^ (n - 1)) * Real.exp Qk :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hst_n hc₁.le)
              (Real.exp_pos _).le
      _ = ((Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
              ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1) / (n : ℝ) ^ (n - 1)) *
            (c₁ * (((k n)! : ℝ) ^ 4 * Real.exp (4 * (k n : ℝ)) / (k n : ℝ) ^ (2 * k n + 3)) *
              Real.exp Qk) := by
            push_cast; ring
      _ ≤ ((Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
              ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1) / (n : ℝ) ^ (n - 1)) *
            (twinCountDegLT (dCutB (k n)) (k n) : ℝ) :=
            mul_le_mul_of_nonneg_left htc_n hnum_nn
      _ = ((Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
              (twinCountDegLT (dCutB (k n)) (k n) : ℝ) *
              ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1)) / (n : ℝ) ^ (n - 1) := by ring
  have hrewrite :
      (n : ℝ) ^ 2 / (k n : ℝ) ^ 2 * Real.exp Qk = Real.exp (E n * Real.log (n : ℝ)) := by
    have hn_sq : (n : ℝ) ^ 2 = Real.exp (2 * Real.log (n : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_pos]
    have hk_sq : (k n : ℝ) ^ 2 = Real.exp (2 * Real.log (k n : ℝ)) := by
      rw [show (2 : ℝ) * Real.log (k n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (k n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hk_pos]
    rw [hn_sq, hk_sq, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp only [E, Qk]
    field_simp [hL_pos.ne', hLL_pos.ne']
    ring
  have hexp_ge : Real.exp (η * Real.log (n : ℝ)) ≤ Real.exp (E n * Real.log (n : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hE_gt.le hL_pos.le)
  calc
    (c₁ * c₀) * Real.exp (η * Real.log (n : ℝ))
        ≤ (c₁ * c₀) * Real.exp (E n * Real.log (n : ℝ)) := by gcongr
    _ = (c₁ * c₀) * ((n : ℝ) ^ 2 / (k n : ℝ) ^ 2 * Real.exp Qk) := by rw [hrewrite]
    _ ≤ ((Nat.choose n (k n) : ℝ) * (Nat.choose (n - k n) (k n) : ℝ) *
            (twinCountDegLT (dCutB (k n)) (k n) : ℝ) *
            ((n - 2 * k n : ℕ) : ℝ) ^ (n - 2 * k n + 1)) / (n : ℝ) ^ (n - 1) := hmid

/-- **Theorem `\ref{thmStar}` Part (b)** of `arXiv:2312.01190`: for every `δ ∈ (0, 2)`, the
expected number of ordered twin pairs of subtrees of size `kLowerCut n δ` diverges to `∞` as
`n → ∞`. -/
theorem theorem_star_part_b {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 2) :
    Tendsto (fun n : ℕ ↦ expectedTwins n (kLowerCut n δ)) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ expectedTwinsDegLT_le_expectedTwins _ n _)
    (note_i_expectedTwinsDegLT_tendsto hδ)

/-- **Theorem `\ref{thmStar}`** of `arXiv:2312.01190`, together with Note `(i)`:
* **(a)** For every `δ > 0`, $\sum_{k \ge K_n(\delta)} m_n(k) \to 0$ as `n → ∞`, and with high
  probability a random rooted Cayley tree on `Fin n` has no twin pair of size `≥ K_n(\delta)`.
* **(b)** For every `δ ∈ (0, 2)`, $m_n(k_n(\delta)) \to \infty$ as `n → ∞`, and even the
  degree-restricted expectation `expectedTwinsDegLT (dCutB (kLowerCut n δ)) n (kLowerCut n δ)`
  diverges to `∞` (Note `(i)`). -/
theorem theorem_star :
    (∀ {δ : ℝ}, 0 < δ →
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, if kUpperCut n δ ≤ k then expectedTwins n k else 0)
        atTop (nhds 0)) ∧
    (∀ {δ : ℝ}, 0 < δ →
      Tendsto
        (fun n : ℕ ↦
          (Nat.card {p : {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} //
            hasTwinGE n (kUpperCut n δ) p} : ℝ) /
          (Nat.card {p : Fin n × SimpleGraph (Fin n) // p.2.IsTree} : ℝ))
        atTop (nhds 0)) ∧
    (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 2 →
      Tendsto (fun n : ℕ ↦ expectedTwins n (kLowerCut n δ)) atTop atTop) ∧
    (∀ {δ : ℝ}, δ ∈ Set.Ioo (0 : ℝ) 2 →
      Tendsto (fun n : ℕ ↦ expectedTwinsDegLT (dCutB (kLowerCut n δ)) n (kLowerCut n δ))
        atTop atTop) :=
  ⟨fun hδ ↦ theorem_star_part_a hδ, fun hδ ↦ theorem_star_part_a_whp hδ,
    fun hδ ↦ theorem_star_part_b hδ, fun hδ ↦ note_i_expectedTwinsDegLT_tendsto hδ⟩

end Papers.arxiv_2312_01190
