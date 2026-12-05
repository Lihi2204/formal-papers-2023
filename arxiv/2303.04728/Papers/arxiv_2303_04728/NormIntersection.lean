module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zakhar Kabluchko, Joscha Prochno, Mathias
   Sonnleitner, "A probabilistic approach to Lorentz balls ℓq,1n", arXiv:2303.04728,
   https://arxiv.org/abs/2303.04728, DOI: https://doi.org/10.1016/j.jfa.2024.110682. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2303_04728.Defs

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UniformSpace.HeineCantor
import Papers.arxiv_2303_04728.LorentzBall
import Papers.arxiv_2303_04728.UniformApprox
import Papers.arxiv_2303_04728.VolumeAsymptotics
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Volume Radii, $\ell_r^n$-Norm LLN, and Ball Intersection Thresholds

This module proves:
- Volume radius asymptotics for $\mathbb{B}_{q,1}^n$ (`cor:volume`, `eq:asymptotics`),
- Moment evaluation and the weak law of large numbers for $n^{-1/r}\|X^{(n)}\|_r$ on
  $\mathbb{D}_{q,1}^n$ (`pro:lln-norm`),
- Asymptotic volume radius of $\ell_r^n$ unit balls (`eq:dirichlet`) and the
  Schechtman--Schmuckenschläger intersection threshold for $\mathbb{D}_{q,1}^n \cap t\mathbb{D}_r^n$
  (`pro:intersect`),
- The boundary limit $\lim_{q \to 1^+} A_{q,r}$ via the Gamma ratio asymptotic
  $\Gamma(x+\alpha)/(\Gamma(x) x^\alpha) \to 1$, and the $q \to \infty$ limit
  $\lim_{q \to \infty} A_{q,r} = A_{\infty,r}$.

## Source correspondence

Corresponds to `cor:volume` (`eq:asymptotics`), `pro:lln-norm`, `eq:dirichlet`, `pro:intersect`,
and the boundary remark in Sections 2 and 3.5 of Zakhar Kabluchko, Joscha Prochno, and Mathias
Sonnleitner, "A probabilistic approach to Lorentz balls $\ell_{q,1}^n$" (`arXiv:2303.04728`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Pointwise Topology Asymptotics

namespace Papers.arxiv_2303_04728

/-! ### 1. Volume Radius Asymptotics (`cor:volume`, `eq:asymptotics`) -/

/-- Exact asymptotic ratio for the volume radius $\mathrm{vol}_n(\mathbb{B}_{q,1}^n)^{1/n}$
(`cor:volume` / `eq:asymptotics`). -/
theorem tendsto_vol_rpow_inv_lorentzUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ ↦ (volume.real (lorentzUnitBall q 1 n)) ^ (n : ℝ)⁻¹ /
      (if q = ⊤ then 2 * (Real.log n)⁻¹
        else (2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)))
      atTop (𝓝 1) := by
  simpa only [volume_real_lorentzUnitBall_eq_prod_kappa] using
    tendsto_two_mul_prod_inv_kappa_rpow_inv hq

/-- Asymptotic equivalence (`~[atTop]`) for the volume radius
$\mathrm{vol}_n(\mathbb{B}_{q,1}^n)^{1/n}$ (`cor:volume` / `eq:asymptotics`). -/
theorem isEquivalent_vol_rpow_inv_lorentzUnitBall {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (fun n : ℕ ↦ (volume.real (lorentzUnitBall q 1 n)) ^ (n : ℝ)⁻¹) ~[atTop]
      (fun n : ℕ ↦ if q = ⊤ then 2 * (Real.log n)⁻¹
        else (2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q)) :=
  Asymptotics.isEquivalent_of_tendsto_one (tendsto_vol_rpow_inv_lorentzUnitBall hq)

private lemma tendsto_log_nat_add_one_div_log_nat :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (1 + (n : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Real.log_one, Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinv
  have h2 : Tendsto (fun n : ℕ ↦ 1 + Real.log (1 + (n : ℝ)⁻¹) / Real.log n) atTop (𝓝 1) := by
    have hinv_log : Tendsto (fun n : ℕ ↦ (Real.log n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add (h1.mul hinv_log)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hlog0 : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hadd : (n : ℝ) + 1 = (n : ℝ) * (1 + (n : ℝ)⁻¹) := by field_simp [hn0.ne']
  rw [hadd, Real.log_mul hn0.ne' (by positivity), add_div, div_self hlog0]

/-- Limit of the ratio between the volume normalization scale
$\mathrm{vol}_n(\mathbb{B}_{q,1}^n)^{-1/n}$ and `normScale q n`. -/
theorem tendsto_volNormalized_div_normScale_lorentzBall {q : ℝ≥0∞} (hq : 1 ≤ q) :
    Tendsto
      (fun n : ℕ ↦ (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) * (normScale q n)⁻¹)
      atTop (𝓝 (if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹))) := by
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [↓reduceIte]
    have hlim_top : Tendsto (fun n : ℕ ↦
        (volume.real (lorentzUnitBall ⊤ 1 n)) ^ (n : ℝ)⁻¹ / (2 * (Real.log n)⁻¹)) atTop (𝓝 1) := by
      simpa only [↓reduceIte] using tendsto_vol_rpow_inv_lorentzUnitBall (q := ⊤) le_top
    have hprod : Tendsto (fun n : ℕ ↦
        ((volume.real (lorentzUnitBall ⊤ 1 n)) ^ (n : ℝ)⁻¹ / (2 * (Real.log n)⁻¹)) *
          (2 * (Real.log ((n : ℝ) + 1) / Real.log n))) atTop (𝓝 (1 * (2 * 1))) :=
      hlim_top.mul
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_nat_add_one_div_log_nat)
    have hinv := hprod.inv₀ (by norm_num)
    rw [show (1 * (2 * 1) : ℝ)⁻¹ = 1 / 2 by norm_num] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have hlogn1 : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hvol : 0 < volume.real (lorentzUnitBall ⊤ 1 n) :=
      volume_real_lorentzUnitBall_pos one_ne_zero n
    rw [normScale_top, Real.rpow_neg hvol.le, ← mul_inv]
    congr 1
    field_simp [hlogn.ne', hlogn1.ne']
  · simp only [hqt, ↓reduceIte]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    have hlim_fin : Tendsto (fun n : ℕ ↦
        (volume.real (lorentzUnitBall q 1 n)) ^ (n : ℝ)⁻¹ /
          ((2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q))) atTop (𝓝 1) := by
      simpa only [hqt, ↓reduceIte] using tendsto_vol_rpow_inv_lorentzUnitBall hq
    have hprod : Tendsto (fun n : ℕ ↦
        ((volume.real (lorentzUnitBall q 1 n)) ^ (n : ℝ)⁻¹ /
          ((2 / q.toReal) * Real.exp q.toReal⁻¹ * (n : ℝ) ^ (-invExp q))) *
          ((2 / q.toReal) * Real.exp q.toReal⁻¹))
        atTop (𝓝 (1 * ((2 / q.toReal) * Real.exp q.toReal⁻¹))) :=
      hlim_fin.mul (tendsto_const_nhds (x := (2 / q.toReal) * Real.exp q.toReal⁻¹))
    have hne : (1 : ℝ) * ((2 / q.toReal) * Real.exp q.toReal⁻¹) ≠ 0 := by positivity
    have hinv := hprod.inv₀ hne
    rw [show (1 * ((2 / q.toReal) * Real.exp q.toReal⁻¹))⁻¹ =
        q.toReal / (2 * Real.exp q.toReal⁻¹) by field_simp [hq0.ne']] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hvol : 0 < volume.real (lorentzUnitBall q 1 n) :=
      volume_real_lorentzUnitBall_pos one_ne_zero n
    rw [normScale_of_ne_top hqt, Real.rpow_neg hvol.le, ← mul_inv]
    congr 1
    have hcancel : (n : ℝ) ^ (-invExp q) * (n : ℝ) ^ invExp q = 1 := by
      rw [← Real.rpow_add hn0, neg_add_cancel, Real.rpow_zero]
    field_simp [hq0.ne', (Real.rpow_pos_of_pos hn0 _).ne']
    exact hcancel.symm

/-! ### 2. Moment Evaluation and Weak LLN for $\|X^{(n)}\|_r$ (`pro:lln-norm`) -/

/-- Moment integral evaluation $\int_0^1 G_q(x)^r \, \mathrm{d}x$ for $1 < q \le \infty$ and
$1 < r < \infty$. -/
theorem integral_limitOrderCurve_rpow {q : ℝ≥0∞} (hq : 1 < q) {r : ℝ≥0∞} (hr : 1 < r)
    (hrt : r ≠ ⊤) :
    ∫ x in (0 : ℝ)..1, (limitOrderCurve q x) ^ r.toReal =
      (llnLimitNorm q r /
        (if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹))) ^ r.toReal := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr).ne' hrt
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [limitOrderCurve_top, llnLimitNorm_def, hrt, ↓reduceIte]
    have hdiv : ((1 / 2 : ℝ) * (1 / (r.toReal + 1)) ^ r.toReal⁻¹) / (1 / 2 : ℝ) =
        (1 / (r.toReal + 1)) ^ r.toReal⁻¹ := by ring
    rw [hdiv, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
    let F : ℝ → ℝ := fun x ↦ -((1 - x) ^ (r.toReal + 1)) / (r.toReal + 1)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x) ^ r.toReal) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
      have hpow := hlin.rpow_const (p := r.toReal + 1) (Or.inr (by linarith))
      refine ((hpow.neg).div_const (r.toReal + 1)).congr_deriv ?_
      rw [add_sub_cancel_right, neg_mul, one_mul, neg_mul, neg_neg,
        mul_div_cancel_left₀ _ (by positivity)]
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ r.toReal) volume 0 1 :=
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦
        Or.inr hrpos.le).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hval : F 1 - F 0 = 1 / (r.toReal + 1) := by
      simp [F, Real.zero_rpow (by positivity : r.toReal + 1 ≠ 0)]
      ring
    exact hval
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqpos : 0 < q.toReal := by linarith
    have hqsub : 0 < q.toReal - 1 := sub_pos.mpr hq1
    have hα : 0 < 1 - invExp q := sub_pos.mpr (invExp_lt_one hq)
    let a : ℝ := (1 - invExp q)⁻¹
    have ha_eq : a = q.toReal / (q.toReal - 1) := by
      dsimp only [a]
      rw [invExp_eq_inv_toReal q]
      field_simp [hqpos.ne', hqsub.ne']
    have hcongr : ∫ x in (0 : ℝ)..1, (limitOrderCurve q x) ^ r.toReal =
        ((q.toReal - 1)⁻¹) ^ r.toReal *
          ∫ x in (0 : ℝ)..1, (1 - x ^ (1 - invExp q)) ^ r.toReal := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hx1 : x ^ (1 - invExp q) ≤ 1 := Real.rpow_le_one hx.1 hx.2 hα.le
      rw [limitOrderCurve_of_ne_top hqt, Real.mul_rpow (inv_pos.mpr hqsub).le (sub_nonneg.mpr hx1)]
    have hbeta : ∫ x in (0 : ℝ)..1, (1 - x ^ (1 - invExp q)) ^ r.toReal =
        a * (Real.Gamma a * Real.Gamma (r.toReal + 1) / Real.Gamma (a + (r.toReal + 1))) := by
      have hb := TauCeti.integral_one_sub_rpow_rpow hα (by positivity : 0 < r.toReal + 1)
      simp only [add_sub_cancel_right] at hb
      rw [hb, ProbabilityTheory.beta, div_eq_mul_inv, mul_comm _ (1 - invExp q)⁻¹]
    rw [hcongr, hbeta, llnLimitNorm_def]
    simp only [hqt, hrt, ↓reduceIte]
    have hrhs_div :
        (((2 * Real.exp q.toReal⁻¹)⁻¹ * (q.toReal / (q.toReal - 1)) *
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
            Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹) /
          (q.toReal / (2 * Real.exp q.toReal⁻¹))) ^ r.toReal =
        ((q.toReal - 1)⁻¹) ^ r.toReal *
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
            Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) := by
      have hqsub_pos : 0 < (q.toReal - 1)⁻¹ := inv_pos.mpr hqsub
      have hgam_nn : 0 ≤ Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
          Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1)) := by positivity
      have hsimpl : ((2 * Real.exp q.toReal⁻¹)⁻¹ * (q.toReal / (q.toReal - 1)) *
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
            Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹) /
          (q.toReal / (2 * Real.exp q.toReal⁻¹)) =
          (q.toReal - 1)⁻¹ *
            (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q.toReal / (q.toReal - 1)) /
              Real.Gamma (r.toReal + 1 + q.toReal / (q.toReal - 1))) ^ r.toReal⁻¹ := by
        field_simp [hqpos.ne', hqsub.ne']
      rw [hsimpl, Real.mul_rpow hqsub_pos.le (Real.rpow_nonneg hgam_nn _),
        ← Real.rpow_mul hgam_nn, inv_mul_cancel₀ hrpos.ne', Real.rpow_one]
    rw [hrhs_div, ha_eq]
    have hgamma_rec : Real.Gamma (1 + q.toReal / (q.toReal - 1)) =
        (q.toReal / (q.toReal - 1)) * Real.Gamma (q.toReal / (q.toReal - 1)) := by
      rw [add_comm, Real.Gamma_add_one (by positivity)]
    rw [hgamma_rec]
    ring_nf

private lemma limitOrderCurve_mem_Icc {q : ℝ≥0∞} (hq : 1 < q) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    limitOrderCurve q x ∈ Set.Icc 0 (limitOrderCurve q 0) := by
  rw [limitOrderCurve_zero hq]
  by_cases hqt : q = ⊤
  · subst hqt
    simp only [limitOrderCurve_top, ↓reduceIte, Set.mem_Icc]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
    have hqsub : 0 < (q.toReal - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hq1)
    have hα : 0 ≤ 1 - invExp q := sub_nonneg.mpr (invExp_le_one hq.le)
    simp only [limitOrderCurve_of_ne_top hqt, hqt, ↓reduceIte, Set.mem_Icc]
    have hx_le : x ^ (1 - invExp q) ≤ 1 := Real.rpow_le_one hx.1 hx.2 hα
    exact ⟨mul_nonneg hqsub.le (sub_nonneg.mpr hx_le),
      mul_le_of_le_one_right hqsub.le (by linarith [Real.rpow_nonneg hx.1 (1 - invExp q)])⟩

private lemma limitOrderCurve_zero_nonneg {q : ℝ≥0∞} (hq : 1 < q) : 0 ≤ limitOrderCurve q 0 :=
  (limitOrderCurve_mem_Icc hq ⟨le_rfl, zero_le_one⟩).1

private lemma tendsto_riemannSum_limitOrderCurve_rpow {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r)
    (hrt : r ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, limitOrderCurve q ((i : ℝ) / n) ^ r.toReal)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, limitOrderCurve q x ^ r.toReal)) := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr).ne' hrt
  let f : ℝ → ℝ := fun x ↦ limitOrderCurve q x ^ r.toReal
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (continuousOn_limitOrderCurve hq).rpow_const fun _ _ ↦ Or.inr hrpos.le
  have hf_uc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hf_uc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_inv_lt : (n : ℝ)⁻¹ < δ := by
    calc (n : ℝ)⁻¹ = 1 / (n : ℝ) := (one_div _).symm
      _ ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn)
      _ < δ := hN
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / n
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, hn_pos.ne']
  have hint_sub : ∀ k < n, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hsub : Set.uIcc (a k) (a (k + 1)) ⊆ Set.Icc 0 1 := by
      have hle : a k ≤ a (k + 1) := by
        dsimp only [a]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
      rw [Set.uIcc_of_le hle]
      intro x hx
      refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
      dsimp only [a]
      rw [div_le_one hn_pos]
      exact_mod_cast Nat.succ_le_of_lt hk
    exact (hf_cont.mono hsub).intervalIntegrable
  have hint_eq : ∫ x in (0 : ℝ)..1, f x =
      ∑ k ∈ Finset.range n, ∫ x in a k..a (k + 1), f x := by
    rw [← ha0, ← han]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint_sub).symm
  have hsum_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, f ((i : ℝ) / n) =
      ∑ k ∈ Finset.range n, ∫ _ in a k..a (k + 1), f (a k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ f ((k : ℝ) / n)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : a (k + 1) - a k = (n : ℝ)⁻¹ := by
      dsimp only [a]; push_cast; field_simp [hn_pos.ne']; ring
    rw [hdiff]
  rw [Real.dist_eq, hsum_eq, hint_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range n,
      |(∫ _ in a k..a (k + 1), f (a k)) - ∫ x in a k..a (k + 1), f x| ≤
        (ε / 2) * (n : ℝ)⁻¹ := fun k hk ↦ by
    have hkn : k < n := Finset.mem_range.mp hk
    have hle : a k ≤ a (k + 1) := by
      dsimp only [a]; gcongr; exact Nat.cast_le.mpr (Nat.le_succ k)
    have hsub_int : (∫ _ in a k..a (k + 1), f (a k)) - ∫ x in a k..a (k + 1), f x =
        ∫ x in a k..a (k + 1), (f (a k) - f x) :=
      (intervalIntegral.integral_sub intervalIntegrable_const (hint_sub k hkn)).symm
    rw [hsub_int]
    have hbound : ∀ x ∈ Set.Icc (a k) (a (k + 1)), |f (a k) - f x| ≤ ε / 2 := fun x hx ↦ by
      have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨le_trans (by positivity) hx.1, hx.2.trans ?_⟩
        dsimp only [a]; rw [div_le_one hn_pos]; exact_mod_cast Nat.succ_le_of_lt hkn
      have hak01 : a k ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [a]; refine ⟨by positivity, ?_⟩
        rw [div_le_one hn_pos]; exact_mod_cast hkn.le
      have hdist : dist x (a k) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        calc x - a k ≤ a (k + 1) - a k := by linarith [hx.2]
          _ = (n : ℝ)⁻¹ := by dsimp only [a]; push_cast; field_simp [hn_pos.ne']; ring
          _ < δ := hn_inv_lt
      rw [← Real.dist_eq, dist_comm]
      exact (huc x hx01 (a k) hak01 hdist).le
    have h1 := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (intervalIntegrable_const.sub (hint_sub k hkn)) fun x hx ↦ (abs_le.mp (hbound x hx)).1
    have h2 := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const.sub (hint_sub k hkn)) intervalIntegrable_const
      fun x hx ↦ (abs_le.mp (hbound x hx)).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    have hdiff : a (k + 1) - a k = (n : ℝ)⁻¹ := by
      dsimp only [a]; push_cast; field_simp [hn_pos.ne']; ring
    rw [hdiff] at h1 h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsum_le : |∑ k ∈ Finset.range n,
        ((∫ _ in a k..a (k + 1), f (a k)) - ∫ x in a k..a (k + 1), f x)| ≤
      ∑ _k ∈ Finset.range n, (ε / 2) * (n : ℝ)⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  calc |∑ k ∈ Finset.range n, _|
      ≤ ∑ _k ∈ Finset.range n, (ε / 2) * (n : ℝ)⁻¹ := hsum_le
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm,
          mul_inv_cancel₀ hn_pos.ne', mul_one]
    _ < ε := half_lt_self hε

private lemma lorentzScaleFactor_pos {q : ℝ≥0∞} (hq : 1 < q) :
    0 < if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹) := by
  by_cases hqt : q = ⊤
  · simp [hqt]
  · simp only [hqt, ↓reduceIte]
    have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq).ne' hqt
    positivity

/-- Weak law of large numbers for $n^{-1/r} \|\widetilde{X}^{(n)}\|_r$ under the normalized
Lorentz uniform measure `normalizedLorentzUniformMeasure q 1 n`. -/
theorem tendsto_prob_rpow_neg_inv_lpNorm_normalizedLorentzBall
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (normalizedLorentzUniformMeasure q 1 n).real
      {x | ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x -
        llnLimitNorm q r /
          (if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹))|})
      atTop (𝓝 0) := by
  let c : ℝ := if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹)
  have hc_pos : 0 < c := lorentzScaleFactor_pos hq
  by_cases hrt : r = ⊤
  · subst hrt
    have hL : llnLimitNorm q ⊤ /
        (if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹)) =
        limitOrderCurve q 0 := by
      by_cases hqt : q = ⊤
      · subst hqt; simp [llnLimitNorm_def, limitOrderCurve_top]
      · have hq1 : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hqt hq
        have hq0 : q.toReal ≠ 0 := (by linarith : 0 < q.toReal).ne'
        have hqsub : q.toReal - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
        simp only [llnLimitNorm_def, limitOrderCurve_zero hq, hqt, ↓reduceIte]
        field_simp [hq0, hqsub]
    rw [hL]
    simpa [invExp_top, lpNorm_top] using
      tendsto_prob_const_le_abs_lInfNorm_sub_limitOrderCurve_zero hq hε
  · have hrpos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr).ne' hrt
    let L : ℝ := llnLimitNorm q r / c
    have hL_pos : 0 < L := div_pos (llnLimitNorm_pos hq hr) hc_pos
    let I : ℝ := ∫ x in (0 : ℝ)..1, limitOrderCurve q x ^ r.toReal
    have hI_eq : I = L ^ r.toReal := integral_limitOrderCurve_rpow hq hr hrt
    have hI_pos : 0 < I := hI_eq.symm ▸ Real.rpow_pos_of_pos hL_pos _
    have hI_pow : I ^ r.toReal⁻¹ = L := by
      rw [hI_eq, ← Real.rpow_mul hL_pos.le, mul_inv_cancel₀ hrpos.ne', Real.rpow_one]
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ r.toReal⁻¹) I :=
      Real.continuousAt_rpow_const I r.toReal⁻¹ (Or.inl hI_pos.ne')
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨a, _, ha_top, ha_zero, ha_le⟩ :=
      exists_seq_tendsto_atTop_mul_approxErrorScale_tendsto_zero hq
    let B : ℝ := limitOrderCurve q 0 + 1
    have hp_uc : UniformContinuousOn (fun t : ℝ ↦ t ^ r.toReal) (Set.Icc 0 B) :=
      isCompact_Icc.uniformContinuousOn_of_continuous
        (continuous_id.rpow_const fun _ ↦ Or.inr hrpos.le).continuousOn
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hp_uc (η / 3) (by positivity)
    have hR := tendsto_riemannSum_limitOrderCurve_rpow hq hr hrt
    have hev_R := hR.eventually (Metric.ball_mem_nhds I (by positivity : 0 < η / 3))
    have hev_a := ha_zero.eventually (Iio_mem_nhds hδ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_prob_sup_abs_rearr_sub_limitOrderCurve hq ha_top)
    filter_upwards [eventually_ge_atTop 1, hev_R, hev_a] with n hn hRn haδ
    have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
      isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine measureReal_mono fun x hx ↦ ?_
    change ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - L| at hx
    let S : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, nonIncreasingAbsRearr x i ^ r.toReal
    let R : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, limitOrderCurve q ((i : ℝ) / n) ^ r.toReal
    have hS_pow : S ^ r.toReal⁻¹ = (n : ℝ) ^ (-invExp r) * lpNorm r x := by
      dsimp only [S]
      rw [Real.mul_rpow (inv_nonneg.mpr (Nat.cast_nonneg n))
          (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (nonIncreasingAbsRearr_nonneg x i) _),
        Real.inv_rpow (Nat.cast_nonneg n), ← Real.rpow_neg (Nat.cast_nonneg n),
        ← invExp_eq_inv_toReal r, lpNorm_eq_sum_nonIncreasingAbsRearr hrt]
    have hS_ge : η ≤ |S - I| := by
      by_contra hlt
      rw [not_le] at hlt
      have hdist := hη_ball (by simpa [Real.dist_eq] using hlt)
      rw [Real.dist_eq, hI_pow, hS_pow] at hdist
      linarith
    by_contra hnot
    rw [Set.mem_ofPred_eq, not_le] at hnot
    have hle_sup : ∀ i : Fin n,
        |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)| ≤
          ⨆ j : Fin n, |nonIncreasingAbsRearr x j - limitOrderCurve q ((j : ℝ) / n)| := fun i ↦
      le_ciSup (f := fun j : Fin n ↦
        |nonIncreasingAbsRearr x j - limitOrderCurve q ((j : ℝ) / n)|)
        (Set.Finite.bddAbove (Set.finite_range _)) i
    have hcoord : ∀ i : Fin n,
        |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)| < δ := fun i ↦
      ((hle_sup i).trans_lt hnot).trans haδ
    have hterm : ∀ i : Fin n,
        |nonIncreasingAbsRearr x i ^ r.toReal -
          limitOrderCurve q ((i : ℝ) / n) ^ r.toReal| < η / 3 := fun i ↦ by
      have hi01 : (i : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast i.isLt.le)⟩
      have hv_mem := limitOrderCurve_mem_Icc hq hi01
      have hv_B : limitOrderCurve q ((i : ℝ) / n) ∈ Set.Icc 0 B :=
        ⟨hv_mem.1, hv_mem.2.trans (by dsimp only [B]; linarith)⟩
      have hu_lt : |nonIncreasingAbsRearr x i - limitOrderCurve q ((i : ℝ) / n)| <
          a n * approxErrorScale q n :=
        (hle_sup i).trans_lt hnot
      have hu_B : nonIncreasingAbsRearr x i ∈ Set.Icc 0 B := by
        refine ⟨nonIncreasingAbsRearr_nonneg x i, ?_⟩
        have habs := (abs_lt.mp hu_lt).2
        have ha_1 := ha_le n
        dsimp only [B]; linarith [hv_mem.2]
      rw [← Real.dist_eq]
      exact hδ_uc _ hu_B _ hv_B (by simpa [Real.dist_eq] using hcoord i)
    have hSR : |S - R| < η / 3 := by
      dsimp only [S, R]
      rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
        ← Finset.sum_sub_distrib]
      have hsum_abs :
          |∑ i : Fin n,
            (nonIncreasingAbsRearr x i ^ r.toReal - limitOrderCurve q ((i : ℝ) / n) ^ r.toReal)| <
          (n : ℝ) * (η / 3) := by
        have hlt_sum :
            ∑ i : Fin n, |nonIncreasingAbsRearr x i ^ r.toReal -
              limitOrderCurve q ((i : ℝ) / n) ^ r.toReal| <
            ∑ _i : Fin n, (η / 3) :=
          Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i _ ↦ hterm i)
        calc |∑ i : Fin n, _|
            ≤ ∑ i : Fin n, |nonIncreasingAbsRearr x i ^ r.toReal -
                limitOrderCurve q ((i : ℝ) / n) ^ r.toReal| := Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _i : Fin n, (η / 3) := hlt_sum
          _ = (n : ℝ) * (η / 3) := by simp
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
          < (n : ℝ)⁻¹ * ((n : ℝ) * (η / 3)) :=
            mul_lt_mul_of_pos_left hsum_abs (inv_pos.mpr hn_pos)
        _ = η / 3 := by rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
    have hRI : |R - I| < η / 3 := by simpa [R, Real.dist_eq] using hRn
    have hSI : |S - I| < η := by
      calc |S - I| ≤ |S - R| + |R - I| := abs_sub_le _ R _
        _ < η / 3 + η / 3 := add_lt_add hSR hRI
        _ < η := by linarith
    linarith

private lemma volNormalizedLorentzUniformMeasure_eq_map_smul_normalized
    {q : ℝ≥0∞} {n : ℕ} (hn : 1 ≤ n) :
    volNormalizedLorentzUniformMeasure q n =
      (normalizedLorentzUniformMeasure q 1 n).map
        (fun x ↦ ((volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) *
          (normScale q n)⁻¹) • x) := by
  let c : ℝ := (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) * (normScale q n)⁻¹
  have hcomp : (fun x : EuclideanSpace ℝ (Fin n) ↦
        (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) • x) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ c • y) ∘ (fun x ↦ normScale q n • x) := by
    ext x i
    dsimp only [Function.comp_apply, c]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_assoc ((volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹)),
      inv_mul_cancel₀ (normScale_pos hn).ne', mul_one]
  rw [volNormalizedLorentzUniformMeasure_eq_map_smul n,
    normalizedLorentzUniformMeasure_eq_map_smul hn,
    Measure.map_map (continuous_const_smul c).measurable
      (continuous_const_smul (normScale q n)).measurable,
    ← hcomp]

/-- Weak law of large numbers for $n^{-1/r} \|X^{(n)}\|_r$ under the canonical volume-normalized
Lorentz uniform measure `volNormalizedLorentzUniformMeasure q n` (`pro:lln-norm`). -/
theorem tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzUniformMeasure
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (volNormalizedLorentzUniformMeasure q n).real
      {x | ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r|})
      atTop (𝓝 0) := by
  let c : ℝ := if q = ⊤ then (1 / 2 : ℝ) else q.toReal / (2 * Real.exp q.toReal⁻¹)
  have hc_pos : 0 < c := lorentzScaleFactor_pos hq
  let L : ℝ := llnLimitNorm q r / c
  have hL_pos : 0 < L := div_pos (llnLimitNorm_pos hq hr) hc_pos
  have hcL : c * L = llnLimitNorm q r := by
    dsimp only [L]; rw [mul_div_cancel₀ _ hc_pos.ne']
  let δ : ℝ := ε / (4 * c)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hα := tendsto_volNormalized_div_normScale_lorentzBall hq.le
  have hev_α1 := hα.eventually (Metric.ball_mem_nhds c hc_pos)
  have hev_α2 := hα.eventually (Metric.ball_mem_nhds c (div_pos (half_pos hε) hL_pos))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_rpow_neg_inv_lpNorm_normalizedLorentzBall hq hr hδ_pos)
  filter_upwards [eventually_ge_atTop 1, hev_α1, hev_α2] with n hn hα1 hα2
  have _ : IsProbabilityMeasure (normalizedLorentzUniformMeasure q 1 n) :=
    isProbabilityMeasure_normalizedLorentzUniformMeasure one_ne_zero hn
  let α : ℝ := (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹) * (normScale q n)⁻¹
  have hα_pos : 0 < α :=
    mul_pos (Real.rpow_pos_of_pos (volume_real_lorentzUnitBall_pos one_ne_zero n) _)
      (inv_pos.mpr (normScale_pos hn))
  have hα_le : α ≤ 2 * c := by
    have := (abs_lt.mp (by simpa [Real.dist_eq] using hα1 : |α - c| < c)).2
    linarith
  have hαL_le : |α - c| * L ≤ ε / 2 := by
    have hlt := (by simpa [Real.dist_eq] using hα2 : |α - c| < (ε / 2) / L)
    exact (mul_le_mul_of_nonneg_right hlt.le hL_pos.le).trans_eq (div_mul_cancel₀ _ hL_pos.ne')
  have hS_meas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin n) |
        ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r|} :=
    IsClosed.measurableSet (isClosed_le continuous_const
      (continuous_abs.comp ((continuous_const.mul (continuous_lpNorm r)).sub continuous_const)))
  rw [volNormalizedLorentzUniformMeasure_eq_map_smul_normalized hn, Measure.real,
    Measure.map_apply (continuous_const_smul α).measurable hS_meas, ← Measure.real]
  refine measureReal_mono fun y hy ↦ ?_
  change ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r (α • y) - llnLimitNorm q r| at hy
  have hnorm_smul : lpNorm r (α • y) = α * lpNorm r y := by
    rw [lpNorm_smul (zero_lt_one.trans hr).ne', abs_of_pos hα_pos]
  let Z : ℝ := (n : ℝ) ^ (-invExp r) * lpNorm r y
  have htri : |α * Z - c * L| ≤ α * |Z - L| + |α - c| * L := by
    calc |α * Z - c * L| = |α * (Z - L) + (α - c) * L| := by ring_nf
      _ ≤ |α * (Z - L)| + |(α - c) * L| := abs_add_le _ _
      _ = α * |Z - L| + |α - c| * L := by
          rw [abs_mul, abs_of_pos hα_pos, abs_mul, abs_of_pos hL_pos]
  rw [hnorm_smul, ← hcL, show (n : ℝ) ^ (-invExp r) * (α * lpNorm r y) = α * Z by
    dsimp only [Z]; ring] at hy
  have h1 : ε / 2 ≤ 2 * c * |Z - L| := by
    have hle : α * |Z - L| ≤ (2 * c) * |Z - L| := mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
    linarith
  change δ ≤ |Z - L|
  dsimp only [δ]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Weak law of large numbers for $n^{-1/r} \|X^{(n)}\|_r$ on arbitrary measure spaces
(`pro:lln-norm`). -/
theorem tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzBall
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r)
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (volNormalizedLorentzUniformMeasure q n) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real
      {ω | ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r (X n ω) - llnLimitNorm q r|})
      atTop (𝓝 0) := by
  refine (tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzUniformMeasure hq hr hε).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r|}
  have hS_meas : MeasurableSet S :=
    IsClosed.measurableSet (isClosed_le continuous_const
      (continuous_abs.comp ((continuous_const.mul (continuous_lpNorm r)).sub continuous_const)))
  rw [Measure.real, Measure.real, ← (hX n hn).map_eq,
    Measure.map_apply_of_aemeasurable (hX n hn).aemeasurable hS_meas]
  rfl

/-- Convergence in measure (`TendstoInMeasure`) form of `pro:lln-norm` on a single probability
space. -/
theorem tendstoInMeasure_rpow_neg_inv_lpNorm_volNormalizedLorentzBall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r)
    {X : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ n ≥ 1, HasLaw (X n) (volNormalizedLorentzUniformMeasure q n) P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ) ^ (-invExp r) * lpNorm r (X n ω)) atTop
      (fun _ ↦ llnLimitNorm q r) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  simpa only [Real.dist_eq] using
    tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzBall hq hr hX hε

/-! ### 3. Volume Radius Asymptotics of $\ell_r^n$ Unit Balls (`eq:dirichlet`) -/

/-- Exact Dirichlet formula for the volume radius
$\mathrm{vol}_n(\mathbb{B}_r^n)^{1/n} = 2\Gamma(1+1/r)/\Gamma(1+n/r)^{1/n}$ for $1 \le r < \infty$
and $n \ge 1$ (`eq:dirichlet`). -/
theorem volume_real_lpUnitBall_rpow_inv_eq {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤)
    {n : ℕ} (hn : 1 ≤ n) :
    (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹ =
      2 * Real.Gamma (1 + r.toReal⁻¹) / (Real.Gamma (1 + n / r.toReal)) ^ (n : ℝ)⁻¹ := by
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgam2 : 0 < Real.Gamma (n / r.toReal + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hvol_real : volume.real (lpUnitBall r n) =
      (2 * Real.Gamma (1 / r.toReal + 1)) ^ n / Real.Gamma (n / r.toReal + 1) := by
    rw [Measure.real, volume_lpUnitBall_eq hr hn, ite_eq_right hrt,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hvol_real, Real.div_rpow (by positivity) hgam2.le,
    ← Real.rpow_natCast (2 * Real.Gamma (1 / r.toReal + 1)) n,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one, one_div,
    add_comm r.toReal⁻¹ 1, add_comm ((n : ℝ) / r.toReal) 1]

private lemma tendsto_floor_div_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ ⌊(n : ℝ) / p⌋₊) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨⌈p * K⌉₊ + 1, fun n hn ↦ ?_⟩
  have hle : p * K ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈p * K⌉₊ ≤ n))
  exact Nat.le_floor ((le_div_iff₀ hp).mpr (by linarith))

private lemma tendsto_floor_div_natCast {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) / p⌋₊ : ℝ) / n) atTop (𝓝 p⁻¹) := by
  have hlow : Tendsto (fun n : ℕ ↦ p⁻¹ - (n : ℝ)⁻¹) atTop (𝓝 p⁻¹) := by
    simpa using (tendsto_const_nhds (x := p⁻¹)).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) / p - 1 < (⌊(n : ℝ) / p⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) / p)]
    have hdiv := div_le_div_of_nonneg_right hlt.le hn_pos.le
    have heq : ((n : ℝ) / p - 1) / n = p⁻¹ - (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne', hp.ne']
    linarith [hdiv, heq]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hle : (⌊(n : ℝ) / p⌋₊ : ℝ) ≤ (n : ℝ) / p := Nat.floor_le (by positivity)
    have hdiv := div_le_div_of_nonneg_right hle hn_pos.le
    have heq : ((n : ℝ) / p) / n = p⁻¹ := by field_simp [hn_pos.ne', hp.ne']
    linarith [hdiv, heq]

private lemma tendsto_natCast_rpow_inv_factorial_floor {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p⁻¹ / ((⌊(n : ℝ) / p⌋₊).factorial : ℝ) ^ (n : ℝ)⁻¹)
      atTop (𝓝 ((Real.exp 1 * p) ^ p⁻¹)) := by
  have hp_pos : 0 < p := by linarith
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / p⌋₊
  have hm_top : Tendsto m atTop atTop := tendsto_floor_div_atTop hp_pos
  have hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / n) atTop (𝓝 p⁻¹) :=
    tendsto_floor_div_natCast hp_pos
  have h1 : Tendsto (fun n : ℕ ↦ (Stirling.stirlingSeq (m n)) ^ (-(n : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have hst := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm_top
    have hexp : Tendsto (fun n : ℕ ↦ -(n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).neg
    have hpow := hst.rpow hexp (Or.inl (Real.sqrt_pos.mpr Real.pi_pos).ne')
    simpa [Real.rpow_zero] using hpow
  have h2 : Tendsto (fun n : ℕ ↦ (√(2 * (m n : ℝ))) ^ (-(n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ (-(n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (n : ℝ)))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop).inv₀ one_ne_zero
      have h2pow : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have := (tendsto_const_nhds (x := (2 : ℝ))).rpow
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).neg
          (Or.inl two_ne_zero)
        simpa using this
      have hmul := h2pow.mul hdiv
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.mul_rpow zero_le_two hn_pos.le, Real.rpow_neg hn_pos.le, one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n hn hm1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_le : (m n : ℝ) ≤ n :=
        (Nat.floor_le (by positivity)).trans (div_le_self hn_pos.le hp)
      have hsqrt_le : √(2 * (m n : ℝ)) ≤ 2 * (n : ℝ) := by
        calc √(2 * (m n : ℝ)) ≤ √(2 * (n : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          _ ≤ 2 * (n : ℝ) := by
              rw [Real.sqrt_le_left (by positivity)]
              nlinarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      exact Real.rpow_le_rpow_of_nonpos
        (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * m n)))
        hsqrt_le (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
    · filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n _ hm1
      have hm_ge1 : (1 : ℝ) ≤ √(2 * (m n : ℝ)) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ 2 * m n))
      exact Real.rpow_le_one_of_one_le_of_nonpos hm_ge1
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p⁻¹ - (m n : ℝ) / n)) atTop (𝓝 1) := by
    have htop := tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_le : (m n : ℝ) ≤ (n : ℝ) / p := Nat.floor_le (by positivity)
      have hexp : 0 ≤ p⁻¹ - (m n : ℝ) / n := by
        have hdiv := div_le_div_of_nonneg_right hm_le hn_pos.le
        have heq : ((n : ℝ) / p) / n = p⁻¹ := by field_simp [hn_pos.ne', hp_pos.ne']
        linarith [hdiv, heq]
      exact Real.one_le_rpow (by exact_mod_cast hn) hexp
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlt : (n : ℝ) / p - 1 ≤ (m n : ℝ) := by
        linarith [Nat.lt_floor_add_one ((n : ℝ) / p)]
      have hexp : p⁻¹ - (m n : ℝ) / n ≤ 1 / (n : ℝ) := by
        have hdiv := div_le_div_of_nonneg_right hlt hn_pos.le
        have heq : ((n : ℝ) / p - 1) / n = p⁻¹ - 1 / (n : ℝ) := by
          field_simp [hn_pos.ne', hp_pos.ne']
        linarith [hdiv, heq]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp
  have h4 : Tendsto (fun n : ℕ ↦ (Real.exp 1 * ((n : ℝ) / m n)) ^ ((m n : ℝ) / n))
      atTop (𝓝 ((Real.exp 1 * p) ^ p⁻¹)) := by
    have hbase : Tendsto (fun n : ℕ ↦ Real.exp 1 * ((n : ℝ) / m n))
        atTop (𝓝 (Real.exp 1 * p)) := by
      have hinv := hm_ratio.inv₀ (inv_ne_zero hp_pos.ne')
      rw [inv_inv] at hinv
      exact tendsto_const_nhds.mul (hinv.congr fun n ↦ by simp)
    exact hbase.rpow hm_ratio (Or.inl (by positivity))
  have hprod := ((h1.mul h2).mul h3).mul h4
  rw [one_mul, one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hm_top.eventually_ge_atTop 1] with n hn hm1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(2 * (m n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hst_pos : 0 < Stirling.stirlingSeq (m n) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m n ≠ 0)
    rw [hk]; exact Stirling.stirlingSeq'_pos k
  have hfac_eq : ((m n).factorial : ℝ) =
      Stirling.stirlingSeq (m n) * √(2 * (m n : ℝ)) * ((m n : ℝ) / Real.exp 1) ^ (m n) := by
    rw [Stirling.stirlingSeq, mul_assoc, div_mul_cancel₀]
    positivity
  have hfac_pow : ((m n).factorial : ℝ) ^ (n : ℝ)⁻¹ =
      (Stirling.stirlingSeq (m n)) ^ (n : ℝ)⁻¹ * (√(2 * (m n : ℝ))) ^ (n : ℝ)⁻¹ *
        ((m n : ℝ) / Real.exp 1) ^ ((m n : ℝ) / n) := by
    rw [hfac_eq, Real.mul_rpow (mul_nonneg hst_pos.le hsqrt_pos.le) (by positivity),
      Real.mul_rpow hst_pos.le hsqrt_pos.le,
      ← Real.rpow_natCast ((m n : ℝ) / Real.exp 1) (m n),
      ← Real.rpow_mul (by positivity), ← div_eq_mul_inv]
  have hsplit : ((m n : ℝ) / Real.exp 1) ^ ((m n : ℝ) / n) =
      (n : ℝ) ^ ((m n : ℝ) / n) * ((m n : ℝ) / ((n : ℝ) * Real.exp 1)) ^ ((m n : ℝ) / n) := by
    have hbase : (m n : ℝ) / Real.exp 1 = (n : ℝ) * ((m n : ℝ) / ((n : ℝ) * Real.exp 1)) := by
      field_simp [hn_pos.ne']
    rw [hbase, Real.mul_rpow hn_pos.le (by positivity)]
  rw [hfac_pow, hsplit]
  have h1' : (Stirling.stirlingSeq (m n)) ^ (-(n : ℝ)⁻¹) =
      ((Stirling.stirlingSeq (m n)) ^ (n : ℝ)⁻¹)⁻¹ :=
    Real.rpow_neg hst_pos.le _
  have h2' : (√(2 * (m n : ℝ))) ^ (-(n : ℝ)⁻¹) =
      ((√(2 * (m n : ℝ))) ^ (n : ℝ)⁻¹)⁻¹ :=
    Real.rpow_neg hsqrt_pos.le _
  have h3' : (n : ℝ) ^ (p⁻¹ - (m n : ℝ) / n) = (n : ℝ) ^ p⁻¹ / (n : ℝ) ^ ((m n : ℝ) / n) :=
    Real.rpow_sub hn_pos _ _
  have h4' : (Real.exp 1 * ((n : ℝ) / m n)) ^ ((m n : ℝ) / n) =
      (((m n : ℝ) / ((n : ℝ) * Real.exp 1)) ^ ((m n : ℝ) / n))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div, mul_div_assoc',
      mul_comm (Real.exp 1) (n : ℝ)]
  rw [h1', h2', h3', h4']
  field_simp

private lemma tendsto_natCast_rpow_inv_Gamma_div {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p⁻¹ / (Real.Gamma (1 + (n : ℝ) / p)) ^ (n : ℝ)⁻¹)
      atTop (𝓝 ((Real.exp 1 * p) ^ p⁻¹)) := by
  let m : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) / p⌋₊
  have hmain := tendsto_natCast_rpow_inv_factorial_floor hp
  have hlow_pre : Tendsto (fun n : ℕ ↦ ((m n : ℝ) + 1) ^ (-(n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hupper : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ)) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).rpow
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop) (Or.inl two_ne_zero)
      have hn1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) :=
        tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
      have hmul := h2.mul hn1
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg n), one_div]
    have hinv_upper : Tendsto (fun n : ℕ ↦ ((2 * (n : ℝ)) ^ (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
      simpa using hupper.inv₀ one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_upper tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hm_le : (m n : ℝ) + 1 ≤ 2 * (n : ℝ) := by
        have h1 : (m n : ℝ) ≤ (n : ℝ) / p := Nat.floor_le (by positivity)
        have h2 : (n : ℝ) / p ≤ n := div_le_self hn_pos.le hp
        linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) (n : ℝ)⁻¹)
        (Real.rpow_le_rpow (by positivity) hm_le (inv_nonneg.mpr (Nat.cast_nonneg n)))
    · filter_upwards [eventually_ge_atTop 1] with n _
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) (m n)])
        (neg_nonpos.mpr (inv_nonneg.mpr (Nat.cast_nonneg n)))
  have hup_pre : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (-(n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).rpow
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).neg
      (Or.inl (by norm_num))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlow_pre.mul hmain) (by simpa using hup_pre.mul hmain) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let x : ℝ := (m n : ℝ) + 1
    let s : ℝ := (n : ℝ) / p - m n
    have hx_pos : 0 < x := by positivity
    have hx_ge1 : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α := ℝ) (m n)]
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le (by positivity)),
        by dsimp only [s]; linarith [Nat.lt_floor_add_one ((n : ℝ) / p)]⟩
    have hxs_eq : x + s = 1 + (n : ℝ) / p := by dsimp only [x, s]; ring
    have hGx : Real.Gamma x = ((m n).factorial : ℝ) := by
      dsimp only [x]; rw [add_comm, show 1 + (m n : ℝ) = (m n : ℝ) + 1 by ring,
        Real.Gamma_nat_eq_factorial]
    have hGxs_pos : 0 < Real.Gamma (1 + (n : ℝ) / p) := Real.Gamma_pos_of_pos (by positivity)
  · have hw := Real.Gamma_add_div_Gamma_le_rpow hx_pos hs_mem
    rw [hxs_eq, hGx, div_le_iff₀ (by positivity)] at hw
    have hxs_le : Real.Gamma (1 + (n : ℝ) / p) ≤ x * ((m n).factorial : ℝ) :=
      hw.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hx_ge1 hs_mem.2 |>.trans_eq (Real.rpow_one x))
        (by positivity))
    have hrpow_le : (Real.Gamma (1 + (n : ℝ) / p)) ^ (n : ℝ)⁻¹ ≤
        x ^ (n : ℝ)⁻¹ * ((m n).factorial : ℝ) ^ (n : ℝ)⁻¹ :=
      (Real.rpow_le_rpow hGxs_pos.le hxs_le (by positivity)).trans_eq
        (Real.mul_rpow hx_pos.le (by positivity))
    have hinv_le := inv_anti₀ (Real.rpow_pos_of_pos hGxs_pos _) hrpow_le
    have hx_pow : (x ^ (n : ℝ)⁻¹)⁻¹ = x ^ (-(n : ℝ)⁻¹) := (Real.rpow_neg hx_pos.le _).symm
    rw [mul_inv, hx_pow] at hinv_le
    have := mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hn_pos.le p⁻¹)
    simpa [x, m, div_eq_mul_inv, mul_assoc, mul_left_comm] using this
  · have hw := Real.mul_rpow_le_Gamma_add_div_Gamma hx_pos hs_mem
    have hden_le : x + s ≤ x + 1 := by linarith [hs_mem.2]
    have hpow_ge : (x + 1) ^ (-1 : ℝ) ≤ (x + s) ^ (s - 1) := by
      calc (x + 1) ^ (-1 : ℝ) ≤ (x + 1) ^ (s - 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hs_mem.1])
        _ ≤ (x + s) ^ (s - 1) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [hs_mem.1]) hden_le (by linarith [hs_mem.2])
    have hx_half : (1 / 2 : ℝ) ≤ x * (x + 1) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    rw [hGx, le_div_iff₀ (by positivity)] at hw
    have hlow_G : (1 / 2 : ℝ) * ((m n).factorial : ℝ) ≤ Real.Gamma (1 + (n : ℝ) / p) := by
      rw [← hxs_eq]
      exact (mul_le_mul_of_nonneg_right
        (hx_half.trans (mul_le_mul_of_nonneg_left hpow_ge hx_pos.le)) (by positivity)).trans hw
    have hrpow_le : (1 / 2 : ℝ) ^ (n : ℝ)⁻¹ * ((m n).factorial : ℝ) ^ (n : ℝ)⁻¹ ≤
        (Real.Gamma (1 + (n : ℝ) / p)) ^ (n : ℝ)⁻¹ :=
      (Real.mul_rpow (by norm_num) (by positivity)).symm.le.trans
        (Real.rpow_le_rpow (by positivity) hlow_G (by positivity))
    have hinv_le := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos (by norm_num) (n : ℝ)⁻¹)
      (Real.rpow_pos_of_pos (by positivity) (n : ℝ)⁻¹)) hrpow_le
    have hhalf_pow : ((1 / 2 : ℝ) ^ (n : ℝ)⁻¹)⁻¹ = (1 / 2 : ℝ) ^ (-(n : ℝ)⁻¹) :=
      (Real.rpow_neg (by norm_num) _).symm
    rw [mul_inv, hhalf_pow, one_div] at hinv_le
    have := mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hn_pos.le p⁻¹)
    simpa [m, div_eq_mul_inv, mul_assoc, mul_left_comm] using this

/-- Asymptotics of $n^{1/r} \mathrm{vol}_n(\mathbb{B}_r^n)^{1/n}$ for $1 \le r < \infty$
(`eq:dirichlet`). -/
theorem tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r.toReal⁻¹ * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)
      atTop (𝓝 (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹)) := by
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  have hlim := (tendsto_const_nhds (x := 2 * Real.Gamma (1 + r.toReal⁻¹))).mul
    (tendsto_natCast_rpow_inv_Gamma_div hr1)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [volume_real_lpUnitBall_rpow_inv_eq hr hrt hn]
  ring

/-- Exact asymptotic ratio for the volume radius $\mathrm{vol}_n(\mathbb{B}_r^n)^{1/n}$
(`eq:dirichlet`). -/
theorem tendsto_vol_rpow_inv_lpUnitBall {r : ℝ≥0∞} (hr : 1 ≤ r) (hrt : r ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹ /
        (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹ *
          (n : ℝ) ^ (-r.toReal⁻¹)))
      atTop (𝓝 1) := by
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
  let c : ℝ := 2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹
  have hc_pos : 0 < c := by positivity
  have hdiv : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ r.toReal⁻¹ * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹) / c) atTop (𝓝 1) := by
    simpa [c, div_self hc_pos.ne'] using
      (tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall hr hrt).div_const c
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only [c]
  rw [Real.rpow_neg hn_pos.le]
  have hrpow_ne : (n : ℝ) ^ r.toReal⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [hc_pos.ne', hrpow_ne]

/-- Unified reciprocal volume-radius limit $(n^{1/r} \mathrm{vol}_n(\mathbb{B}_r^n)^{1/n})^{-1}$
for $1 \le r \le \infty$ (`eq:dirichlet`). -/
theorem tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall_inv {r : ℝ≥0∞} (hr : 1 ≤ r) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)⁻¹)
      atTop (𝓝 (if r = ⊤ then (1 / 2 : ℝ)
        else (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹)⁻¹)) := by
  by_cases hrt : r = ⊤
  · subst hrt
    simp only [↓reduceIte, invExp_top, Real.rpow_zero, one_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hvol : volume.real (lpUnitBall ⊤ n) = (2 : ℝ) ^ n := by
      rw [Measure.real, volume_lpUnitBall_eq (r := ⊤) le_top hn, ite_eq_left rfl]
      norm_cast
    rw [hvol, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    norm_num
  · simp only [hrt, ↓reduceIte]
    have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrt hr
    have hne : 2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹ ≠ 0 := by
      positivity
    simpa only [invExp_eq_inv_toReal r] using
      (tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall hr hrt).inv₀ hne

/-! ### 4. Intersection Threshold Corollary (`pro:intersect`) -/

/-- The volume-normalized Lorentz ball $\mathbb{D}_{q,1}^n$ has unit Lebesgue volume for all
$n \ge 1$. -/
theorem volume_real_volNormalizedLorentzBall (q : ℝ≥0∞) {n : ℕ} (hn : 1 ≤ n) :
    volume.real (volNormalizedLorentzBall q n) = 1 := by
  have hvol_pos : 0 < volume.real (lorentzUnitBall q 1 n) :=
    volume_real_lorentzUnitBall_pos one_ne_zero n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hvol_pos _
  have hsmul : volume (c • lorentzUnitBall q 1 n) =
      ENNReal.ofReal (c ^ n) * volume (lorentzUnitBall q 1 n) := by
    simp [abs_of_pos hc_pos, ENNReal.ofReal_pow hc_pos.le]
  have hcn : c ^ n = (volume.real (lorentzUnitBall q 1 n))⁻¹ := by
    dsimp only [c]
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hvol_pos.le, neg_mul,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
  have hball : volNormalizedLorentzBall q n = c • lorentzUnitBall q 1 n := rfl
  rw [hball, Measure.real, hsmul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc_pos.le n), hcn, ← Measure.real,
    inv_mul_cancel₀ hvol_pos.ne']

/-- Exact probabilistic expression for the intersection volume
$\mathrm{vol}_n(\mathbb{D}_{q,1}^n \cap t\mathbb{D}_r^n)$ when $t > 0$, $r \ne 0$, and $n \ge 1$.
-/
theorem volume_real_volNormalizedLorentzBall_inter_smul_lp_eq
    {q r : ℝ≥0∞} (hr0 : r ≠ 0) {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    volume.real (volNormalizedLorentzBall q n ∩ t • volNormalizedLpBall r n) =
      (volNormalizedLorentzUniformMeasure q n).real
        {x | (n : ℝ) ^ (-invExp r) * lpNorm r x ≤
          t / ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)} := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv_pos : 0 < (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹ :=
    Real.rpow_pos_of_pos (volume_real_lpUnitBall_pos hr0 n) _
  let v : ℝ := (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹
  have hset : t • volNormalizedLpBall r n =
      {x : EuclideanSpace ℝ (Fin n) | (n : ℝ) ^ (-invExp r) * lpNorm r x ≤
        t / ((n : ℝ) ^ invExp r * v)} := by
    ext x
    have hρ_pos : 0 < t * v⁻¹ := mul_pos ht (inv_pos.mpr hv_pos)
    have hsmul_eq : t • volNormalizedLpBall r n = (t * v⁻¹) • lpUnitBall r n := by
      have hlp : volNormalizedLpBall r n =
          (volume.real (lpUnitBall r n)) ^ (-(n : ℝ)⁻¹) • lpUnitBall r n := rfl
      rw [hlp, smul_smul, Real.rpow_neg (volume_real_lpUnitBall_pos hr0 n).le]
    rw [hsmul_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hρ_pos.ne', mem_lpUnitBall_iff,
      lpNorm_smul hr0, abs_of_pos (inv_pos.mpr hρ_pos), inv_mul_le_iff₀ hρ_pos, mul_one]
    have hn_pow_pos : 0 < (n : ℝ) ^ (-invExp r) := Real.rpow_pos_of_pos hn_pos _
    rw [← mul_le_mul_iff_right₀ hn_pow_pos, Real.rpow_neg hn_pos.le]
    simp only [Set.mem_ofPred_eq]
    have hdiv : ((n : ℝ) ^ invExp r)⁻¹ * (t * v⁻¹) = t / ((n : ℝ) ^ invExp r * v) := by ring
    rw [hdiv]
  rw [hset]
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | (n : ℝ) ^ (-invExp r) * lpNorm r x ≤ t / ((n : ℝ) ^ invExp r * v)}
  have hvol_eq1 : volume (volNormalizedLorentzBall q n) = 1 := by
    have hne : volume (volNormalizedLorentzBall q n) ≠ ⊤ := by
      have hvol_pos : 0 < volume.real (lorentzUnitBall q 1 n) :=
        volume_real_lorentzUnitBall_pos one_ne_zero n
      let c : ℝ := (volume.real (lorentzUnitBall q 1 n)) ^ (-(n : ℝ)⁻¹)
      have hc_pos : 0 < c := Real.rpow_pos_of_pos hvol_pos _
      have hball : volNormalizedLorentzBall q n = c • lorentzUnitBall q 1 n := rfl
      rw [hball, show volume (c • lorentzUnitBall q 1 n) =
        ENNReal.ofReal (c ^ n) * volume (lorentzUnitBall q 1 n) by
        simp [abs_of_pos hc_pos, ENNReal.ofReal_pow hc_pos.le]]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_lorentzUnitBall_ne_top one_ne_zero n)
    rw [← ENNReal.ofReal_one, ← volume_real_volNormalizedLorentzBall q hn,
      Measure.real, ENNReal.ofReal_toReal hne]
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_const.mul (continuous_lpNorm r)) continuous_const).measurableSet
  have hmeas : volNormalizedLorentzUniformMeasure q n =
      Convex.uniformBodyMeasure (volNormalizedLorentzBall q n) := rfl
  rw [hmeas, Convex.uniformBodyMeasure_def, Measure.real,
    Measure.real, hvol_eq1, inv_one, one_smul, Measure.restrict_apply hS_meas, Set.inter_comm]

/-- Supercritical intersection limit (`pro:intersect`): if $1 < A_{q,r} t$, then
$\mathrm{vol}_n(\mathbb{D}_{q,1}^n \cap t \mathbb{D}_r^n) \to 1$. -/
theorem tendsto_vol_volNormalizedLorentzBall_inter_smul_lp_of_gt
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) {t : ℝ} (ht : 0 < t)
    (hgt : 1 < intersectThreshold q r * t) :
    Tendsto (fun n : ℕ ↦
        volume.real (volNormalizedLorentzBall q n ∩ t • volNormalizedLpBall r n))
      atTop (𝓝 1) := by
  let c : ℝ := if r = ⊤ then (1 / 2 : ℝ)
    else (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹)⁻¹
  have hM_pos : 0 < llnLimitNorm q r := llnLimitNorm_pos hq hr
  have hA_eq : intersectThreshold q r = c / llnLimitNorm q r :=
    intersectThreshold_eq_div_llnLimitNorm hq hr
  have hc_gt : llnLimitNorm q r < t * c := by
    have : 1 < (c / llnLimitNorm q r) * t := hA_eq ▸ hgt
    rw [div_mul_eq_mul_div, one_lt_div hM_pos, mul_comm] at this
    exact this
  let ε : ℝ := (t * c - llnLimitNorm q r) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hd : Tendsto (fun n : ℕ ↦
      t * ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)⁻¹)
      atTop (𝓝 (t * c)) :=
    tendsto_const_nhds.mul (tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall_inv hr.le)
  have hev_d := hd.eventually (Metric.ball_mem_nhds (t * c) hε_pos)
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (volNormalizedLorentzUniformMeasure q n).real
      {x | ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r|}) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzUniformMeasure hq hr hε_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_d] with n hn hd_ball
    have _ : IsProbabilityMeasure (volNormalizedLorentzUniformMeasure q n) :=
      isProbabilityMeasure_volNormalizedLorentzUniformMeasure q n
    rw [volume_real_volNormalizedLorentzBall_inter_smul_lp_eq (zero_lt_one.trans hr).ne' ht hn]
    have hS_meas : MeasurableSet
        {x : EuclideanSpace ℝ (Fin n) |
          ε ≤ |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r|} :=
      IsClosed.measurableSet (isClosed_le continuous_const
        (continuous_abs.comp ((continuous_const.mul (continuous_lpNorm r)).sub continuous_const)))
    rw [← probReal_compl_eq_one_sub hS_meas]
    refine measureReal_mono fun x hx ↦ ?_
    have hlt : |(n : ℝ) ^ (-invExp r) * lpNorm r x - llnLimitNorm q r| < ε := by
      simpa using hx
    have hd_ge : llnLimitNorm q r + ε ≤
        t / ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹) := by
      have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hd_ball :
        |t * ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)⁻¹ - t * c| < ε)).1
      rw [div_eq_mul_inv]
      dsimp only [ε] at h1 ⊢
      linarith
    have h2 := (abs_lt.mp hlt).2
    change (n : ℝ) ^ (-invExp r) * lpNorm r x ≤
      t / ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have _ : IsProbabilityMeasure (volNormalizedLorentzUniformMeasure q n) :=
      isProbabilityMeasure_volNormalizedLorentzUniformMeasure q n
    rw [volume_real_volNormalizedLorentzBall_inter_smul_lp_eq (zero_lt_one.trans hr).ne' ht hn]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Subcritical intersection limit (`pro:intersect`): if $A_{q,r} t < 1$, then
$\mathrm{vol}_n(\mathbb{D}_{q,1}^n \cap t \mathbb{D}_r^n) \to 0$. -/
theorem tendsto_vol_volNormalizedLorentzBall_inter_smul_lp_of_lt
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) {t : ℝ} (ht : 0 < t)
    (hlt : intersectThreshold q r * t < 1) :
    Tendsto (fun n : ℕ ↦
        volume.real (volNormalizedLorentzBall q n ∩ t • volNormalizedLpBall r n))
      atTop (𝓝 0) := by
  let c : ℝ := if r = ⊤ then (1 / 2 : ℝ)
    else (2 * Real.Gamma (1 + r.toReal⁻¹) * (Real.exp 1 * r.toReal) ^ r.toReal⁻¹)⁻¹
  have hM_pos : 0 < llnLimitNorm q r := llnLimitNorm_pos hq hr
  have hA_eq : intersectThreshold q r = c / llnLimitNorm q r :=
    intersectThreshold_eq_div_llnLimitNorm hq hr
  have hc_lt : t * c < llnLimitNorm q r := by
    have : (c / llnLimitNorm q r) * t < 1 := hA_eq ▸ hlt
    rw [div_mul_eq_mul_div, div_lt_one hM_pos, mul_comm] at this
    exact this
  let ε : ℝ := (llnLimitNorm q r - t * c) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hd : Tendsto (fun n : ℕ ↦
      t * ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)⁻¹)
      atTop (𝓝 (t * c)) :=
    tendsto_const_nhds.mul (tendsto_inv_rpow_mul_vol_rpow_inv_lpUnitBall_inv hr.le)
  have hev_d := hd.eventually (Metric.ball_mem_nhds (t * c) hε_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_rpow_neg_inv_lpNorm_volNormalizedLorentzUniformMeasure hq hr hε_pos)
  filter_upwards [eventually_ge_atTop 1, hev_d] with n hn hd_ball
  have _ : IsProbabilityMeasure (volNormalizedLorentzUniformMeasure q n) :=
    isProbabilityMeasure_volNormalizedLorentzUniformMeasure q n
  rw [volume_real_volNormalizedLorentzBall_inter_smul_lp_eq (zero_lt_one.trans hr).ne' ht hn]
  refine measureReal_mono fun x hx ↦ ?_
  change (n : ℝ) ^ (-invExp r) * lpNorm r x ≤
    t / ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹) at hx
  have hd_le : t / ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹) ≤
      llnLimitNorm q r - ε := by
    have h2 := (abs_lt.mp (by simpa [Real.dist_eq] using hd_ball :
      |t * ((n : ℝ) ^ invExp r * (volume.real (lpUnitBall r n)) ^ (n : ℝ)⁻¹)⁻¹ - t * c| < ε)).2
    rw [div_eq_mul_inv]
    dsimp only [ε] at h2 ⊢
    linarith
  have hdiff : ε ≤ llnLimitNorm q r - (n : ℝ) ^ (-invExp r) * lpNorm r x := by linarith
  exact hdiff.trans (le_abs_self _ |>.trans_eq (abs_sub_comm _ _))

/-- Unified Schechtman--Schmuckenschläger intersection threshold corollary (`pro:intersect`):
for $1 < q, r \le \infty$, $t > 0$, and $A_{q,r} t \ne 1$,
$\mathrm{vol}_n(\mathbb{D}_{q,1}^n \cap t \mathbb{D}_r^n) \to \mathbf{1}_{A_{q,r} t > 1}$. -/
theorem tendsto_vol_volNormalizedLorentzBall_inter_smul_lp
    {q r : ℝ≥0∞} (hq : 1 < q) (hr : 1 < r) {t : ℝ} (ht : 0 < t)
    (hne : intersectThreshold q r * t ≠ 1) :
    Tendsto (fun n : ℕ ↦
        volume.real (volNormalizedLorentzBall q n ∩ t • volNormalizedLpBall r n))
      atTop (𝓝 (if 1 < intersectThreshold q r * t then 1 else 0)) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte]
    exact tendsto_vol_volNormalizedLorentzBall_inter_smul_lp_of_lt hq hr ht hlt
  · simp only [hgt, ↓reduceIte]
    exact tendsto_vol_volNormalizedLorentzBall_inter_smul_lp_of_gt hq hr ht hgt

/-! ### 5. Boundary Limits of $A_{q,r}$ as $q \to 1^+$ and $q \to \infty$ -/

/-- Gamma ratio asymptotic $\Gamma(x + \alpha) / (\Gamma(x) x^\alpha) \to 1$ as $x \to \infty$
for $\alpha \ge 0$. -/
theorem tendsto_Gamma_add_div_Gamma_mul_rpow {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun x : ℝ ↦ Real.Gamma (x + α) / (Real.Gamma x * x ^ α)) atTop (𝓝 1) := by
  let k : ℕ := ⌊α⌋₊
  let s : ℝ := α - k
  have hk_add : (k : ℝ) + s = α := by dsimp only [s]; ring
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hα), by dsimp only [s]; linarith [Nat.lt_floor_add_one α]⟩
  have hpoly : Tendsto (fun x : ℝ ↦ ∏ j ∈ Finset.range k, (1 + (j : ℝ) / x)) atTop (𝓝 1) := by
    have hprod : Tendsto (fun x : ℝ ↦ ∏ j ∈ Finset.range k, (1 + (j : ℝ) / x))
        atTop (𝓝 (∏ _j ∈ Finset.range k, (1 : ℝ))) :=
      tendsto_finsetProd _ fun j _ ↦ by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using hprod
  have hrem : Tendsto (fun x : ℝ ↦ (Real.Gamma ((x + k) + s) / Real.Gamma (x + k)) / x ^ s)
      atTop (𝓝 1) := by
    have hdiv_k : Tendsto (fun x : ℝ ↦ (x + k) / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 + (k : ℝ) / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hdiv_ks : Tendsto (fun x : ℝ ↦ (x + k + s) / x) atTop (𝓝 1) := by
      have h1 : Tendsto (fun x : ℝ ↦ 1 + ((k : ℝ) + s) / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_const_nhds.div_atTop tendsto_id)
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']; ring
    have hlow : Tendsto (fun x : ℝ ↦ ((x + k) / x) * ((x + k + s) / x) ^ (s - 1))
        atTop (𝓝 1) := by
      have hpow := hdiv_ks.rpow_const (p := s - 1) (Or.inl one_ne_zero)
      simpa using hdiv_k.mul hpow
    have hup : Tendsto (fun x : ℝ ↦ ((x + k) / x) ^ s) atTop (𝓝 1) := by
      simpa using hdiv_k.rpow_const (p := s) (Or.inl one_ne_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hxk_pos : 0 < x + k := by positivity
      have hw := Real.mul_rpow_le_Gamma_add_div_Gamma hxk_pos hs_mem
      have hxs : x ^ s = x * x ^ (s - 1) := by
        calc x ^ s = x ^ (1 + (s - 1)) := by congr 1; ring
          _ = x ^ (1 : ℝ) * x ^ (s - 1) := Real.rpow_add hx 1 (s - 1)
          _ = x * x ^ (s - 1) := by rw [Real.rpow_one]
      have hdiv_pow : ((x + k + s) / x) ^ (s - 1) = (x + k + s) ^ (s - 1) / x ^ (s - 1) :=
        Real.div_rpow (add_nonneg hxk_pos.le hs_mem.1) hx.le _
      rw [hdiv_pow]
      calc ((x + k) / x) * ((x + k + s) ^ (s - 1) / x ^ (s - 1))
          = ((x + k) * (x + k + s) ^ (s - 1)) / (x * x ^ (s - 1)) := by ring
        _ = ((x + k) * (x + k + s) ^ (s - 1)) / x ^ s := by rw [← hxs]
        _ ≤ (Real.Gamma (x + k + s) / Real.Gamma (x + k)) / x ^ s :=
            div_le_div_of_nonneg_right hw (Real.rpow_nonneg hx.le s)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hxk_pos : 0 < x + k := by positivity
      have hw := Real.Gamma_add_div_Gamma_le_rpow hxk_pos hs_mem
      rw [Real.div_rpow hxk_pos.le hx.le]
      exact div_le_div_of_nonneg_right hw (Real.rpow_nonneg hx.le s)
  have hprod := hrem.mul hpoly
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hxk_pos : 0 < x + k := by positivity
  have hGx_pos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx
  have hGxk_pos : 0 < Real.Gamma (x + k) := Real.Gamma_pos_of_pos hxk_pos
  have hprod_gamma : Real.Gamma (x + k) / Real.Gamma x = ∏ j ∈ Finset.range k, (x + j) := by
    rw [← Real.prod_range_add_mul_Gamma hx k, mul_div_cancel_right₀ _ hGx_pos.ne']
  have hprod_div : (∏ j ∈ Finset.range k, (1 + (j : ℝ) / x)) =
      (Real.Gamma (x + k) / Real.Gamma x) / x ^ k := by
    rw [hprod_gamma, div_eq_mul_inv, show (x ^ k)⁻¹ = ∏ _j ∈ Finset.range k, x⁻¹ by
      simp [Finset.prod_const], ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    field_simp [hx.ne']
  have hx_pow : x ^ α = x ^ k * x ^ s := by
    rw [← hk_add, Real.rpow_add hx (k : ℝ) s, Real.rpow_natCast]
  rw [hx_pow, hprod_div, ← hk_add, ← add_assoc x (k : ℝ) s]
  field_simp [hGx_pos.ne', hGxk_pos.ne', (pow_pos hx k).ne', (Real.rpow_pos_of_pos hx s).ne']

/-- Boundary limit as $q \to 1^+$ of the intersection threshold $A_{q,r}$ for $1 < r < \infty$. -/
theorem tendsto_intersectThreshold_atOnePlus {r : ℝ≥0∞} (hr : 1 < r) (hrt : r ≠ ⊤) :
    Tendsto (fun q : ℝ ↦ intersectThreshold (ENNReal.ofReal q) r) (𝓝[>] 1)
      (𝓝 (Real.exp (1 - r.toReal⁻¹) /
        (Real.Gamma (1 + r.toReal⁻¹) * Real.Gamma (r.toReal + 1) ^ r.toReal⁻¹ *
          r.toReal ^ r.toReal⁻¹))) := by
  have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
  have hr_pos : 0 < r.toReal := by linarith
  have hgam0_pos : 0 < Real.Gamma (1 + r.toReal⁻¹) := Real.Gamma_pos_of_pos (by positivity)
  have hgam1_pos : 0 < Real.Gamma (r.toReal + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hq_nhds : Tendsto (fun q : ℝ ↦ q) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hq_sub : Tendsto (fun q : ℝ ↦ q - 1) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hq_nhds.sub (tendsto_const_nhds (x := (1 : ℝ))))
      (eventually_mem_nhdsWithin.mono fun q hq ↦ sub_pos.mpr hq)
  have hx_top : Tendsto (fun q : ℝ ↦ 1 + q / (q - 1)) (𝓝[>] 1) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.comp hq_sub
    refine tendsto_atTop.mpr fun B ↦ (hinv.eventually_ge_atTop (max B 1)).mono fun q hq ↦ ?_
    dsimp only [Function.comp_apply] at hq
    have hq_sub_pos : 0 < q - 1 := by
      by_contra hle; push Not at hle
      have hnonpos : (q - 1)⁻¹ ≤ 0 := inv_nonpos.mpr hle
      have h1 : (1 : ℝ) ≤ (q - 1)⁻¹ := (le_max_right B 1).trans hq
      linarith
    have heq : 1 + q / (q - 1) = 2 + (q - 1)⁻¹ := by field_simp [hq_sub_pos.ne']; ring
    linarith [(le_max_left B 1).trans hq, heq]
  have h1 : Tendsto (fun q : ℝ ↦ Real.exp (q⁻¹ - r.toReal⁻¹)) (𝓝[>] 1)
      (𝓝 (Real.exp (1 - r.toReal⁻¹))) := by
    have hinv : Tendsto (fun q : ℝ ↦ q⁻¹) (𝓝[>] 1) (𝓝 1) := by
      simpa using hq_nhds.inv₀ one_ne_zero
    exact (Real.continuous_exp.tendsto _).comp (hinv.sub (tendsto_const_nhds (x := r.toReal⁻¹)))
  have h2 : Tendsto (fun q : ℝ ↦ ((q - 1) / q) * (1 + q / (q - 1))) (𝓝[>] 1) (𝓝 1) := by
    have hsub : Tendsto (fun q : ℝ ↦ 2 * q - 1) (𝓝[>] 1) (𝓝 1) := by
      have h2q : Tendsto (fun q : ℝ ↦ 2 * q) (𝓝[>] 1) (𝓝 2) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hq_nhds
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using h2q.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have hlim : Tendsto (fun q : ℝ ↦ (2 * q - 1) / q) (𝓝[>] 1) (𝓝 1) := by
      have hdiv := hsub.div hq_nhds one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr (fun _ ↦ rfl)
    refine hlim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q (hq : 1 < q)
    have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
    have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
    field_simp [hq0, hq1]; ring
  have h3 : Tendsto (fun q : ℝ ↦
      (Real.Gamma (1 + q / (q - 1) + r.toReal) /
        (Real.Gamma (1 + q / (q - 1)) * (1 + q / (q - 1)) ^ r.toReal)) ^ r.toReal⁻¹)
      (𝓝[>] 1) (𝓝 1) := by
    have hgam := (tendsto_Gamma_add_div_Gamma_mul_rpow hr_pos.le).comp hx_top
    simpa [Function.comp_def] using hgam.rpow_const (p := r.toReal⁻¹) (Or.inl one_ne_zero)
  have hcomb := ((h1.mul h2).mul h3).div_const
    (Real.Gamma (1 + r.toReal⁻¹) * Real.Gamma (r.toReal + 1) ^ r.toReal⁻¹ * r.toReal ^ r.toReal⁻¹)
  rw [mul_one, mul_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with q (hq : 1 < q)
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  have hx_pos : 0 < 1 + q / (q - 1) := by
    have : 0 < q / (q - 1) := div_pos hq_pos (sub_pos.mpr hq)
    linarith
  have hofReal_ne : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [intersectThreshold_def, ite_eq_right hofReal_ne, ite_eq_right hrt,
    ENNReal.toReal_ofReal hq_pos.le]
  have hG1 : 0 < Real.Gamma (1 + q / (q - 1)) := Real.Gamma_pos_of_pos hx_pos
  have hsplit : Real.Gamma (r.toReal + 1 + q / (q - 1)) /
      (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q / (q - 1))) =
      (Real.Gamma (1 + q / (q - 1) + r.toReal) /
        (Real.Gamma (1 + q / (q - 1)) * (1 + q / (q - 1)) ^ r.toReal)) *
        ((1 + q / (q - 1)) ^ r.toReal / Real.Gamma (r.toReal + 1)) := by
    rw [show r.toReal + 1 + q / (q - 1) = 1 + q / (q - 1) + r.toReal by ring]
    field_simp [hG1.ne', hgam1_pos.ne', (Real.rpow_pos_of_pos hx_pos r.toReal).ne']
  rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (Real.rpow_nonneg hx_pos.le _) hgam1_pos.le,
    ← Real.rpow_mul hx_pos.le, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
  field_simp [hgam0_pos.ne', (Real.rpow_pos_of_pos hr_pos r.toReal⁻¹).ne',
    (Real.rpow_pos_of_pos hgam1_pos r.toReal⁻¹).ne']

/-- Limit as $q \to \infty$ of the intersection threshold $A_{q,r}$ for $1 < r \le \infty$. -/
theorem tendsto_intersectThreshold_atTop {r : ℝ≥0∞} (hr : 1 < r) :
    Tendsto (fun q : ℝ ↦ intersectThreshold (ENNReal.ofReal q) r) atTop
      (𝓝 (intersectThreshold ⊤ r)) := by
  by_cases hrt : r = ⊤
  · subst hrt
    rw [intersectThreshold_def, ite_eq_left rfl, ite_eq_left rfl]
    have hexp : Tendsto (fun q : ℝ ↦ Real.exp q⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_zero
    have hfrac : Tendsto (fun q : ℝ ↦ (q - 1) / q) atTop (𝓝 1) := by
      have h1 : Tendsto (fun q : ℝ ↦ 1 - q⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      field_simp [hq.ne']
    have hprod := hexp.mul hfrac
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    rw [intersectThreshold_def, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_left rfl,
      ENNReal.toReal_ofReal (zero_lt_one.trans hq).le]
  · have hr1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hrt hr
    have hr_pos : 0 < r.toReal := by linarith
    have hgam0_pos : 0 < Real.Gamma (1 + r.toReal⁻¹) := Real.Gamma_pos_of_pos (by positivity)
    have hgam1_pos : 0 < Real.Gamma (r.toReal + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hq_div : Tendsto (fun q : ℝ ↦ q / (q - 1)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun q : ℝ ↦ 1 - q⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
      have hinv := hsub.inv₀ one_ne_zero
      rw [inv_one] at hinv
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
      have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
      field_simp [hq0, hq1]
    have hfrac : Tendsto (fun q : ℝ ↦ (q - 1) / q) atTop (𝓝 1) := by
      simpa using (hq_div.inv₀ one_ne_zero).congr fun q ↦ by simp [inv_div]
    have hexp : Tendsto (fun q : ℝ ↦ Real.exp (q⁻¹ - r.toReal⁻¹)) atTop
        (𝓝 (Real.exp (-r.toReal⁻¹))) := by
      simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
        (tendsto_inv_atTop_zero.sub (tendsto_const_nhds (x := r.toReal⁻¹)))
    have hsum_num : Tendsto (fun q : ℝ ↦ r.toReal + 1 + q / (q - 1)) atTop
        (𝓝 (r.toReal + 2)) := by
      simpa [add_assoc, one_add_one_eq_two] using
        (tendsto_const_nhds (x := r.toReal + 1)).add hq_div
    have hG_num : Tendsto (fun q : ℝ ↦ Real.Gamma (r.toReal + 1 + q / (q - 1))) atTop
        (𝓝 (Real.Gamma (r.toReal + 2))) :=
      (Real.differentiableAt_Gamma (s := r.toReal + 2) fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.tendsto.comp hsum_num
    have hsum_den : Tendsto (fun q : ℝ ↦ 1 + q / (q - 1)) atTop (𝓝 2) := by
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hq_div
    have hG_den : Tendsto (fun q : ℝ ↦ Real.Gamma (1 + q / (q - 1))) atTop (𝓝 (Real.Gamma 2)) :=
      (Real.differentiableAt_Gamma (s := 2) fun m hm ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.tendsto.comp hsum_den
    have hG_pow : Tendsto (fun q : ℝ ↦
        (Real.Gamma (r.toReal + 1 + q / (q - 1)) /
          (Real.Gamma (r.toReal + 1) * Real.Gamma (1 + q / (q - 1)))) ^ r.toReal⁻¹)
        atTop (𝓝 ((r.toReal + 1) ^ r.toReal⁻¹)) := by
      have hG_lim : Real.Gamma (r.toReal + 2) / (Real.Gamma (r.toReal + 1) * Real.Gamma 2) =
          r.toReal + 1 := by
        rw [show r.toReal + 2 = (r.toReal + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
          Real.Gamma_two, mul_one, mul_div_cancel_right₀ _ hgam1_pos.ne']
      have hq_lim := hG_num.div (tendsto_const_nhds.mul hG_den)
        (mul_ne_zero hgam1_pos.ne' (Real.Gamma_pos_of_pos two_pos).ne')
      rw [hG_lim] at hq_lim
      exact hq_lim.rpow_const (Or.inl (by positivity))
    have hfull := (((hexp.mul hfrac).div_const
      (Real.Gamma (1 + r.toReal⁻¹) * r.toReal ^ r.toReal⁻¹)).mul hG_pow)
    have hlim_eq :
        (Real.exp (-r.toReal⁻¹) * 1 / (Real.Gamma (1 + r.toReal⁻¹) * r.toReal ^ r.toReal⁻¹)) *
          (r.toReal + 1) ^ r.toReal⁻¹ = intersectThreshold ⊤ r := by
      rw [intersectThreshold_def, ite_eq_left rfl, ite_eq_right hrt,
        Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow hr_pos.le (Real.exp_pos 1).le,
        Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul,
        Real.exp_neg]
      field_simp [hgam0_pos.ne', (Real.rpow_pos_of_pos hr_pos r.toReal⁻¹).ne',
        (Real.exp_pos r.toReal⁻¹).ne']
    rw [hlim_eq] at hfull
    refine hfull.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
    rw [intersectThreshold_def, ite_eq_right ENNReal.ofReal_ne_top, ite_eq_right hrt,
      ENNReal.toReal_ofReal (zero_lt_one.trans hq).le]

end Papers.arxiv_2303_04728
