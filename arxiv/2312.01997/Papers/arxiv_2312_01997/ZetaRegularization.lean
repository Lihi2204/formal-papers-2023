module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Bórquez, Byron Droguett, "Casimir
   effect of a rough membrane in 2+1 Horava-Lifshitz theory", arXiv:2312.01997 (v2),
   https://arxiv.org/abs/2312.01997, DOI: https://doi.org/10.1140/epjc/s10052-024-12420-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01997.Defs
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Spectral Zeta Regularization and Zero-Temperature Casimir Energy

Formalization of Section 3.1 (Eqs. 3.1–3.5) of Bórquez and Droguett,
*Casimir effect of a rough membrane in 2+1 Hořava–Lifshitz theory*:
- Summability and Mellin integral representation of `ζ_P(s)` (`summable_zetaPSeries`,
  `zetaPSeries_eq_mellin`).
- Poisson resummation theta identities (`thetaPos_eq_dual`, `thetaPos_mul_thetaPos_poisson`).
- Analytic continuation of the completed Epstein zeta function and `ζ_P(s)`
  (`zetaPCont_eq_zetaPSeries`, `analyticAt_epsteinCompletedCont`, `analyticAt_zetaPCont`,
  `epsteinCompletedCont_eq_integral_remainder`).
- Closed-form and reflection-formula evaluation at `s = -1/2` (`casimirEnergyZeroT_eq_reflection`,
  `casimirEnergyZeroT_eq_closedForm`) and vanishing at even `z` (`casimirEnergyZeroT_even_eq_zero`,
  `tendsto_casimirEnergyZeroT_even`).
-/

noncomputable section
public section

namespace Papers.arxiv_2312_01997

open Filter MeasureTheory Set
open scoped Real Topology

/-! ## Summability and Mellin Representation (Eqs. 3.1–3.2) -/

private lemma summable_nat_add_one_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
  have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ σ)⁻¹ := Real.summable_nat_rpow_inv.2 hσ
  refine ((summable_nat_add_iff 1).2 hs).congr fun n ↦ ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]

private lemma summable_epstein_real {a b σ : ℝ} (ha : 0 < a) (hb : 0 < b) (hσ : 1 < σ) :
    Summable fun p : ℕ × ℕ ↦
      (a * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + b * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-σ) := by
  let c : ℝ := min a b
  have hc : 0 < c := lt_min ha hb
  have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-σ) := summable_nat_add_one_rpow_neg hσ
  have hdom : Summable fun p : ℕ × ℕ ↦
      c ^ (-σ) * (((p.1 + 1 : ℕ) : ℝ) ^ (-σ) * ((p.2 + 1 : ℕ) : ℝ) ^ (-σ)) :=
    (h1.mul_of_nonneg h1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hdom
  set x : ℝ := ((p.1 + 1 : ℕ) : ℝ)
  set y : ℝ := ((p.2 + 1 : ℕ) : ℝ)
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hxy : c * (x * y) ≤ a * x ^ 2 + b * y ^ 2 := by
    have hsq : 2 * x * y ≤ x ^ 2 + y ^ 2 := two_mul_le_add_sq x y
    have hc1 : c ≤ a := min_le_left a b
    have hc2 : c ≤ b := min_le_right a b
    nlinarith [mul_pos hx hy]
  calc
    (a * x ^ 2 + b * y ^ 2) ^ (-σ) ≤ (c * (x * y)) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
    _ = c ^ (-σ) * (x ^ (-σ) * y ^ (-σ)) := by
      rw [Real.mul_rpow hc.le (by positivity), Real.mul_rpow hx.le hy.le]

/-- Convergence of the two-dimensional spectral Epstein zeta series `ζ_P(s)` for
`Re(s * z) > 1`. -/
theorem summable_zetaPSeries {r₁ r₂ z : ℝ} {s : ℂ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hz : 0 < z) (hs : 1 < (s * z).re) :
    Summable fun p : ℕ × ℕ ↦
      ((r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
        (-s * (z : ℂ)) := by
  refine Summable.of_norm ?_
  refine (summable_epstein_real hr₁ hr₂ hs).congr fun p ↦ ?_
  have hpos : 0 < r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  congr 1
  simp

/-- Convergence of the dual Epstein sum appearing in the closed-form Casimir energy for `z > 0`. -/
theorem summable_epstein_dual_sum {r₁ r₂ z : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    Summable fun p : ℕ × ℕ ↦
      (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2) := by
  have hσ : 1 < 1 + z / 2 := by linarith
  refine (summable_epstein_real hr₂ hr₁ hσ).congr fun p ↦ ?_
  ring_nf

private lemma exp_neg_mul_sq_le_geom {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-c) ^ (n + 1) := by
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  nlinarith

private lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hr : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ ↦ Real.exp (-c) ^ (n + 1) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective
      (fun _ _ h ↦ Nat.succ.inj h)
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le)
    (exp_neg_mul_sq_le_geom hc) hgeom

private lemma exp_neg_mul_sq_tsum_le {c : ℝ} (hc : 0 < c) :
    (∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-c) / (1 - Real.exp (-c)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ ↦ Real.exp (-c) ^ (n + 1) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective (fun _ _ h ↦ Nat.succ.inj h)
  have hle : (∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      ∑' n : ℕ, Real.exp (-c) ^ (n + 1) :=
    Summable.tsum_le_tsum (exp_neg_mul_sq_le_geom hc) (summable_exp_neg_mul_sq hc) hgeom
  refine hle.trans_eq ?_
  simp_rw [pow_succ']
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  ring

private lemma summable_thetaPos {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Summable fun n : ℕ ↦ Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  simpa [mul_assoc, neg_mul] using summable_exp_neg_mul_sq (mul_pos ht hr)

private lemma thetaPos_nonneg (r t : ℝ) : 0 ≤ thetaPos r t := by
  rw [thetaPos_def]
  exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma thetaDualPos_nonneg (r t : ℝ) : 0 ≤ thetaDualPos r t := by
  rw [thetaDualPos_def]
  exact tsum_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma thetaPos_le_exp_on_Ici {r t : ℝ} (hr : 0 < r) (ht : 1 ≤ t) :
    thetaPos r t ≤ (1 - Real.exp (-r))⁻¹ * Real.exp (-r * t) := by
  rw [thetaPos_def]
  have htr : 0 < t * r := by positivity
  have h1 : (∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤
      Real.exp (-(t * r)) / (1 - Real.exp (-(t * r))) := by
    simpa [neg_mul] using exp_neg_mul_sq_tsum_le htr
  have hexp : Real.exp (-(t * r)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by nlinarith)
  have hden : 0 < 1 - Real.exp (-r) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden2 : 1 - Real.exp (-r) ≤ 1 - Real.exp (-(t * r)) := by linarith
  refine h1.trans ?_
  rw [div_eq_mul_inv]
  have hinv := mul_le_mul_of_nonneg_left (inv_anti₀ hden hden2)
    (Real.exp_pos (-(t * r))).le
  refine hinv.trans_eq ?_
  rw [mul_comm, show -(t * r) = -r * t by ring]

private lemma thetaDualPos_le_exp_on_Ioc {r t : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    thetaDualPos r t ≤ (1 - Real.exp (-(Real.pi ^ 2 / r)))⁻¹ *
      Real.exp (-(Real.pi ^ 2 / r) / t) := by
  rw [thetaDualPos_def]
  have htr : 0 < Real.pi ^ 2 / (t * r) := by positivity
  have h1 : (∑' n : ℕ, Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r))) ≤
      Real.exp (-(Real.pi ^ 2 / (t * r))) / (1 - Real.exp (-(Real.pi ^ 2 / (t * r)))) := by
    refine le_trans (le_of_eq ?_) (exp_neg_mul_sq_tsum_le htr)
    congr 1; ext n; congr 1; ring
  have hle : Real.pi ^ 2 / r ≤ Real.pi ^ 2 / (t * r) := by
    rw [div_le_div_iff₀ hr (mul_pos ht0 hr)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le ht1) (sq_nonneg Real.pi)
  have hexp : Real.exp (-(Real.pi ^ 2 / (t * r))) ≤ Real.exp (-(Real.pi ^ 2 / r)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hc : 0 < Real.pi ^ 2 / r := by positivity
  have hden : 0 < 1 - Real.exp (-(Real.pi ^ 2 / r)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hden2 : 1 - Real.exp (-(Real.pi ^ 2 / r)) ≤ 1 - Real.exp (-(Real.pi ^ 2 / (t * r))) := by
    linarith
  refine h1.trans ?_
  rw [div_eq_mul_inv]
  have hinv := mul_le_mul_of_nonneg_left (inv_anti₀ hden hden2)
    (Real.exp_pos (-(Real.pi ^ 2 / (t * r)))).le
  refine hinv.trans_eq ?_
  rw [mul_comm, show -(Real.pi ^ 2 / (t * r)) = -(Real.pi ^ 2 / r) / t by ring]

private lemma continuousOn_thetaPos {r : ℝ} (hr : 0 < r) :
    ContinuousOn (thetaPos r) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun ⟨t₀, ht₀⟩ ↦ ?_
  have ht0 : 0 < t₀ := ht₀
  have hsub : ContinuousOn (thetaPos r) (Set.Ici (t₀ / 2)) := by
    rw [show thetaPos r = fun t ↦ ∑' n : ℕ, Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2) from
      funext (thetaPos_def r)]
    refine continuousOn_tsum (fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-t * r * ((n + 1 : ℕ) : ℝ) ^ 2)).continuousOn)
      (summable_exp_neg_mul_sq (mul_pos (half_pos ht0) hr)) (fun n t ht ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have ht' : t₀ / 2 ≤ t := ht
    have hnn : 0 ≤ r * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  exact ((hsub.continuousAt (Ici_mem_nhds (by linarith))).comp
    continuous_subtype_val.continuousAt)

private lemma continuousOn_thetaDualPos {r : ℝ} (hr : 0 < r) :
    ContinuousOn (thetaDualPos r) (Set.Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun ⟨t₀, ht₀⟩ ↦ ?_
  have ht0 : 0 < t₀ := ht₀
  have hsub : ContinuousOn (thetaDualPos r) (Set.Ioc 0 (2 * t₀)) := by
    rw [show thetaDualPos r = fun t ↦
      ∑' n : ℕ, Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r)) from
      funext (thetaDualPos_def r)]
    refine continuousOn_tsum (fun n ↦ ?_)
      (summable_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos)
        (mul_pos (mul_pos two_pos ht0) hr))) (fun n t ht ↦ ?_)
    · refine ContinuousOn.rexp ?_
      refine ContinuousOn.div continuousOn_const ?_ (fun t ht ↦ (mul_pos ht.1 hr).ne')
      fun_prop
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      rw [show -(Real.pi ^ 2 / (2 * t₀ * r)) * ((n + 1 : ℕ) : ℝ) ^ 2 =
          -(Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * t₀ * r)) by ring,
        show -Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r) =
          -(Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r)) by ring, neg_le_neg_iff]
      refine div_le_div_of_nonneg_left (by positivity) (mul_pos ht.1 hr) ?_
      exact mul_le_mul_of_nonneg_right ht.2 hr.le
  exact ((hsub.continuousAt (Ioc_mem_nhds ht0 (by linarith))).comp
    continuous_subtype_val.continuousAt)

private lemma continuousOn_epsteinDualRemainder {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ContinuousOn (epsteinDualRemainder r₁ r₂) (Set.Ioi 0) := by
  have hfun : epsteinDualRemainder r₁ r₂ = fun t ↦
      (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
          (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) -
        (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
          (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂) :=
    funext (epsteinDualRemainder_def r₁ r₂)
  rw [hfun]
  have hd1 : ContinuousOn (thetaDualPos r₁) (Set.Ioi 0) := continuousOn_thetaDualPos hr₁
  have hd2 : ContinuousOn (thetaDualPos r₂) (Set.Ioi 0) := continuousOn_thetaDualPos hr₂
  refine ContinuousOn.sub ?_ ?_
  · refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop)
      fun t ht ↦ by have : 0 < t := ht; positivity) ?_
    exact (hd1.add hd2).add ((continuousOn_const.mul hd1).mul hd2)
  · refine ContinuousOn.mul (ContinuousOn.div continuousOn_const (by fun_prop)
      fun t ht ↦ by have : 0 < t := ht; positivity)
      ((hd1.div_const _).add (hd2.div_const _))

/-- Mellin transform representation of `ζ_P(s)` for `Re(s * z) > 1` (Eq. 3.2). -/
theorem zetaPSeries_eq_mellin {l r₁ r₂ z : ℝ} {s : ℂ}
    (_hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hz : 0 < z) (hs : 1 < (s * z).re) :
    zetaPSeries l r₁ r₂ z s =
      (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) * (Complex.Gamma (s * z))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s * z - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) := by
  set w : ℂ := s * (z : ℂ)
  have hw : 0 < w.re := by linarith
  have hΓ : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  let lam : ℕ × ℕ → ℝ := fun p ↦
    r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
  have hlam : ∀ p : ℕ × ℕ, 0 < lam p := fun p ↦ by dsimp [lam]; positivity
  let F : ℕ × ℕ → ℝ → ℂ := fun p t ↦
    (t : ℂ) ^ (w - 1) * Complex.exp (-((lam p : ℂ) * (t : ℂ)))
  have hF_int : ∀ p : ℕ × ℕ, IntegrableOn (F p) (Set.Ioi 0) := fun p ↦ by
    refine (integrable_norm_iff ?_).mp ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul ?_ (by fun_prop)
      exact continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
        (Complex.continuousAt_ofReal_cpow_const t (w - 1) (Or.inr ht.ne')).comp continuousAt_id
    · refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hw (hlam p)).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioi
      simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
        Complex.one_re, Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hF_norm_sum : Summable fun p : ℕ × ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖ := by
    have heq : (fun p : ℕ × ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖) =
        fun p : ℕ × ℕ ↦ Real.Gamma w.re * (lam p) ^ (-w.re) := by
      ext p
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖ =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (w.re - 1) * Real.exp (-(lam p * t)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
          Complex.one_re, Complex.norm_exp, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hw (hlam p), one_div,
        Real.inv_rpow (hlam p).le, ← Real.rpow_neg (hlam p).le, mul_comm]
    rw [heq]
    exact (summable_epstein_real hr₁ hr₂ hs).mul_left _
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hLHS : ∑' p : ℕ × ℕ, ∫ t in Set.Ioi (0 : ℝ), F p t =
      Complex.Gamma w * ∑' p : ℕ × ℕ, (lam p : ℂ) ^ (-w) := by
    have hterm : ∀ p : ℕ × ℕ, ∫ t in Set.Ioi (0 : ℝ), F p t =
        Complex.Gamma w * (lam p : ℂ) ^ (-w) := fun p ↦ by
      have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hw (hlam p)
      have hpow : (1 / (lam p : ℂ)) ^ w = (lam p : ℂ) ^ (-w) := by
        rw [one_div, ← Complex.ofReal_inv,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr (hlam p)).ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hlam p).ne'),
          ← Complex.ofReal_log (inv_pos.mpr (hlam p)).le,
          ← Complex.ofReal_log (hlam p).le, Real.log_inv]
        push_cast; ring_nf
      rw [hint, hpow, mul_comm]
    simp_rw [hterm, tsum_mul_left]
  have hRHS : ∫ t in Set.Ioi (0 : ℝ), (∑' p : ℕ × ℕ, F p t) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht0 : 0 < t) ↦ ?_
    have h1 := summable_thetaPos hr₁ ht0
    have h2 := summable_thetaPos hr₂ ht0
    have h12 : Summable fun p : ℕ × ℕ ↦
        Real.exp (-t * r₁ * ((p.1 + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-t * r₂ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) :=
      h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    have hprod : thetaPos r₁ t * thetaPos r₂ t = ∑' p : ℕ × ℕ, Real.exp (-(lam p * t)) := by
      rw [thetaPos_def, thetaPos_def, h1.tsum_mul_tsum h2 h12]
      refine tsum_congr fun p ↦ ?_
      rw [← Real.exp_add]; congr 1; dsimp [lam]; ring
    have hexp_eq : ∀ p : ℕ × ℕ, F p t =
        (t : ℂ) ^ (w - 1) * ((Real.exp (-(lam p * t)) : ℝ) : ℂ) := fun p ↦ by
      simp only [F, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
    simp_rw [hexp_eq, tsum_mul_left, ← Complex.ofReal_tsum, hprod]
  rw [hLHS, hRHS] at hswap
  have hsum_eq : ∑' p : ℕ × ℕ, (lam p : ℂ) ^ (-w) =
      (Complex.Gamma w)⁻¹ * ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) := by
    rw [← hswap, inv_mul_cancel_left₀ hΓ]
  rw [zetaPSeries_def]
  have hneg : -s * (z : ℂ) = -w := by dsimp [w]; ring
  simp_rw [hneg]
  change (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * s) * ∑' p : ℕ × ℕ, (lam p : ℂ) ^ (-w) = _
  rw [hsum_eq, ← mul_assoc]

/-! ## Poisson Resummation Theta Identities (Eq. 3.4) -/

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · rw [← summable_nat_add_iff 1]
    exact (summable_exp_neg_mul_sq hc).congr fun n ↦ by push_cast; rfl
  · rw [← summable_nat_add_iff 1]
    exact (summable_exp_neg_mul_sq hc).congr fun n ↦ by push_cast; ring_nf

private lemma tsum_int_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    (∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)) =
      1 + 2 * ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have heven : Function.Even (fun n : ℤ ↦ Real.exp (-c * (n : ℝ) ^ 2)) := fun n ↦ by
    simp only [Int.cast_neg, neg_sq]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven (summable_exp_neg_mul_int_sq hc)]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Real.exp_zero, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Real.exp (-c * (n : ℝ) ^ 2))

/-- Poisson resummation identity for the 1D positive-index theta series `thetaPos`. -/
theorem thetaPos_eq_dual {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    thetaPos r t =
      -1 / 2 + Real.sqrt Real.pi / (2 * Real.sqrt (t * r)) +
        Real.sqrt (Real.pi / (t * r)) * thetaDualPos r t := by
  have ha : 0 < t * r / Real.pi := by positivity
  have hpois := Real.tsum_exp_neg_mul_int_sq ha
  have hL : (∑' n : ℤ, Real.exp (-Real.pi * (t * r / Real.pi) * (n : ℝ) ^ 2)) =
      1 + 2 * thetaPos r t := by
    rw [thetaPos_def, show (∑' n : ℤ, Real.exp (-Real.pi * (t * r / Real.pi) * (n : ℝ) ^ 2)) =
        ∑' n : ℤ, Real.exp (-(t * r) * (n : ℝ) ^ 2) from
      tsum_congr fun n ↦ by congr 1; field_simp [Real.pi_ne_zero],
      tsum_int_exp_neg_mul_sq (mul_pos ht hr)]
    congr 2
    refine tsum_congr fun n ↦ ?_; congr 1; ring
  have hR : (∑' n : ℤ, Real.exp (-Real.pi / (t * r / Real.pi) * (n : ℝ) ^ 2)) =
      1 + 2 * thetaDualPos r t := by
    rw [thetaDualPos_def, show (∑' n : ℤ, Real.exp (-Real.pi / (t * r / Real.pi) * (n : ℝ) ^ 2)) =
        ∑' n : ℤ, Real.exp (-(Real.pi ^ 2 / (t * r)) * (n : ℝ) ^ 2) from
      tsum_congr fun n ↦ by congr 1; field_simp [Real.pi_ne_zero, ht.ne', hr.ne'],
      tsum_int_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos ht hr))]
    congr 2
    refine tsum_congr fun n ↦ ?_; congr 1; ring
  have hsqrt : (1 : ℝ) / (t * r / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / (t * r)) := by
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  rw [hL, hR, hsqrt] at hpois
  have hhalf : Real.sqrt (Real.pi / (t * r)) / 2 =
      Real.sqrt Real.pi / (2 * Real.sqrt (t * r)) := by
    rw [Real.sqrt_div Real.pi_pos.le]; ring
  linarith

/-- Poisson resummation decomposition of `thetaPos r₁ t * thetaPos r₂ t` into its polar
`t → 0+` asymptotics and the exponentially decaying remainder `epsteinDualRemainder`. -/
theorem thetaPos_mul_thetaPos_poisson {r₁ r₂ t : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (ht : 0 < t) :
    thetaPos r₁ t * thetaPos r₂ t =
      1 / 4 + Real.pi / (4 * t * Real.sqrt (r₁ * r₂)) -
        Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂) /
          (4 * Real.sqrt t * Real.sqrt (r₁ * r₂)) +
        epsteinDualRemainder r₁ r₂ t := by
  rw [thetaPos_eq_dual hr₁ ht, thetaPos_eq_dual hr₂ ht, epsteinDualRemainder_def]
  have hs1 : Real.sqrt (t * r₁) = Real.sqrt t * Real.sqrt r₁ := Real.sqrt_mul ht.le r₁
  have hs2 : Real.sqrt (t * r₂) = Real.sqrt t * Real.sqrt r₂ := Real.sqrt_mul ht.le r₂
  have hs12 : Real.sqrt (r₁ * r₂) = Real.sqrt r₁ * Real.sqrt r₂ := Real.sqrt_mul hr₁.le r₂
  have hd1 : Real.sqrt (Real.pi / (t * r₁)) = Real.sqrt Real.pi / (Real.sqrt t * Real.sqrt r₁) := by
    rw [Real.sqrt_div Real.pi_pos.le, hs1]
  have hd2 : Real.sqrt (Real.pi / (t * r₂)) = Real.sqrt Real.pi / (Real.sqrt t * Real.sqrt r₂) := by
    rw [Real.sqrt_div Real.pi_pos.le, hs2]
  rw [hs1, hs2, hs12, hd1, hd2]
  have hnt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hn1 : Real.sqrt r₁ ≠ 0 := (Real.sqrt_pos.mpr hr₁).ne'
  have hn2 : Real.sqrt r₂ ≠ 0 := (Real.sqrt_pos.mpr hr₂).ne'
  field_simp
  ring_nf
  simp only [Real.sq_sqrt ht.le, Real.sq_sqrt Real.pi_pos.le]
  ring

/-! ## Integrability and Analytic Continuation -/

private lemma rpow_mul_exp_neg_div_le_on_Ioc {p c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ p * Real.exp (-c / t) ≤ (⌈max 0 (-p)⌉₊.factorial : ℝ) / c ^ ⌈max 0 (-p)⌉₊ := by
  let N : ℕ := ⌈max 0 (-p)⌉₊
  have hp : -p ≤ N := (le_max_right 0 (-p)).trans (Nat.le_ceil _)
  have htN : t ^ (p + N) ≤ 1 := Real.rpow_le_one ht0.le ht1 (by linarith)
  have hexp : (c / t) ^ N / (N.factorial : ℝ) ≤ Real.exp (c / t) :=
    Real.pow_div_factorial_le_exp (c / t) (div_nonneg hc.le ht0.le) N
  have hexp_inv : Real.exp (-c / t) ≤ ((N.factorial : ℝ) / c ^ N) * t ^ (N : ℝ) := by
    rw [neg_div, Real.exp_neg]
    refine (inv_anti₀ (by positivity) hexp).trans_eq ?_
    rw [inv_div, div_pow, div_div_eq_mul_div, Real.rpow_natCast]
    ring
  calc
    t ^ p * Real.exp (-c / t)
        ≤ t ^ p * (((N.factorial : ℝ) / c ^ N) * t ^ (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_inv (Real.rpow_pos_of_pos ht0 _).le
    _ = ((N.factorial : ℝ) / c ^ N) * t ^ (p + N) := by
          rw [mul_left_comm, ← Real.rpow_add ht0]
    _ ≤ (N.factorial : ℝ) / c ^ N := mul_le_of_le_one_right (by positivity) htN

private lemma rpow_mul_exp_neg_div_integrableOn_Ioc {p c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-c / t)) (Set.Ioc 0 1) := by
  let K : ℝ := (⌈max 0 (-p)⌉₊.factorial : ℝ) / c ^ ⌈max 0 (-p)⌉₊
  refine (integrableOn_const (C := K) (by simp)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.mul ?_ (ContinuousOn.rexp
      (ContinuousOn.div continuousOn_const continuousOn_id fun _ ht ↦ ht.1.ne'))
    exact continuousOn_of_forall_continuousAt fun t ht ↦
      (Real.continuousAt_rpow_const t p (Or.inl ht.1.ne')).comp continuousAt_id
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le (Real.exp_pos _).le)]
    exact rpow_mul_exp_neg_div_le_on_Ioc hc ht.1 ht.2

private lemma epsteinDualRemainder_bound_on_Ioc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ K ≥ 0, ∃ c > 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖epsteinDualRemainder r₁ r₂ t‖ ≤ K * (t ^ (-1 : ℝ) * Real.exp (-c / t)) := by
  let C₁ : ℝ := (1 - Real.exp (-(Real.pi ^ 2 / r₁)))⁻¹
  let C₂ : ℝ := (1 - Real.exp (-(Real.pi ^ 2 / r₂)))⁻¹
  let c : ℝ := min (Real.pi ^ 2 / r₁) (Real.pi ^ 2 / r₂)
  have hC₁ : 0 < C₁ := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (div_pos (sq_pos_of_pos Real.pi_pos) hr₁))))
  have hC₂ : 0 < C₂ := inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (div_pos (sq_pos_of_pos Real.pi_pos) hr₂))))
  have hc : 0 < c := lt_min (div_pos (sq_pos_of_pos Real.pi_pos) hr₁)
    (div_pos (sq_pos_of_pos Real.pi_pos) hr₂)
  let K : ℝ := (Real.pi / (2 * Real.sqrt (r₁ * r₂))) * (C₁ + C₂ + 2 * C₁ * C₂) +
    (Real.sqrt Real.pi / 2) * (C₁ / Real.sqrt r₁ + C₂ / Real.sqrt r₂)
  refine ⟨K, by positivity, c, hc, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have h1 : thetaDualPos r₁ t ≤ C₁ * Real.exp (-c / t) :=
    (thetaDualPos_le_exp_on_Ioc hr₁ ht0 ht.2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht0.le))
      hC₁.le)
  have h2 : thetaDualPos r₂ t ≤ C₂ * Real.exp (-c / t) :=
    (thetaDualPos_le_exp_on_Ioc hr₂ ht0 ht.2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht0.le))
      hC₂.le)
  have hexp1 : Real.exp (-c / t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) ht0.le)
  have h12 : thetaDualPos r₁ t * thetaDualPos r₂ t ≤ C₁ * C₂ * Real.exp (-c / t) := by
    calc
      thetaDualPos r₁ t * thetaDualPos r₂ t
          ≤ (C₁ * Real.exp (-c / t)) * (C₂ * Real.exp (-c / t)) :=
            mul_le_mul h1 h2 (thetaDualPos_nonneg _ _) (by positivity)
      _ = C₁ * C₂ * Real.exp (-c / t) * Real.exp (-c / t) := by ring
      _ ≤ C₁ * C₂ * Real.exp (-c / t) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ = C₁ * C₂ * Real.exp (-c / t) := mul_one _
  have hsqrt_le : (Real.sqrt t)⁻¹ ≤ t ^ (-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht0.le]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by norm_num)
  have htinv : t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one t).symm
  rw [epsteinDualRemainder_def]
  have hA : 0 ≤ (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
      (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg (thetaDualPos_nonneg _ _)
      (thetaDualPos_nonneg _ _)) (mul_nonneg (mul_nonneg (by norm_num) (thetaDualPos_nonneg _ _))
        (thetaDualPos_nonneg _ _)))
  have hB : 0 ≤ (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
      (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂) :=
    mul_nonneg (by positivity) (add_nonneg (div_nonneg (thetaDualPos_nonneg _ _) (by positivity))
      (div_nonneg (thetaDualPos_nonneg _ _) (by positivity)))
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg hA, Real.norm_of_nonneg hB]
  have hA_le : (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
      (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) ≤
      (Real.pi / (2 * Real.sqrt (r₁ * r₂))) * (C₁ + C₂ + 2 * C₁ * C₂) *
        (t ^ (-1 : ℝ) * Real.exp (-c / t)) := by
    have hsum : thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t ≤
        C₁ * Real.exp (-c / t) + C₂ * Real.exp (-c / t) +
          2 * (C₁ * C₂ * Real.exp (-c / t)) := by
      rw [mul_assoc 2]
      exact add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left h12 (by norm_num))
    calc
      (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
          (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t)
          ≤ (Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
              (C₁ * Real.exp (-c / t) + C₂ * Real.exp (-c / t) +
                2 * (C₁ * C₂ * Real.exp (-c / t))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (Real.pi / (2 * Real.sqrt (r₁ * r₂))) * (C₁ + C₂ + 2 * C₁ * C₂) *
            (t⁻¹ * Real.exp (-c / t)) := by ring
      _ = _ := by rw [htinv]
  have hB_le : (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
      (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂) ≤
      (Real.sqrt Real.pi / 2) * (C₁ / Real.sqrt r₁ + C₂ / Real.sqrt r₂) *
        (t ^ (-1 : ℝ) * Real.exp (-c / t)) := by
    calc
      (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
          (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂)
          ≤ (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
              (C₁ * Real.exp (-c / t) / Real.sqrt r₁ +
                C₂ * Real.exp (-c / t) / Real.sqrt r₂) := by gcongr
      _ = (Real.sqrt Real.pi / 2) * (C₁ / Real.sqrt r₁ + C₂ / Real.sqrt r₂) *
            ((Real.sqrt t)⁻¹ * Real.exp (-c / t)) := by ring
      _ ≤ _ := by gcongr
  have hKeq : K * (t ^ (-1 : ℝ) * Real.exp (-c / t)) =
      (Real.pi / (2 * Real.sqrt (r₁ * r₂))) * (C₁ + C₂ + 2 * C₁ * C₂) *
          (t ^ (-1 : ℝ) * Real.exp (-c / t)) +
        (Real.sqrt Real.pi / 2) * (C₁ / Real.sqrt r₁ + C₂ / Real.sqrt r₂) *
          (t ^ (-1 : ℝ) * Real.exp (-c / t)) := by
    dsimp [K]; ring
  linarith

private lemma integrableOn_epsteinDualRemainder_Ioc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (w : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ))
      (Set.Ioc 0 1) := by
  obtain ⟨K, hK, c, hc, hbd⟩ := epsteinDualRemainder_bound_on_Ioc hr₁ hr₂
  refine ((rpow_mul_exp_neg_div_integrableOn_Ioc (p := w.re - 2) hc).const_mul K).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_epsteinDualRemainder hr₁ hr₂).mono Ioc_subset_Ioi_self))
    exact continuousOn_of_forall_continuousAt fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (w - 1) (Or.inr ht.1.ne')).comp continuousAt_id
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_left (hbd t ht) (Real.rpow_pos_of_pos ht.1 _).le).trans_eq ?_
    rw [Complex.sub_re, Complex.one_re, mul_left_comm, ← mul_assoc (t ^ (w.re - 1)),
      ← Real.rpow_add ht.1]
    ring_nf

private lemma differentiable_integral_cpow_mul {S : Set ℝ} (hS : MeasurableSet S)
    (hS_pos : ∀ t ∈ S, 0 < t) {g : ℝ → ℝ} (hg_cont : ContinuousOn g S)
    (hg_int : ∀ w : ℂ, IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (g t : ℂ)) S)
    (hdom : ∀ w₀ : ℂ, ∃ bound : ℝ → ℝ, IntegrableOn bound S ∧
      ∀ t ∈ S, ∀ w ∈ Metric.ball w₀ 1, t ^ (w.re - 1) * |Real.log t| * ‖g t‖ ≤ bound t) :
    Differentiable ℂ fun w : ℂ ↦ ∫ t in S, (t : ℂ) ^ (w - 1) * (g t : ℂ) := by
  intro w₀
  obtain ⟨bound, hint_bound, hbd⟩ := hdom w₀
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (w - 1) * (g t : ℂ)
  let F' : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (w - 1) * (Real.log t : ℂ) * (g t : ℂ)
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict S) := fun w ↦
    (hg_int w).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' w₀) (volume.restrict S) := by
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    refine ((continuousOn_of_forall_continuousAt fun t ht ↦ ?_).mul ?_).mul
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)
    · exact (Complex.continuousAt_ofReal_cpow_const t (w₀ - 1)
        (Or.inr (hS_pos t ht).ne')).comp continuousAt_id
    · exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht ↦ (hS_pos t ht).ne')
  have hdiff : ∀ᵐ t ∂(volume.restrict S), ∀ w ∈ Metric.ball w₀ 1,
      HasDerivAt (fun z ↦ F z t) (F' w t) w := by
    filter_upwards [ae_restrict_mem hS] with t ht w _
    dsimp only [F, F']
    have hpow : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ (z - 1))
        ((t : ℂ) ^ (w - 1) * (Real.log t : ℂ)) w := by
      rw [Complex.ofReal_log (hS_pos t ht).le]
      simpa using ((hasDerivAt_id w).sub_const 1).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr (hS_pos t ht).ne'))
    exact hpow.mul_const _
  have hbound : ∀ᵐ t ∂(volume.restrict S), ∀ w ∈ Metric.ball w₀ 1, ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem hS] with t ht w hw
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hS_pos t ht),
      Complex.sub_re, Complex.one_re, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs]
    exact hbd t ht w hw
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall hmeas) (hg_int w₀) hmeas' hbound hint_bound hdiff).2.differentiableAt

private lemma differentiable_epsteinDualRemainder_Ioc {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Differentiable ℂ fun w : ℂ ↦
      ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ) := by
  obtain ⟨K, hK, c, hc, hbd⟩ := epsteinDualRemainder_bound_on_Ioc hr₁ hr₂
  refine differentiable_integral_cpow_mul measurableSet_Ioc (fun _ ht ↦ ht.1)
    ((continuousOn_epsteinDualRemainder hr₁ hr₂).mono Ioc_subset_Ioi_self)
    (integrableOn_epsteinDualRemainder_Ioc hr₁ hr₂) (fun w₀ ↦ ⟨fun t ↦
      K * (t ^ (w₀.re - 4) * Real.exp (-c / t)),
      (rpow_mul_exp_neg_div_integrableOn_Ioc (p := w₀.re - 4) hc).const_mul K,
      fun t ht w hw ↦ ?_⟩)
  have hwre : w₀.re - 1 ≤ w.re := by
    have hre : |w.re - w₀.re| < 1 := by
      calc |w.re - w₀.re| = |(w - w₀).re| := by simp
        _ ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
        _ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    linarith [(abs_lt.mp hre).1]
  have hrpow : t ^ (w.re - 1) ≤ t ^ (w₀.re - 2) :=
    Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  have hlog : |Real.log t| ≤ t ^ (-1 : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos ht.1.le ht.2), ← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr ht.1)).trans ?_
    rw [Real.rpow_neg_one]; linarith
  calc
    t ^ (w.re - 1) * |Real.log t| * ‖epsteinDualRemainder r₁ r₂ t‖
        ≤ t ^ (w₀.re - 2) * t ^ (-1 : ℝ) * (K * (t ^ (-1 : ℝ) * Real.exp (-c / t))) :=
          mul_le_mul (mul_le_mul hrpow hlog (abs_nonneg _) (Real.rpow_pos_of_pos ht.1 _).le)
            (hbd t ht) (norm_nonneg _) (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le
              (Real.rpow_pos_of_pos ht.1 _).le)
    _ = K * (t ^ (w₀.re - 2) * t ^ (-1 : ℝ) * t ^ (-1 : ℝ) * Real.exp (-c / t)) := by ring
    _ = K * (t ^ (w₀.re - 4) * Real.exp (-c / t)) := by
        rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; ring_nf

private lemma integrableOn_rpow_mul_exp_neg_Ioi_one {p c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-c * t)) (Set.Ioi 1) := by
  let q : ℝ := max p 0 + 1
  have hbase : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1) * Real.exp (-(c * t))) (Set.Ioi 1) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < q) hc).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)
  refine hbase.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (Real.continuousAt_rpow_const t p (Or.inl (zero_lt_one.trans ht).ne')).comp continuousAt_id
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _).le
      (Real.exp_pos _).le), neg_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht.le
      (by dsimp [q]; linarith [le_max_left p 0])) (Real.exp_pos _).le

private lemma thetaPos_mul_bound_on_Ioi {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ K ≥ 0, ∀ t ∈ Set.Ioi (1 : ℝ),
      thetaPos r₁ t * thetaPos r₂ t ≤ K * Real.exp (-(r₁ + r₂) * t) := by
  let C₁ : ℝ := (1 - Real.exp (-r₁))⁻¹
  let C₂ : ℝ := (1 - Real.exp (-r₂))⁻¹
  have hC₁ : 0 ≤ C₁ := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  have hC₂ : 0 ≤ C₂ := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun t (ht : 1 < t) ↦ ?_⟩
  calc
    thetaPos r₁ t * thetaPos r₂ t
        ≤ (C₁ * Real.exp (-r₁ * t)) * (C₂ * Real.exp (-r₂ * t)) :=
          mul_le_mul (thetaPos_le_exp_on_Ici hr₁ ht.le) (thetaPos_le_exp_on_Ici hr₂ ht.le)
            (thetaPos_nonneg _ _) (by positivity)
    _ = C₁ * C₂ * (Real.exp (-r₁ * t) * Real.exp (-r₂ * t)) := by ring
    _ = C₁ * C₂ * Real.exp (-(r₁ + r₂) * t) := by rw [← Real.exp_add]; ring_nf

private lemma integrableOn_thetaPos_mul_Ioi {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (w : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ))
      (Set.Ioi 1) := by
  obtain ⟨K, hK, hbd⟩ := thetaPos_mul_bound_on_Ioi hr₁ hr₂
  refine ((integrableOn_rpow_mul_exp_neg_Ioi_one (p := w.re - 1)
    (add_pos hr₁ hr₂)).const_mul K).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (continuousOn_of_forall_continuousAt fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (w - 1)
        (Or.inr (zero_lt_one.trans ht).ne')).comp continuousAt_id).mul
      (Complex.continuous_ofReal.comp_continuousOn (((continuousOn_thetaPos hr₁).mul
        (continuousOn_thetaPos hr₂)).mono (Set.Ioi_subset_Ioi zero_le_one)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (thetaPos_nonneg _ _) (thetaPos_nonneg _ _))]
    refine (mul_le_mul_of_nonneg_left (hbd t ht) (Real.rpow_pos_of_pos ht0 _).le).trans_eq ?_
    simp only [Complex.sub_re, Complex.one_re]; ring

private lemma differentiable_thetaPos_mul_Ioi {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Differentiable ℂ fun w : ℂ ↦
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) := by
  obtain ⟨K, hK, hbd⟩ := thetaPos_mul_bound_on_Ioi hr₁ hr₂
  refine differentiable_integral_cpow_mul measurableSet_Ioi (fun _ ht ↦ zero_lt_one.trans ht)
    (((continuousOn_thetaPos hr₁).mul (continuousOn_thetaPos hr₂)).mono
      (Set.Ioi_subset_Ioi zero_le_one))
    (integrableOn_thetaPos_mul_Ioi hr₁ hr₂) (fun w₀ ↦ ⟨fun t ↦
      K * (t ^ (w₀.re + 1) * Real.exp (-(r₁ + r₂) * t)),
      (integrableOn_rpow_mul_exp_neg_Ioi_one (p := w₀.re + 1) (add_pos hr₁ hr₂)).const_mul K,
      fun t (ht : 1 < t) w hw ↦ ?_⟩)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hwre : w.re ≤ w₀.re + 1 := by
    have hre : |w.re - w₀.re| < 1 := by
      calc |w.re - w₀.re| = |(w - w₀).re| := by simp
        _ ≤ ‖w - w₀‖ := Complex.abs_re_le_norm _
        _ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    linarith [(abs_lt.mp hre).2]
  have hrpow : t ^ (w.re - 1) ≤ t ^ w₀.re := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
  have hlog : |Real.log t| ≤ t ^ (1 : ℝ) := by
    rw [abs_of_nonneg (Real.log_nonneg ht.le), Real.rpow_one]
    exact Real.log_le_self ht0.le
  calc
    t ^ (w.re - 1) * |Real.log t| * ‖thetaPos r₁ t * thetaPos r₂ t‖
        = t ^ (w.re - 1) * |Real.log t| * (thetaPos r₁ t * thetaPos r₂ t) := by
          rw [Real.norm_of_nonneg (mul_nonneg (thetaPos_nonneg _ _) (thetaPos_nonneg _ _))]
    _ ≤ t ^ w₀.re * t ^ (1 : ℝ) * (K * Real.exp (-(r₁ + r₂) * t)) :=
        mul_le_mul (mul_le_mul hrpow hlog (abs_nonneg _) (Real.rpow_pos_of_pos ht0 _).le)
          (hbd t ht) (mul_nonneg (thetaPos_nonneg _ _) (thetaPos_nonneg _ _))
          (mul_nonneg (Real.rpow_pos_of_pos ht0 _).le (Real.rpow_pos_of_pos ht0 _).le)
    _ = K * (t ^ w₀.re * t ^ (1 : ℝ) * Real.exp (-(r₁ + r₂) * t)) := by ring
    _ = K * (t ^ (w₀.re + 1) * Real.exp (-(r₁ + r₂) * t)) := by rw [← Real.rpow_add ht0]

private lemma cpow_mul_thetaPos_mul_eq {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (ht : 0 < t) (w : ℂ) :
    (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) =
      (t : ℂ) ^ (w - 1) * (1 / 4 : ℂ) +
        (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ) * (t : ℂ) ^ (w - 2) -
        ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
          (4 * Real.sqrt (r₁ * r₂)) : ℂ) * (t : ℂ) ^ (w - 3 / 2) +
        (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ) := by
  have h1' : (t : ℂ) ^ (w - 1) * ((t⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (w - 2) := by
    rw [Complex.ofReal_inv, ← Complex.cpow_neg_one (t : ℂ),
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
    ring_nf
  have h2' : (t : ℂ) ^ (w - 1) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (w - 3 / 2) := by
    have hsq : (((Real.sqrt t)⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (-1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, Complex.ofReal_cpow ht.le]; norm_num
    rw [hsq, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]; ring_nf
  rw [thetaPos_mul_thetaPos_poisson hr₁ hr₂ ht]
  push_cast
  calc
    (t : ℂ) ^ (w - 1) * (1 / 4 + ↑Real.pi / (4 * ↑t * ↑(Real.sqrt (r₁ * r₂))) -
        ↑(Real.sqrt Real.pi) * (↑(Real.sqrt r₁) + ↑(Real.sqrt r₂)) /
          (4 * ↑(Real.sqrt t) * ↑(Real.sqrt (r₁ * r₂))) +
        ↑(epsteinDualRemainder r₁ r₂ t))
        = (t : ℂ) ^ (w - 1) * (1 / 4 : ℂ) +
            (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ) * ((t : ℂ) ^ (w - 1) * ((t⁻¹ : ℝ) : ℂ)) -
            ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
              (4 * Real.sqrt (r₁ * r₂)) : ℂ) *
              ((t : ℂ) ^ (w - 1) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ)) +
            (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ) := by
          push_cast; ring
    _ = _ := by rw [h1', h2']

private lemma integrableOn_Ioc_cpow {a : ℂ} (ha : -1 < a.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ a) (Set.Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' ha)

private lemma integral_Ioc_cpow {a : ℂ} (ha : -1 < a.re) :
    ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ a = 1 / (a + 1) := by
  have ha0 : a + 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl ha)]
  simp [Complex.zero_cpow ha0]

/-- Agreement of the meromorphic continuation `zetaPCont` with `zetaPSeries` in the region
of absolute convergence `Re(s * z) > 1`. -/
theorem zetaPCont_eq_zetaPSeries {l r₁ r₂ z : ℝ} {s : ℂ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) (hs : 1 < (s * z).re) :
    zetaPCont l r₁ r₂ z s = zetaPSeries l r₁ r₂ z s := by
  rw [zetaPSeries_eq_mellin hl hr₁ hr₂ hz hs, zetaPCont_def, epsteinCompletedCont_def]
  set w : ℂ := s * (z : ℂ)
  have hw0 : -1 < (w - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith [hs]
  have hw1 : -1 < (w - 2).re := by simp only [Complex.sub_re]; norm_num; linarith [hs]
  have hw2 : -1 < (w - 3 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re]; norm_num; linarith [hs]
  let c₁ : ℂ := (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ)
  let c₂ : ℂ := ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
    (4 * Real.sqrt (r₁ * r₂)) : ℂ)
  let f0 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) * (1 / 4 : ℂ)
  let f1 : ℝ → ℂ := fun t ↦ c₁ * (t : ℂ) ^ (w - 2)
  let f2 : ℝ → ℂ := fun t ↦ c₂ * (t : ℂ) ^ (w - 3 / 2)
  let f3 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ)
  have hi0 : IntegrableOn f0 (Set.Ioc 0 1) := (integrableOn_Ioc_cpow hw0).mul_const _
  have hi1 : IntegrableOn f1 (Set.Ioc 0 1) := (integrableOn_Ioc_cpow hw1).const_mul _
  have hi2 : IntegrableOn f2 (Set.Ioc 0 1) := (integrableOn_Ioc_cpow hw2).const_mul _
  have hi3 : IntegrableOn f3 (Set.Ioc 0 1) := integrableOn_epsteinDualRemainder_Ioc hr₁ hr₂ w
  have heq_Ioc : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ))
      (fun t : ℝ ↦ f0 t + f1 t - f2 t + f3 t) (Set.Ioc 0 1) := fun t ht ↦
    cpow_mul_thetaPos_mul_eq hr₁ hr₂ ht.1 w
  have hIoc_int : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ))
      (Set.Ioc 0 1) :=
    ((hi0.add hi1).sub hi2).add hi3 |>.congr_fun (fun t ht ↦ (heq_Ioc ht).symm) measurableSet_Ioc
  have hIoc_val : ∫ t in Set.Ioc (0 : ℝ) 1,
      (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ) =
      (1 / 4 : ℂ) / w + c₁ / (w - 1) - c₂ / (w - 1 / 2) + ∫ t in Set.Ioc (0 : ℝ) 1, f3 t := by
    rw [setIntegral_congr_fun measurableSet_Ioc heq_Ioc,
      integral_add (f := fun t ↦ f0 t + f1 t - f2 t) (g := f3) ((hi0.add hi1).sub hi2) hi3,
      integral_sub (f := fun t ↦ f0 t + f1 t) (g := f2) (hi0.add hi1) hi2,
      integral_add (f := f0) (g := f1) hi0 hi1]
    simp only [f0, f1, f2, integral_mul_const, integral_const_mul,
      integral_Ioc_cpow hw0, integral_Ioc_cpow hw1, integral_Ioc_cpow hw2]
    ring
  have hunion := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    hIoc_int (integrableOn_thetaPos_mul_Ioi hr₁ hr₂ w)
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hunion
  congr 1
  rw [hunion, hIoc_val]

/-- Analyticity of the completed Epstein zeta function `epsteinCompletedCont` away from its
simple poles `0`, `1/2`, and `1`. -/
theorem analyticAt_epsteinCompletedCont {r₁ r₂ : ℝ} {w : ℂ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw2 : w ≠ 1 / 2) :
    AnalyticAt ℂ (epsteinCompletedCont r₁ r₂) w := by
  have hfun : epsteinCompletedCont r₁ r₂ = fun z ↦
      (1 / 4 : ℂ) / z + (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (z - 1) -
        ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
          (4 * Real.sqrt (r₁ * r₂)) : ℂ) / (z - 1 / 2) +
        (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (z - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ)) +
        (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (z - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ)) :=
    funext (epsteinCompletedCont_def r₁ r₂)
  rw [hfun]
  exact ((((analyticAt_const.div analyticAt_id hw0).add
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw1))).sub
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hw2))).add
    ((differentiable_epsteinDualRemainder_Ioc hr₁ hr₂).analyticAt w)).add
    ((differentiable_thetaPos_mul_Ioi hr₁ hr₂).analyticAt w)

/-- Analyticity of `zetaPCont` away from the polar points `s * z ∈ {0, 1/2, 1}`. -/
theorem analyticAt_zetaPCont {l r₁ r₂ z : ℝ} {s : ℂ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (_hz : 0 < z)
    (hw0 : s * z ≠ 0) (hw1 : s * z ≠ 1) (hw2 : s * z ≠ 1 / 2) :
    AnalyticAt ℂ (zetaPCont l r₁ r₂ z) s := by
  have hfun : zetaPCont l r₁ r₂ z = fun u : ℂ ↦
      (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * u) * (Complex.Gamma (u * z))⁻¹ *
        epsteinCompletedCont r₁ r₂ (u * z) :=
    funext (zetaPCont_def l r₁ r₂ z)
  rw [hfun]
  have hcpow : Differentiable ℂ (fun u : ℂ ↦ (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * u)) := fun u ↦
    ((differentiable_id u).const_mul _).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hl.ne'))
  have hgam : Differentiable ℂ (fun u : ℂ ↦ (Complex.Gamma (u * z))⁻¹) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.mul_const _)
  have hep : AnalyticAt ℂ (fun u : ℂ ↦ epsteinCompletedCont r₁ r₂ (u * z)) s :=
    (analyticAt_epsteinCompletedCont hr₁ hr₂ hw0 hw1 hw2).comp
      (f := fun u : ℂ ↦ u * (z : ℂ)) (analyticAt_id.mul analyticAt_const)
  exact ((hcpow.analyticAt s).mul (hgam.analyticAt s)).mul hep

/-- Left-half-plane Mellin representation of `epsteinCompletedCont` in terms of the dual
remainder integral for `Re(w) < 0`. -/
theorem epsteinCompletedCont_eq_integral_remainder {r₁ r₂ : ℝ} {w : ℂ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hw : w.re < 0) :
    epsteinCompletedCont r₁ r₂ w =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ) := by
  rw [epsteinCompletedCont_def]
  have hw0 : (w - 1).re < -1 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hw1 : (w - 2).re < -1 := by simp only [Complex.sub_re]; norm_num; linarith
  have hw2 : (w - 3 / 2).re < -1 := by
    simp only [Complex.sub_re, Complex.div_ofNat_re]; norm_num; linarith
  let c₁ : ℂ := (Real.pi / (4 * Real.sqrt (r₁ * r₂)) : ℂ)
  let c₂ : ℂ := ((Real.sqrt Real.pi * (Real.sqrt r₁ + Real.sqrt r₂)) /
    (4 * Real.sqrt (r₁ * r₂)) : ℂ)
  let f0 : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) * (1 / 4 : ℂ)
  let f1 : ℝ → ℂ := fun t ↦ c₁ * (t : ℂ) ^ (w - 2)
  let f2 : ℝ → ℂ := fun t ↦ c₂ * (t : ℂ) ^ (w - 3 / 2)
  let ftot : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (w - 1) * ((thetaPos r₁ t * thetaPos r₂ t : ℝ) : ℂ)
  have hi_tot : IntegrableOn ftot (Set.Ioi 1) := integrableOn_thetaPos_mul_Ioi hr₁ hr₂ w
  have hi0 : IntegrableOn f0 (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hw0 zero_lt_one).mul_const _
  have hi1 : IntegrableOn f1 (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hw1 zero_lt_one).const_mul _
  have hi2 : IntegrableOn f2 (Set.Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hw2 zero_lt_one).const_mul _
  have heq_Ioi : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ))
      (fun t : ℝ ↦ ftot t - (f0 t + f1 t - f2 t)) (Set.Ioi 1) := fun t (ht : 1 < t) ↦ by
    dsimp only [ftot, f0, f1, f2, c₁, c₂]
    rw [cpow_mul_thetaPos_mul_eq hr₁ hr₂ (zero_lt_one.trans ht) w]
    ring
  have hrem_Ioi : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ)) (Set.Ioi 1) :=
    (hi_tot.sub ((hi0.add hi1).sub hi2)).congr_fun (fun t ht ↦ (heq_Ioi ht).symm) measurableSet_Ioi
  have hrem_Ioi_val : ∫ t in Set.Ioi (1 : ℝ),
      (t : ℂ) ^ (w - 1) * (epsteinDualRemainder r₁ r₂ t : ℂ) =
      (∫ t in Set.Ioi (1 : ℝ), ftot t) + (1 / 4 : ℂ) / w + c₁ / (w - 1) - c₂ / (w - 1 / 2) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
      integral_sub (f := ftot) (g := fun t ↦ f0 t + f1 t - f2 t) hi_tot ((hi0.add hi1).sub hi2),
      integral_sub (f := fun t ↦ f0 t + f1 t) (g := f2) (hi0.add hi1) hi2,
      integral_add (f := f0) (g := f1) hi0 hi1]
    simp only [f0, f1, f2, integral_mul_const, integral_const_mul,
      integral_Ioi_cpow_of_lt hw0 zero_lt_one, integral_Ioi_cpow_of_lt hw1 zero_lt_one,
      integral_Ioi_cpow_of_lt hw2 zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    ring
  have hunion := MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_epsteinDualRemainder_Ioc hr₁ hr₂ w) hrem_Ioi
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one, hrem_Ioi_val] at hunion
  rw [hunion]
  dsimp [ftot, c₁, c₂]
  ring

/-! ## Evaluation at `s = -1/2` and Even-`z` Vanishing (Eq. 3.5) -/

/-- For real `x > 1`, `riemannZeta (x : ℂ)` has zero imaginary part. -/
theorem riemannZeta_ofReal_im_eq_zero {x : ℝ} (hx : 1 < x) :
    (riemannZeta (x : ℂ)).im = 0 := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx']
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (x : ℂ) =
      ((1 / ((n + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) := fun n ↦ by
    rw [← Nat.cast_add_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_one, ← Complex.ofReal_div]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_im]

/-- For real `x > 1`, `riemannZeta (x : ℂ)` has strictly positive real part. -/
theorem riemannZeta_ofReal_pos {x : ℝ} (hx : 1 < x) :
    0 < (riemannZeta (x : ℂ)).re := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx']
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (x : ℂ) =
      ((1 / ((n + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) := fun n ↦ by
    rw [← Nat.cast_add_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.ofReal_one, ← Complex.ofReal_div]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hsum : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ x :=
    (summable_nat_add_one_rpow_neg hx).congr fun n ↦ by
      rw [one_div, Real.rpow_neg (Nat.cast_nonneg _)]
  exact hsum.tsum_pos (fun _ ↦ by positivity) 0 (by norm_num)

private lemma integrable_tsum_of_summable_integral_norm {ι α : Type*}
    [MeasurableSpace α] {μ : Measure α} [Countable ι]
    {F : ι → α → ℝ} (hF_int : ∀ i, Integrable (F i) μ)
    (hF_sum : Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
    Integrable (fun a ↦ ∑' i, F i a) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i ↦ (hF_int i).1), ?_⟩
  rw [HasFiniteIntegral]
  have h1 : (∫⁻ a, ‖∑' i, F i a‖ₑ ∂μ) ≤ ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ :=
    lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
  have h2 : ∫⁻ a, ∑' i, ‖F i a‖ₑ ∂μ = ∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ :=
    MeasureTheory.lintegral_tsum fun i ↦ (hF_int i).1.eNorm
  have h3 : (∑' i, ∫⁻ a, ‖F i a‖ₑ ∂μ) < ⊤ := by
    have hcoe : ∀ i : ι, ∫⁻ a, ‖F i a‖ₑ ∂μ = ‖∫ a, ‖F i a‖ ∂μ‖ₑ := fun i ↦ by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF_int i), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [hcoe]
    exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2
      (NNReal.summable_coe.1 hF_sum.abs))
  exact h1.trans_lt (h2 ▸ h3)

private lemma riemannZeta_ofReal_re_eq_tsum {x : ℝ} (hx : 1 < x) :
    (riemannZeta (x : ℂ)).re = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-x) := by
  have hx' : 1 < (x : ℂ).re := by simpa using hx
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hx']
  have hterm : ∀ n : ℕ, 1 / ((n : ℂ) + 1) ^ (x : ℂ) =
      ((((n + 1 : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := fun n ↦ by
    rw [← Nat.cast_add_one, ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), one_div, ← Complex.ofReal_inv,
      Real.rpow_neg (Nat.cast_nonneg _)]
  simp_rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma integral_Ioi_rpow_mul_thetaDualPos {a r : ℝ} (ha : 1 / 2 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(a + 1)) * thetaDualPos r t) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(a + 1)) * thetaDualPos r t =
        Real.pi ^ (-2 * a) * r ^ a * Real.Gamma a * (riemannZeta ((2 * a : ℝ) : ℂ)).re := by
  have ha0 : 0 < a := by linarith
  have h2a : 1 < 2 * a := by linarith
  let c : ℕ → ℝ := fun n ↦ Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / r
  have hc : ∀ n, 0 < c n := fun n ↦ by dsimp [c]; positivity
  let F : ℕ → ℝ → ℝ := fun n t ↦ t ^ (-(a + 1)) * Real.exp (-(c n / t))
  have hF_int : ∀ n, IntegrableOn (F n) (Set.Ioi 0) := fun n ↦
    TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha0 (hc n)
  have hF_eval : ∀ n, ∫ t in Set.Ioi (0 : ℝ), F n t =
      Real.pi ^ (-2 * a) * r ^ a * Real.Gamma a * ((n + 1 : ℕ) : ℝ) ^ (-2 * a) := fun n ↦ by
    rw [TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha0 (hc n)]
    dsimp [c]
    rw [one_div, inv_div, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (sq_nonneg Real.pi) (by positivity), ← Real.rpow_natCast Real.pi 2,
      ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, Nat.cast_ofNat,
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      show -2 * a = -(2 * a) by ring,
      Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (Nat.cast_nonneg _)]
    ring
  have hF_norm_sum : Summable fun n ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ := by
    have heq : (fun n ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        fun n ↦ Real.pi ^ (-2 * a) * r ^ a * Real.Gamma a * ((n + 1 : ℕ) : ℝ) ^ (-(2 * a)) := by
      ext n
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ = ∫ t in Set.Ioi (0 : ℝ), F n t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le)
      rw [hcongr, hF_eval n, show -(2 * a) = -2 * a by ring]
    rw [heq]
    exact (summable_nat_add_one_rpow_neg h2a).mul_left _
  have htsum_eq : ∀ t : ℝ, (∑' n, F n t) = t ^ (-(a + 1)) * thetaDualPos r t := fun t ↦ by
    rw [thetaDualPos_def, tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    dsimp [F, c]; congr 2; ring
  have hint : IntegrableOn (fun t ↦ t ^ (-(a + 1)) * thetaDualPos r t) (Set.Ioi 0) :=
    (integrable_tsum_of_summable_integral_norm hF_int hF_norm_sum).congr
      (Eventually.of_forall htsum_eq)
  refine ⟨hint, ?_⟩
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  simp_rw [htsum_eq, hF_eval, tsum_mul_left] at hswap
  rw [← hswap, riemannZeta_ofReal_re_eq_tsum h2a]
  congr 1
  refine tsum_congr fun n ↦ ?_
  ring_nf

private lemma integral_Ioi_rpow_mul_thetaDualPos_mul {a r₁ r₂ : ℝ} (ha : 1 < a)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(a + 1)) * (thetaDualPos r₁ t * thetaDualPos r₂ t))
      (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), t ^ (-(a + 1)) * (thetaDualPos r₁ t * thetaDualPos r₂ t) =
        Real.pi ^ (-2 * a) * (r₁ * r₂) ^ a * Real.Gamma a *
          ∑' p : ℕ × ℕ,
            (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-a) := by
  have ha0 : 0 < a := by linarith
  let c : ℕ × ℕ → ℝ := fun p ↦
    Real.pi ^ 2 * (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) / (r₁ * r₂)
  have hc : ∀ p, 0 < c p := fun p ↦ by dsimp [c]; positivity
  let F : ℕ × ℕ → ℝ → ℝ := fun p t ↦ t ^ (-(a + 1)) * Real.exp (-(c p / t))
  have hF_int : ∀ p, IntegrableOn (F p) (Set.Ioi 0) := fun p ↦
    TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi ha0 (hc p)
  have hF_eval : ∀ p : ℕ × ℕ, ∫ t in Set.Ioi (0 : ℝ), F p t =
      Real.pi ^ (-2 * a) * (r₁ * r₂) ^ a * Real.Gamma a *
        (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-a) := fun p ↦ by
    rw [TauCeti.integral_rpow_mul_exp_neg_div_Ioi ha0 (hc p)]
    dsimp [c]
    rw [one_div, inv_div, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (sq_nonneg Real.pi) (by positivity), ← Real.rpow_natCast Real.pi 2,
      Nat.cast_ofNat, ← Real.rpow_mul Real.pi_pos.le,
      show -2 * a = -(2 * a) by ring, Real.rpow_neg Real.pi_pos.le,
      Real.rpow_neg (by positivity)]
    ring
  have hF_norm_sum : Summable fun p ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖ := by
    have heq : (fun p ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖) = fun p ↦
        Real.pi ^ (-2 * a) * (r₁ * r₂) ^ a * Real.Gamma a *
          (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-a) := by
      ext p
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F p t‖ = ∫ t in Set.Ioi (0 : ℝ), F p t :=
        setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le)
      rw [hcongr, hF_eval p]
    rw [heq]
    exact (summable_epstein_real hr₂ hr₁ ha).mul_left _
  have htsum_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      (∑' p, F p t) = t ^ (-(a + 1)) * (thetaDualPos r₁ t * thetaDualPos r₂ t) := by
    intro t (ht : 0 < t)
    have h1 := summable_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos ht hr₁))
    have h2 := summable_exp_neg_mul_sq (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos ht hr₂))
    have hd1 : Summable fun n : ℕ ↦ Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r₁)) :=
      h1.congr fun n ↦ by congr 1; ring
    have hd2 : Summable fun n : ℕ ↦ Real.exp (-Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / (t * r₂)) :=
      h2.congr fun n ↦ by congr 1; ring
    have hd12 : Summable fun p : ℕ × ℕ ↦
        Real.exp (-Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2 / (t * r₁)) *
          Real.exp (-Real.pi ^ 2 * ((p.2 + 1 : ℕ) : ℝ) ^ 2 / (t * r₂)) :=
      hd1.mul_of_nonneg hd2 (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    rw [thetaDualPos_def, thetaDualPos_def, hd1.tsum_mul_tsum hd2 hd12, tsum_mul_left]
    congr 1
    refine tsum_congr fun p ↦ ?_
    dsimp [F, c]; rw [← Real.exp_add]; congr 2
    field_simp [ht.ne', hr₁.ne', hr₂.ne']; ring
  have hint : IntegrableOn
      (fun t ↦ t ^ (-(a + 1)) * (thetaDualPos r₁ t * thetaDualPos r₂ t)) (Set.Ioi 0) :=
    (integrable_tsum_of_summable_integral_norm hF_int hF_norm_sum).congr
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall htsum_eq))
  refine ⟨hint, ?_⟩
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  rw [setIntegral_congr_fun measurableSet_Ioi htsum_eq] at hswap
  simp_rw [hF_eval, tsum_mul_left] at hswap
  exact hswap.symm

private lemma integral_Ioi_rpow_mul_epsteinDualRemainder {r₁ r₂ z : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (-z / 2 - 1) * epsteinDualRemainder r₁ r₂ t =
      (1 / 2 : ℝ) *
        (Real.pi ^ (-z - 1) * Real.Gamma (1 + z / 2) * (riemannZeta (2 + z)).re *
            (r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₁) +
          2 * Real.pi ^ (-z - 1) * (r₁ * r₂) ^ ((1 + z) / 2) * Real.Gamma (1 + z / 2) *
            (∑' p : ℕ × ℕ,
              (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
          Real.pi ^ (-z - 1 / 2) * Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + z)).re *
            (r₁ ^ (z / 2) + r₂ ^ (z / 2))) := by
  obtain ⟨hi_1, he_1⟩ := integral_Ioi_rpow_mul_thetaDualPos (a := 1 + z / 2) (by linarith) hr₁
  obtain ⟨hi_2, he_2⟩ := integral_Ioi_rpow_mul_thetaDualPos (a := 1 + z / 2) (by linarith) hr₂
  obtain ⟨hi_12, he_12⟩ :=
    integral_Ioi_rpow_mul_thetaDualPos_mul (a := 1 + z / 2) (by linarith) hr₁ hr₂
  obtain ⟨hj_1, hej_1⟩ := integral_Ioi_rpow_mul_thetaDualPos (a := (1 + z) / 2) (by linarith) hr₁
  obtain ⟨hj_2, hej_2⟩ := integral_Ioi_rpow_mul_thetaDualPos (a := (1 + z) / 2) (by linarith) hr₂
  let A : ℝ := Real.pi / (2 * Real.sqrt (r₁ * r₂))
  let B : ℝ := Real.sqrt Real.pi / (2 * Real.sqrt r₁)
  let C : ℝ := Real.sqrt Real.pi / (2 * Real.sqrt r₂)
  let f1 : ℝ → ℝ := fun t ↦ A * (t ^ (-((1 + z / 2) + 1)) * thetaDualPos r₁ t)
  let f2 : ℝ → ℝ := fun t ↦ A * (t ^ (-((1 + z / 2) + 1)) * thetaDualPos r₂ t)
  let f12 : ℝ → ℝ := fun t ↦
    (2 * A) * (t ^ (-((1 + z / 2) + 1)) * (thetaDualPos r₁ t * thetaDualPos r₂ t))
  let g1 : ℝ → ℝ := fun t ↦ B * (t ^ (-(((1 + z) / 2) + 1)) * thetaDualPos r₁ t)
  let g2 : ℝ → ℝ := fun t ↦ C * (t ^ (-(((1 + z) / 2) + 1)) * thetaDualPos r₂ t)
  have heq_rem : Set.EqOn (fun t : ℝ ↦ t ^ (-z / 2 - 1) * epsteinDualRemainder r₁ r₂ t)
      (fun t : ℝ ↦ f1 t + f2 t + f12 t - (g1 t + g2 t)) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only [f1, f2, f12, g1, g2, A, B, C]
    rw [epsteinDualRemainder_def]
    have hinv : t ^ (-z / 2 - 1) * t⁻¹ = t ^ (-((1 + z / 2) + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
    have hsqrt : t ^ (-z / 2 - 1) * (Real.sqrt t)⁻¹ = t ^ (-(((1 + z) / 2) + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; ring_nf
    calc
      t ^ (-z / 2 - 1) * ((Real.pi / (2 * t * Real.sqrt (r₁ * r₂))) *
            (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t) -
          (Real.sqrt Real.pi / (2 * Real.sqrt t)) *
            (thetaDualPos r₁ t / Real.sqrt r₁ + thetaDualPos r₂ t / Real.sqrt r₂))
          = (Real.pi / (2 * Real.sqrt (r₁ * r₂))) * ((t ^ (-z / 2 - 1) * t⁻¹) *
              (thetaDualPos r₁ t + thetaDualPos r₂ t + 2 * thetaDualPos r₁ t * thetaDualPos r₂ t)) -
            (t ^ (-z / 2 - 1) * (Real.sqrt t)⁻¹) *
              ((Real.sqrt Real.pi / (2 * Real.sqrt r₁)) * thetaDualPos r₁ t +
                (Real.sqrt Real.pi / (2 * Real.sqrt r₂)) * thetaDualPos r₂ t) := by ring
      _ = _ := by rw [hinv, hsqrt]; ring
  have ha1 : IntegrableOn f1 (Set.Ioi 0) := hi_1.const_mul A
  have ha2 : IntegrableOn f2 (Set.Ioi 0) := hi_2.const_mul A
  have ha12 : IntegrableOn f12 (Set.Ioi 0) := hi_12.const_mul (2 * A)
  have hb1 : IntegrableOn g1 (Set.Ioi 0) := hj_1.const_mul B
  have hb2 : IntegrableOn g2 (Set.Ioi 0) := hj_2.const_mul C
  rw [setIntegral_congr_fun measurableSet_Ioi heq_rem,
    integral_sub (f := fun t ↦ f1 t + f2 t + f12 t) (g := fun t ↦ g1 t + g2 t)
      ((ha1.add ha2).add ha12) (hb1.add hb2),
    integral_add (f := fun t ↦ f1 t + f2 t) (g := f12) (ha1.add ha2) ha12,
    integral_add (f := f1) (g := f2) ha1 ha2, integral_add (f := g1) (g := g2) hb1 hb2]
  simp only [f1, f2, f12, g1, g2, integral_const_mul]
  rw [he_1, he_2, he_12, hej_1, hej_2]
  have h22 : ((2 * (1 + z / 2) : ℝ) : ℂ) = 2 + (z : ℂ) := by push_cast; ring
  have h21 : ((2 * ((1 + z) / 2) : ℝ) : ℂ) = 1 + (z : ℂ) := by push_cast; ring
  have hpi1 : Real.pi * Real.pi ^ (-2 * (1 + z / 2)) = Real.pi ^ (-z - 1) := by
    rw [← Real.rpow_one_add' Real.pi_pos.le (by linarith)]; congr 1; ring
  have hpi2 : Real.sqrt Real.pi * Real.pi ^ (-2 * ((1 + z) / 2)) = Real.pi ^ (-z - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
  have hr1a : r₁ ^ (1 + z / 2) / Real.sqrt (r₁ * r₂) = r₁ ^ ((1 + z) / 2) / Real.sqrt r₂ := by
    rw [Real.sqrt_mul hr₁.le, Real.sqrt_eq_rpow, div_mul_eq_div_div, ← Real.rpow_sub hr₁,
      show 1 + z / 2 - 1 / 2 = (1 + z) / 2 by ring]
  have hr2a : r₂ ^ (1 + z / 2) / Real.sqrt (r₁ * r₂) = r₂ ^ ((1 + z) / 2) / Real.sqrt r₁ := by
    rw [Real.sqrt_mul hr₁.le, mul_comm (Real.sqrt r₁), Real.sqrt_eq_rpow, div_mul_eq_div_div,
      ← Real.rpow_sub hr₂, show 1 + z / 2 - 1 / 2 = (1 + z) / 2 by ring]
  have hr12a : (r₁ * r₂) ^ (1 + z / 2) / Real.sqrt (r₁ * r₂) = (r₁ * r₂) ^ ((1 + z) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (mul_pos hr₁ hr₂)]; congr 1; ring
  have hr1b : r₁ ^ ((1 + z) / 2) / Real.sqrt r₁ = r₁ ^ (z / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hr₁]; congr 1; ring
  have hr2b : r₂ ^ ((1 + z) / 2) / Real.sqrt r₂ = r₂ ^ (z / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hr₂]; congr 1; ring
  have hsum_neg : ∀ p : ℕ × ℕ,
      (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-(1 + z / 2)) =
        (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2) :=
    fun p ↦ by congr 1; ring
  simp_rw [h22, h21, hsum_neg]
  dsimp [A, B, C]
  calc
    Real.pi / (2 * Real.sqrt (r₁ * r₂)) *
          (Real.pi ^ (-2 * (1 + z / 2)) * r₁ ^ (1 + z / 2) * Real.Gamma (1 + z / 2) *
            (riemannZeta (2 + ↑z)).re) +
        Real.pi / (2 * Real.sqrt (r₁ * r₂)) *
          (Real.pi ^ (-2 * (1 + z / 2)) * r₂ ^ (1 + z / 2) * Real.Gamma (1 + z / 2) *
            (riemannZeta (2 + ↑z)).re) +
        2 * (Real.pi / (2 * Real.sqrt (r₁ * r₂))) *
          (Real.pi ^ (-2 * (1 + z / 2)) * (r₁ * r₂) ^ (1 + z / 2) * Real.Gamma (1 + z / 2) *
            ∑' p : ℕ × ℕ,
              (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z / 2)) -
        (Real.sqrt Real.pi / (2 * Real.sqrt r₁) *
            (Real.pi ^ (-2 * ((1 + z) / 2)) * r₁ ^ ((1 + z) / 2) * Real.Gamma ((1 + z) / 2) *
              (riemannZeta (1 + ↑z)).re) +
          Real.sqrt Real.pi / (2 * Real.sqrt r₂) *
            (Real.pi ^ (-2 * ((1 + z) / 2)) * r₂ ^ ((1 + z) / 2) * Real.Gamma ((1 + z) / 2) *
              (riemannZeta (1 + ↑z)).re))
        = (1 / 2 : ℝ) *
            ((Real.pi * Real.pi ^ (-2 * (1 + z / 2))) * Real.Gamma (1 + z / 2) *
                (riemannZeta (2 + ↑z)).re *
                (r₁ ^ (1 + z / 2) / Real.sqrt (r₁ * r₂) +
                  r₂ ^ (1 + z / 2) / Real.sqrt (r₁ * r₂)) +
              2 * (Real.pi * Real.pi ^ (-2 * (1 + z / 2))) *
                ((r₁ * r₂) ^ (1 + z / 2) / Real.sqrt (r₁ * r₂)) * Real.Gamma (1 + z / 2) *
                ∑' p : ℕ × ℕ,
                  (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^
                    (-1 - z / 2) -
              (Real.sqrt Real.pi * Real.pi ^ (-2 * ((1 + z) / 2))) *
                Real.Gamma ((1 + z) / 2) * (riemannZeta (1 + ↑z)).re *
                (r₁ ^ ((1 + z) / 2) / Real.sqrt r₁ + r₂ ^ ((1 + z) / 2) / Real.sqrt r₂)) := by
          ring
    _ = _ := by rw [hpi1, hpi2, hr1a, hr2a, hr12a, hr1b, hr2b]

/-- Evaluation of `casimirEnergyZeroT` at `s = -1/2` in reflection-formula form (Eq. 3.5). -/
theorem casimirEnergyZeroT_eq_reflection {l r₁ r₂ z : ℝ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z) :
    casimirEnergyZeroT l r₁ r₂ z = casimirEnergyReflection l r₁ r₂ z := by
  have hwre : ((-z / 2 : ℝ) : ℂ).re < 0 := by rw [Complex.ofReal_re]; linarith
  have hep_re : epsteinCompletedCont r₁ r₂ (-1 / 2 * (z : ℂ)) =
      ((∫ t in Set.Ioi (0 : ℝ), t ^ (-z / 2 - 1) * epsteinDualRemainder r₁ r₂ t : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) * (z : ℂ) = ((-z / 2 : ℝ) : ℂ) by push_cast; ring,
      epsteinCompletedCont_eq_integral_remainder hr₁ hr₂ hwre]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
      integral_ofReal
    rw [show ((-z / 2 : ℝ) : ℂ) - 1 = ((-z / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
    rfl
  have hgam_inv : (Real.Gamma (-z / 2))⁻¹ =
      -Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / Real.pi := by
    have href := Real.Gamma_mul_Gamma_one_sub (-z / 2)
    rw [show 1 - -z / 2 = 1 + z / 2 by ring,
      show Real.pi * (-z / 2) = -(Real.pi * z / 2) by ring, Real.sin_neg, div_neg] at href
    by_cases hsin : Real.sin (Real.pi * z / 2) = 0
    · have h0 : Real.Gamma (-z / 2) = 0 := by
        rw [hsin, div_zero, neg_zero, mul_eq_zero] at href
        exact href.resolve_right (Real.Gamma_pos_of_pos (by linarith)).ne'
      rw [h0, inv_zero, hsin, neg_zero, zero_mul, zero_div]
    · have hG1 : Real.Gamma (1 + z / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hdiv : Real.Gamma (-z / 2) =
          -Real.pi / (Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2)) := by
        rw [eq_div_iff (mul_ne_zero hsin hG1)]
        calc
          Real.Gamma (-z / 2) * (Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2))
              = Real.sin (Real.pi * z / 2) * (Real.Gamma (-z / 2) * Real.Gamma (1 + z / 2)) := by
                ring
          _ = Real.sin (Real.pi * z / 2) * -(Real.pi / Real.sin (Real.pi * z / 2)) := by rw [href]
          _ = -Real.pi := by rw [mul_neg, mul_div_cancel₀ _ hsin]
      rw [hdiv, inv_div, div_neg]; ring
  have hlpow : (l : ℂ) ^ (-2 * ((z : ℂ) - 1) * (-1 / 2)) = ((l ^ (z - 1) : ℝ) : ℂ) := by
    rw [show (-2 * ((z : ℂ) - 1) * (-1 / 2)) = ((z - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow hl.le]
  have hgamC : (Complex.Gamma (-1 / 2 * (z : ℂ)))⁻¹ = (((Real.Gamma (-z / 2))⁻¹ : ℝ) : ℂ) := by
    rw [show (-1 / 2 : ℂ) * (z : ℂ) = ((-z / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.ofReal_inv]
  rw [casimirEnergyZeroT_def, zetaPCont_def, hlpow, hgamC, hep_re]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [integral_Ioi_rpow_mul_epsteinDualRemainder hr₁ hr₂ hz, hgam_inv, casimirEnergyReflection_def]
  ring

/-- Closed-form zero-temperature Casimir energy `casimirEnergyClosedForm` away from even
`z` poles (Eq. 3.5). -/
theorem casimirEnergyZeroT_eq_closedForm {l r₁ r₂ z : ℝ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hz : 0 < z)
    (heven : ∀ k : ℕ, z ≠ 2 * (k : ℝ)) :
    casimirEnergyZeroT l r₁ r₂ z = casimirEnergyClosedForm l r₁ r₂ z := by
  rw [casimirEnergyZeroT_eq_reflection hl hr₁ hr₂ hz, casimirEnergyReflection_def,
    casimirEnergyClosedForm_def]
  have hΓne : Real.Gamma (-z / 2) ≠ 0 := Real.Gamma_ne_zero fun m hm ↦ heven m (by linarith)
  have href := Real.Gamma_mul_Gamma_one_sub (-z / 2)
  rw [show 1 - -z / 2 = 1 + z / 2 by ring,
    show Real.pi * (-z / 2) = -(Real.pi * z / 2) by ring, Real.sin_neg, div_neg] at href
  have hsin : Real.sin (Real.pi * z / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, div_zero, neg_zero, mul_eq_zero] at href
    exact hΓne (href.resolve_right (Real.Gamma_pos_of_pos (by linarith)).ne')
  have href' : Real.Gamma (-z / 2) * (Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2)) =
      -Real.pi := by
    calc
      Real.Gamma (-z / 2) * (Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2))
          = Real.sin (Real.pi * z / 2) * (Real.Gamma (-z / 2) * Real.Gamma (1 + z / 2)) := by ring
      _ = Real.sin (Real.pi * z / 2) * -(Real.pi / Real.sin (Real.pi * z / 2)) := by rw [href]
      _ = -Real.pi := by rw [mul_neg, mul_div_cancel₀ _ hsin]
  have hpref : -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) /
      (4 * Real.pi)) = l ^ (z - 1) / (4 * Real.Gamma (-z / 2)) := by
    calc
      -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2) / (4 * Real.pi))
          = -(l ^ (z - 1) * Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2)) *
              Real.Gamma (-z / 2) / (4 * Real.pi * Real.Gamma (-z / 2)) := by
            rw [mul_div_mul_right _ _ hΓne]; ring
      _ = l ^ (z - 1) * (-(Real.Gamma (-z / 2) *
            (Real.sin (Real.pi * z / 2) * Real.Gamma (1 + z / 2)))) /
            (4 * Real.Gamma (-z / 2) * Real.pi) := by ring
      _ = l ^ (z - 1) * Real.pi / (4 * Real.Gamma (-z / 2) * Real.pi) := by rw [href', neg_neg]
      _ = l ^ (z - 1) / (4 * Real.Gamma (-z / 2)) := mul_div_mul_right _ _ Real.pi_ne_zero
  rw [hpref]

/-- Vanishing of the zero-temperature Casimir energy for every positive even integer `z = 2k`. -/
theorem casimirEnergyZeroT_even_eq_zero {l r₁ r₂ : ℝ} {k : ℕ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk : 1 ≤ k) :
    casimirEnergyZeroT l r₁ r₂ (2 * (k : ℝ)) = 0 := by
  have hz : 0 < 2 * (k : ℝ) := by positivity
  rw [casimirEnergyZeroT_eq_reflection hl hr₁ hr₂ hz, casimirEnergyReflection_def]
  have hsin : Real.sin (Real.pi * (2 * (k : ℝ)) / 2) = 0 := by
    rw [show Real.pi * (2 * (k : ℝ)) / 2 = (k : ℝ) * Real.pi by ring]
    exact Real.sin_nat_mul_pi k
  rw [hsin, mul_zero, zero_mul, zero_div, neg_zero, zero_mul]

/-- Continuity limit `casimirEnergyZeroT l r₁ r₂ z' → 0` as `z' → 2k` for positive integers `k`. -/
theorem tendsto_casimirEnergyZeroT_even {l r₁ r₂ : ℝ} {k : ℕ}
    (hl : 0 < l) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hk : 1 ≤ k) :
    Filter.Tendsto (fun z' : ℝ ↦ casimirEnergyZeroT l r₁ r₂ z')
      (nhds (2 * (k : ℝ))) (nhds 0) := by
  let z₀ : ℝ := 2 * (k : ℝ)
  have hz₀ : 0 < z₀ := by dsimp [z₀]; positivity
  have hev : (fun z' : ℝ ↦ casimirEnergyZeroT l r₁ r₂ z') =ᶠ[nhds z₀]
      (fun z' : ℝ ↦ casimirEnergyReflection l r₁ r₂ z') := by
    filter_upwards [Ioi_mem_nhds hz₀] with z' hz'
    exact casimirEnergyZeroT_eq_reflection hl hr₁ hr₂ hz'
  refine Filter.Tendsto.congr' hev.symm ?_
  have hzero : casimirEnergyReflection l r₁ r₂ z₀ = 0 := by
    rw [← casimirEnergyZeroT_eq_reflection hl hr₁ hr₂ hz₀]
    exact casimirEnergyZeroT_even_eq_zero hl hr₁ hr₂ hk
  rw [← hzero]
  refine ContinuousAt.tendsto ?_
  rw [show casimirEnergyReflection l r₁ r₂ = fun z' : ℝ ↦
      -(l ^ (z' - 1) * Real.sin (Real.pi * z' / 2) * Real.Gamma (1 + z' / 2) / (4 * Real.pi)) *
        (Real.pi ^ (-z' - 1) * Real.Gamma (1 + z' / 2) * (riemannZeta (2 + z')).re *
            (r₁ ^ ((1 + z') / 2) / Real.sqrt r₂ + r₂ ^ ((1 + z') / 2) / Real.sqrt r₁) +
          2 * Real.pi ^ (-z' - 1) * (r₁ * r₂) ^ ((1 + z') / 2) * Real.Gamma (1 + z' / 2) *
            (∑' p : ℕ × ℕ,
              (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z' / 2)) -
          Real.pi ^ (-z' - 1 / 2) * Real.Gamma ((1 + z') / 2) * (riemannZeta (1 + z')).re *
            (r₁ ^ (z' / 2) + r₂ ^ (z' / 2))) from funext (casimirEnergyReflection_def l r₁ r₂)]
  have hG1 : ContinuousAt (fun z' : ℝ ↦ Real.Gamma (1 + z' / 2)) z₀ :=
    (Real.differentiableAt_Gamma fun m hm ↦ by linarith).continuousAt.comp
      (f := fun z' : ℝ ↦ 1 + z' / 2) (continuousAt_const.add (continuousAt_id.div_const 2))
  have hG2 : ContinuousAt (fun z' : ℝ ↦ Real.Gamma ((1 + z') / 2)) z₀ :=
    (Real.differentiableAt_Gamma fun m hm ↦ by linarith).continuousAt.comp
      (f := fun z' : ℝ ↦ (1 + z') / 2) ((continuousAt_const.add continuousAt_id).div_const 2)
  have hz2 : ContinuousAt (fun z' : ℝ ↦ (riemannZeta (2 + z')).re) z₀ := by
    have hne : (2 : ℂ) + (z₀ : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re] at this
      norm_num at this
      linarith
    exact Complex.continuous_re.continuousAt.comp
      (f := fun z' : ℝ ↦ riemannZeta ((2 : ℂ) + (z' : ℂ)))
      ((differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun z' : ℝ ↦ (2 : ℂ) + (z' : ℂ))
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt))
  have hz1 : ContinuousAt (fun z' : ℝ ↦ (riemannZeta (1 + z')).re) z₀ := by
    have hne : (1 : ℂ) + (z₀ : ℂ) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re] at this
      linarith
    exact Complex.continuous_re.continuousAt.comp
      (f := fun z' : ℝ ↦ riemannZeta ((1 : ℂ) + (z' : ℂ)))
      ((differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun z' : ℝ ↦ (1 : ℂ) + (z' : ℂ))
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt))
  have htsum : ContinuousAt (fun z' : ℝ ↦ ∑' p : ℕ × ℕ,
      (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z' / 2)) z₀ := by
    have hk1 : (1 : ℝ) < z₀ := by
      have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp [z₀]; linarith
    let u : ℕ × ℕ → ℝ := fun p ↦
      (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-3 / 2 : ℝ) +
        (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - (z₀ + 1) / 2)
    have hu : Summable u :=
      ((summable_epstein_dual_sum hr₁ hr₂ zero_lt_one).congr fun _ ↦ by ring_nf).add
        (summable_epstein_dual_sum hr₁ hr₂ (by positivity : 0 < z₀ + 1))
    have hcontOn : ContinuousOn (fun z' : ℝ ↦ ∑' p : ℕ × ℕ,
        (r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2) ^ (-1 - z' / 2))
        (Set.Icc 1 (z₀ + 1)) := by
      refine continuousOn_tsum (fun p ↦ (Continuous.rpow continuous_const (by fun_prop)
        fun _ ↦ Or.inl (by positivity)).continuousOn) hu (fun p z' hz' ↦ ?_)
      set x : ℝ := r₂ * ((p.1 + 1 : ℕ) : ℝ) ^ 2 + r₁ * ((p.2 + 1 : ℕ) : ℝ) ^ 2
      have hx : 0 < x := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le]
      rcases le_total 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hz'.1])).trans
          (le_add_of_nonneg_right (Real.rpow_pos_of_pos hx _).le)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith [hz'.2])).trans
          (le_add_of_nonneg_left (Real.rpow_pos_of_pos hx _).le)
    exact hcontOn.continuousAt (Icc_mem_nhds hk1 (by linarith))
  have hcpow : ∀ {c : ℝ} (_ : 0 < c) {e : ℝ → ℝ}, Continuous e →
      ContinuousAt (fun z' : ℝ ↦ c ^ e z') z₀ := fun {c} hc {e} he ↦
    (Continuous.rpow continuous_const he fun _ ↦ Or.inl hc.ne').continuousAt
  refine ((((hcpow hl (by fun_prop)).mul (by fun_prop)).mul hG1).div_const _).neg.mul ?_
  refine (((((hcpow Real.pi_pos (by fun_prop)).mul hG1).mul hz2).mul
    (((hcpow hr₁ (by fun_prop)).div_const _).add ((hcpow hr₂ (by fun_prop)).div_const _))).add
    ((((continuousAt_const.mul (hcpow Real.pi_pos (by fun_prop))).mul
      (hcpow (mul_pos hr₁ hr₂) (by fun_prop))).mul hG1).mul htsum)).sub
    (((hcpow Real.pi_pos (by fun_prop)).mul hG2).mul hz1 |>.mul
      ((hcpow hr₁ (by fun_prop)).add (hcpow hr₂ (by fun_prop))))

end Papers.arxiv_2312_01997
