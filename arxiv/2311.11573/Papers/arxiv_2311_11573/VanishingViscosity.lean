module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carina Geldhauser, Michael Herrmann, Dirk
   Janßen, "Traveling phase interfaces in viscous forward-backward diffusion equations",
   arXiv:2311.11573, https://arxiv.org/abs/2311.11573, DOI:
   https://doi.org/10.1007/s10884-024-10382-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2311_11573.Existence
public import Papers.arxiv_2311_11573.Model

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Vanishing-Viscosity Limit and Sharp-Interface Compatibility

Formalizes the vanishing-viscosity ($\nu \to 0^+$) asymptotics and convergence of the relevant
traveling-wave subfamily, the pointwise and measure-sense limits of
$V = \mathrm{d}U/\mathrm{d}X$, and compatibility with the hysteretic sharp-interface free-boundary
model (`Main result` part 2) for Carina Geldhauser, Michael Herrmann, and Dirk Janßen, *Traveling
phase interfaces in viscous forward-backward diffusion equations* (`arXiv:2311.11573v1`,
`paper.tex`, lines 553–559 and 1015–1248).

## Main declarations

* Spinodal amplitudes: `coeffDMinus_asymp_nu`, `coeffDPlus_asymp_nu`,
  `tendsto_coeffDMinus_nu`, `tendsto_coeffDPlus_nu`.
* Interface half-width:
  `relevantXi_le_kappa_div_eta`, `tendsto_relevantXi_nu`, `exp_two_muMinus_relevantXi_asymp_nu`,
  `exp_lambdaPlus_relevantXi_asymp_nu`, `exp_two_muPlus_relevantXi_asymp_nu`, `relevantXi_asymp_nu`.
* Derivative limits: `relevantCMinus`, `relevantCPlus`, `relevantCPlus_asymp_nu`,
  `relevantCMinus_boundaryMass_asymp_nu`, `tendsto_relevantWaveDeriv_of_neg_nu`,
  `tendsto_relevantCMinus_exp_of_pos_nu`, `tendsto_relevantWaveDeriv_of_pos_nu`,
  `vanishingViscosityLimitDeriv`, `tendsto_integral_spinodal_relevantWaveDeriv`,
  `tendsto_integral_Ici_relevantCMinus_exp`, `tendsto_integral_relevantWaveDeriv_mul`.
* Limit profile and hysteretic compatibility:
  `vanishingViscosityLimitProfile`, `vanishingViscosity_limit_relevantWave`,
  `vanishingViscosityLimitPressure`, `isHystereticSharpInterfaceSol_vanishingViscosityLimit`,
  `isHystereticSharpInterfaceSol_reflectBoth_vanishingViscosityLimit`.

## Source correspondence

* Lines 1079–1202.
* Lines 553–559 & 1220–1248 (`Main result` part 2, hysteretic free-boundary compatibility).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Asymptotic Helpers and Spinodal Amplitude Expansions -/

private lemma eventually_Ioo_nhdsGT {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ν in nhdsWithin (0 : ℝ) (Set.Ioi 0), ν ∈ Set.Ioo 0 δ := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ν h0 h1
  exact ⟨h0, h1⟩

private lemma tendsto_exp_comp {g : ℝ → ℝ} {a : ℝ} {l : Filter ℝ} (hg : Tendsto g l (nhds a)) :
    Tendsto (fun x ↦ Real.exp (g x)) l (nhds (Real.exp a)) :=
  (Real.continuous_exp.tendsto a).comp hg

private lemma tendsto_sq_nhdsGT : Tendsto (fun ν : ℝ ↦ ν ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  by simpa using tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 2).tendsto (0 : ℝ))

private lemma tendsto_sq_abs_log :
    Tendsto (fun ν : ℝ ↦ ν ^ 2 * |Real.log ν|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id'.tendsto 0))
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_Ioo_nhdsGT zero_lt_one] with ν ⟨hν0, hν1⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hν0); rw [Real.log_inv] at h
  rw [abs_of_neg (Real.log_neg hν0 hν1)]
  exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ν)).trans_eq (by field_simp)

private lemma isBigO_sq_abs_log :
    (fun ν : ℝ ↦ ν ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_Ioo_nhdsGT (Real.exp_pos (-1))] with ν ⟨hν0, hνe⟩
  have hlog : Real.log ν < -1 := by simpa using Real.log_lt_log hν0 hνe
  rw [Real.norm_of_nonneg (sq_nonneg ν), Real.norm_of_nonneg (by positivity), one_mul]
  exact le_mul_of_one_le_right (sq_nonneg ν) (by rw [abs_of_neg (by linarith)]; linarith)

private lemma tendsto_of_sub_isBigO {f φ : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (hφ : Tendsto φ l (nhds 0)) (hf : (fun x ↦ f x - a) =O[l] φ) : Tendsto f l (nhds a) := by
  simpa using (hf.trans_tendsto hφ).add_const a

private lemma isBigO_one_of_sub {f φ : ℝ → ℝ} {a : ℝ} {l : Filter ℝ}
    (hφ : Tendsto φ l (nhds 0)) (hf : (fun x ↦ f x - a) =O[l] φ) : f =O[l] (fun _ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound (|a| + 1) ?_
  filter_upwards [(tendsto_of_sub_isBigO hφ hf).eventually (Metric.ball_mem_nhds a zero_lt_one)]
    with x hx
  rw [Real.dist_eq] at hx; rw [Real.norm_eq_abs, norm_one, mul_one]
  linarith [abs_sub_abs_le_abs_sub (f x) a]

private lemma isBigO_add_sub {f g φ : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (hf : (fun x ↦ f x - a) =O[l] φ) (hg : (fun x ↦ g x - b) =O[l] φ) :
    (fun x ↦ (f x + g x) - (a + b)) =O[l] φ :=
  (hf.add hg).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_mul_sub {f g φ : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ}
    (hφ : Tendsto φ l (nhds 0)) (hf : (fun x ↦ f x - a) =O[l] φ)
    (hg : (fun x ↦ g x - b) =O[l] φ) : (fun x ↦ f x * g x - a * b) =O[l] φ :=
  ((by simpa using hf.mul (isBigO_one_of_sub hφ hg) : (fun x ↦ (f x - a) * g x) =O[l] φ).add
    (hg.const_mul_left a)).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl

private lemma isBigO_div_sub {f g φ : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ} (hb : b ≠ 0)
    (hφ : Tendsto φ l (nhds 0)) (hf : (fun x ↦ f x - a) =O[l] φ)
    (hg : (fun x ↦ g x - b) =O[l] φ) : (fun x ↦ f x / g x - a / b) =O[l] φ := by
  obtain ⟨C, _, hC⟩ := ((hf.const_mul_left b).sub (hg.const_mul_left a)).exists_pos
  rw [isBigOWith_iff] at hC; have hhalf : 0 < |b| / 2 := half_pos (abs_pos.mpr hb)
  refine IsBigO.of_bound (C / (|b| ^ 2 / 2)) ?_
  filter_upwards [hC, (tendsto_of_sub_isBigO hφ hg).eventually (Metric.ball_mem_nhds b hhalf)]
    with x hx hbx
  rw [Real.dist_eq, abs_sub_comm] at hbx
  have hgx_lb : |b| / 2 ≤ |g x| := by linarith [abs_sub_abs_le_abs_sub b (g x)]
  have hgx_ne : g x ≠ 0 := abs_pos.mp (hhalf.trans_le hgx_lb)
  have hden : |b| ^ 2 / 2 ≤ ‖g x * b‖ := by
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_pos.mpr hb]
  rw [show f x / g x - a / b = (b * (f x - a) - a * (g x - b)) / (g x * b) by field_simp; ring,
    norm_div]
  exact (div_le_div₀ (by positivity) hx (by positivity) hden).trans_eq (by ring)

private lemma isBigO_exp_sub_one {g φ : ℝ → ℝ} {l : Filter ℝ} (hφ : Tendsto φ l (nhds 0))
    (hg : g =O[l] φ) : (fun x ↦ Real.exp (g x) - 1) =O[l] φ := by
  refine (IsBigO.of_bound 2 ?_).trans hg
  filter_upwards [(hg.trans_tendsto hφ).eventually (Metric.closedBall_mem_nhds 0 zero_lt_one)]
    with x hx
  rw [Real.dist_eq, sub_zero] at hx; simpa [Real.norm_eq_abs] using Real.abs_exp_sub_one_le hx

private lemma isBigO_log_one_add {g φ : ℝ → ℝ} {l : Filter ℝ} (hφ : Tendsto φ l (nhds 0))
    (hg : g =O[l] φ) : (fun x ↦ Real.log (1 + g x)) =O[l] φ := by
  refine (IsBigO.of_bound 2 ?_).trans hg
  filter_upwards [(hg.trans_tendsto hφ).eventually
    (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with x hgx
  rw [Real.dist_eq, sub_zero] at hgx; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hp : 0 < 1 + g x := by linarith [(abs_lt.mp hgx).1]
  rcases le_or_gt 0 (g x) with hz | hz
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hz]
    linarith [Real.log_le_sub_one_of_pos hp]
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, show (1 + g x)⁻¹ - 1 = -g x / (1 + g x) by field_simp; ring] at hi
    rw [abs_of_nonpos (Real.log_nonpos hp.le (by linarith)), abs_of_neg hz]
    linarith [(div_le_iff₀ hp).mpr
      (by nlinarith [(abs_lt.mp hgx).1] : -g x ≤ 2 * (-g x) * (1 + g x))]

private lemma nu_sq_mul_sub_one {f : ℝ → ℝ} {c : ℝ}
    (hf : (fun ν ↦ f ν - c / ν ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ))) :
    (fun ν ↦ ν ^ 2 * f ν - c) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine ((isBigO_refl (fun ν : ℝ ↦ ν ^ 2) _).mul hf).congr' ?_
    (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν); have := hν.ne'; field_simp

private lemma nu_sq_mul_tauPP_asymp {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ ν ^ 2 * tauPP ν κ S - (-1 / S)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) :=
  nu_sq_mul_sub_one ((tauPP_asymp_nu hS hκ₀ hκ₁).congr' (Eventually.of_forall fun _ ↦ by ring)
    EventuallyEq.rfl)

private lemma nu_sq_mul_tauPM_asymp {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ ν ^ 2 * tauPM ν κ S - (-1 / (S * κ))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) :=
  nu_sq_mul_sub_one ((tauPM_asymp_nu hS hκ₀ hκ₁).congr' (Eventually.of_forall fun _ ↦ by ring)
    EventuallyEq.rfl)

private lemma nu_sq_mul_lambdaDiff_asymp {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ ν ^ 2 * (lambdaPlus ν S - lambdaMinus ν S) - 1 / S)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) :=
  nu_sq_mul_sub_one ((lambdaPlus_sub_lambdaMinus_asymp_nu_one hS).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl)

private lemma isBigO_pow_four_sq :
    (fun ν : ℝ ↦ ν ^ 2 * ν ^ 2) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_Ioo_nhdsGT zero_lt_one] with ν ⟨hν0, hν1⟩
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg ν), one_mul]
  exact mul_le_of_le_one_right (sq_nonneg ν) (pow_le_one₀ hν0.le hν1.le)

private lemma nu_sq_mul_lambdaMinus_asymp {S : ℝ} (hS : 0 < S) :
    (fun ν ↦ ν ^ 2 * lambdaMinus ν S - (-1 / S)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine (((((isBigO_refl (fun ν : ℝ ↦ ν ^ 2) _).mul (lambdaMinus_asymp_nu hS)).trans
    isBigO_pow_four_sq)).add ((isBigO_refl _ _).const_mul_left (-S))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν); have := hν.ne'; field_simp; ring

private lemma nu_sq_mul_muPlus_asymp {κ S : ℝ} (hS : 0 < S) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    (fun ν ↦ ν ^ 2 * muPlus ν κ S - (1 - κ) / (S * κ))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  refine (((((isBigO_refl (fun ν : ℝ ↦ ν ^ 2) _).mul (muPlus_asymp_nu hS hκ₀ hκ₁)).trans
    isBigO_pow_four_sq)).add ((isBigO_refl _ _).const_mul_left (S * κ / (1 - κ)))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν); have := hν.ne'; field_simp; ring

/-- Small-$\nu$ expansion $D_- = -\kappa \eta / (1 - \kappa) + O(\nu^2)$. -/
theorem coeffDMinus_asymp_nu {κ S : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (η : ℝ) :
    (fun ν ↦ coeffDMinus ν κ S η - (-(κ * η) / (1 - κ)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hden := ((nu_sq_mul_tauPP_asymp hS hκ₀ hκ₁).sub (nu_sq_mul_tauPM_asymp hS hκ₀ hκ₁)).congr'
    (Eventually.of_forall fun ν ↦ show _ = ν ^ 2 * (tauPP ν κ S - tauPM ν κ S) - (1 - κ) / (S * κ)
      by have := hS.ne'; have := hκ₀.ne'; field_simp; ring) EventuallyEq.rfl
  refine ((isBigO_div_sub (by positivity) tendsto_sq_nhdsGT
    (nu_sq_mul_tauPP_asymp hS hκ₀ hκ₁) hden).const_mul_left η).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hν2 : ν ^ 2 ≠ 0 := pow_ne_zero 2 hν.ne'
  have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'
  rw [coeffDMinus_def, ← mul_div_mul_left (tauPP ν κ S) _ hν2]; field_simp

/-- Small-$\nu$ expansion $D_+ = \eta / (1 - \kappa) + O(\nu^2)$. -/
theorem coeffDPlus_asymp_nu {κ S : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (η : ℝ) :
    (fun ν ↦ coeffDPlus ν κ S η - η / (1 - κ)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
  have h1κ0 : 1 - κ ≠ 0 := (sub_pos.mpr hκ₁).ne'
  refine (coeffDMinus_asymp_nu hκ₀ hκ₁ hS η).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hlim : -(κ * η) / (1 - κ) + η / (1 - κ) = η := by field_simp; ring
  linarith [coeffDMinus_add_coeffDPlus hν hκ₀.ne' hS η]

/-- Vanishing-viscosity limit $D_- \to -\kappa \eta / (1 - \kappa)$. -/
theorem tendsto_coeffDMinus_nu {κ S : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (η : ℝ) :
    Tendsto (fun ν ↦ coeffDMinus ν κ S η) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(κ * η) / (1 - κ))) :=
  tendsto_of_sub_isBigO tendsto_sq_nhdsGT (coeffDMinus_asymp_nu hκ₀ hκ₁ hS η)

/-- Vanishing-viscosity limit $D_+ \to \eta / (1 - \kappa)$. -/
theorem tendsto_coeffDPlus_nu {κ S : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (η : ℝ) :
    Tendsto (fun ν ↦ coeffDPlus ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (η / (1 - κ))) :=
  tendsto_of_sub_isBigO tendsto_sq_nhdsGT (coeffDPlus_asymp_nu hκ₀ hκ₁ hS η)

/-! ### 2. Interface Half-Width Asymptotics -/

private lemma cont_exp_mul (r : ℝ) : Continuous fun Y : ℝ ↦ Real.exp (r * Y) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private lemma coeffDMinus_exp_div_bounds {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    2 * coeffDMinus ν κ S η * relevantXi ν κ S η ≤
        coeffDMinus ν κ S η *
          ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S) ∧
      (Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S ≤
        2 * relevantXi ν κ S η := by
  have hmm := muMinus_lt_zero hν hκ₀.ne' hS; have hDm := coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη
  have hdiv : (Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S ≤
      2 * relevantXi ν κ S η := (div_le_iff_of_neg hmm).mpr
    (by linarith [Real.add_one_le_exp (2 * muMinus ν κ S * relevantXi ν κ S η)])
  exact ⟨(mul_le_mul_of_nonpos_left hdiv hDm.le).trans_eq' (by ring), hdiv⟩

/-- Universal upper bound $\Xi \le \kappa / \eta$ on the relevant interface half-width. -/
theorem relevantXi_le_kappa_div_eta {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : relevantXi ν κ S η ≤ κ / η := by
  have hDp := coeffDPlus_pos hν hκ₀ hκ₁ hS hη; have hmp := muPlus_pos hν hκ₀.ne' hS
  have hdiv_p : 2 * relevantXi ν κ S η ≤
      (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S :=
    (le_div_iff₀ hmp).mpr
      (by linarith [Real.add_one_le_exp (2 * muPlus ν κ S * relevantXi ν κ S η)])
  have hp_lb : 2 * coeffDPlus ν κ S η * relevantXi ν κ S η ≤
      coeffDPlus ν κ S η *
        ((Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S) :=
    (mul_le_mul_of_nonneg_left hdiv_p hDp.le).trans_eq' (by ring)
  have hm_lb := (coeffDMinus_exp_div_bounds hν hκ₀ hκ₁ hS hη).1
  have hInt := (interfaceIntegralFun_eq_exp hν hκ₀.ne' hS η _).symm.trans
    (interfaceIntegralFun_relevantXi hν hκ₀ hκ₁ hS hη)
  have hsum : 2 * coeffDMinus ν κ S η * relevantXi ν κ S η +
      2 * coeffDPlus ν κ S η * relevantXi ν κ S η = 2 * η * relevantXi ν κ S η := by
    linear_combination 2 * relevantXi ν κ S η * coeffDMinus_add_coeffDPlus hν hκ₀.ne' hS η
  exact (le_div_iff₀ hη).mpr (by linarith)

private lemma relevantXi_isBigO_sq_abs_log {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ relevantXi ν κ S η) =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  set c_mu : ℝ := (1 - κ) / (S * κ); have hc_mu : 0 < c_mu := by positivity
  set M : ℝ := 1 + (4 * (1 - κ) * κ / η + 2 * κ / η) * (2 * c_mu)
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine IsBigO.of_bound (S * κ / (1 - κ) * (Real.log M + 2)) ?_
  filter_upwards [eventually_Ioo_nhdsGT (lt_min (Real.exp_pos (-1)) zero_lt_one),
    (tendsto_coeffDPlus_nu hκ₀ hκ₁ hS η).eventually
      (Ioi_mem_nhds (div_lt_div_of_pos_left hη h1κ (by linarith : 1 - κ < 2 * (1 - κ)))),
    (tendsto_of_sub_isBigO tendsto_sq_nhdsGT (nu_sq_mul_muPlus_asymp hS hκ₀ hκ₁)).eventually
      (Iio_mem_nhds (by linarith : c_mu < 2 * c_mu))] with ν ⟨hν0, hνm⟩ hDp_lb hmu_ub
  have hνe : ν < Real.exp (-1) := hνm.trans_le (min_le_left _ _)
  have hν1 : ν < 1 := hνm.trans_le (min_le_right _ _)
  have hΞ_pos := relevantXi_pos hν0 hκ₀ hκ₁ hS hη
  have hΞ_ub := relevantXi_le_kappa_div_eta hν0 hκ₀ hκ₁ hS hη
  have hDp_pos := coeffDPlus_pos hν0 hκ₀ hκ₁ hS hη; have hmp_pos := muPlus_pos hν0 hκ₀.ne' hS
  have hmm_neg := muMinus_lt_zero hν0 hκ₀.ne' hS
  have hDm_lt : -coeffDMinus ν κ S η < coeffDPlus ν κ S η := by
    linarith [coeffDMinus_add_coeffDPlus hν0 hκ₀.ne' hS η]
  have hm_div := (coeffDMinus_exp_div_bounds hν0 hκ₀ hκ₁ hS hη).2
  have hm_nn : 0 ≤ (Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S :=
    div_nonneg_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (by nlinarith :
      2 * muMinus ν κ S * relevantXi ν κ S η ≤ 0)]) hmm_neg.le
  have hInt := (interfaceIntegralFun_eq_exp hν0 hκ₀.ne' hS η _).symm.trans
    (interfaceIntegralFun_relevantXi hν0 hκ₀ hκ₁ hS hη)
  have hq : (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S ≤
      4 * (1 - κ) * κ / η + 2 * κ / η := by
    have h1 : (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S ≤
        2 * κ / coeffDPlus ν κ S η + 2 * relevantXi ν κ S η := by
      rw [← mul_le_mul_iff_right₀ hDp_pos]
      have hc : coeffDPlus ν κ S η * (2 * κ / coeffDPlus ν κ S η + 2 * relevantXi ν κ S η) =
          2 * κ + 2 * coeffDPlus ν κ S η * relevantXi ν κ S η := by
        have := hDp_pos.ne'; field_simp
      nlinarith
    have h2 := (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * κ) (by positivity)
      hDp_lb.le).trans_eq (by have := hη.ne'; have := h1κ.ne'; field_simp; ring :
        2 * κ / (η / (2 * (1 - κ))) = 4 * (1 - κ) * κ / η)
    linarith [show 2 * (κ / η) = 2 * κ / η by ring]
  have hexp_ub : ν ^ 2 * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) ≤ M := by
    have hmul := mul_le_mul hq hmu_ub.le (by positivity) (by positivity)
    rw [show (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S *
        (ν ^ 2 * muPlus ν κ S) = ν ^ 2 * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - ν ^ 2
        by have := hmp_pos.ne'; field_simp] at hmul
    dsimp only [M]; linarith [pow_le_one₀ (n := 2) hν0.le hν1.le]
  have hdiv_ub : Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) ≤ M / ν ^ 2 :=
    (le_div_iff₀ (by positivity : 0 < ν ^ 2)).mpr
      (by linarith [mul_comm (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η)) (ν ^ 2), hexp_ub])
  have hl := Real.log_le_log (Real.exp_pos (2 * muPlus ν κ S * relevantXi ν κ S η)) hdiv_ub
  rw [Real.log_exp, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Nat.cast_ofNat] at hl
  have hlogν : Real.log ν < -1 := by simpa using Real.log_lt_log hν0 hνe
  have hlog_ub : 2 * muPlus ν κ S * relevantXi ν κ S η ≤ (Real.log M + 2) * |Real.log ν| := by
    rw [abs_of_neg (by linarith)]; nlinarith [Real.log_nonneg hM]
  have hmu_lb : (1 - κ) / (ν ^ 2 * S * κ) ≤ 2 * muPlus ν κ S := by
    rw [muPlus_def]
    have hd : 2 * ((1 - κ) / (2 * ν ^ 2 * S * κ)) = (1 - κ) / (ν ^ 2 * S * κ) := by
      have := hν0.ne'; have := hS.ne'; have := hκ₀.ne'; field_simp
    linarith [Real.sqrt_nonneg (((1 - κ) / (2 * ν ^ 2 * S * κ)) ^ 2 + 1 / ν ^ 2)]
  rw [Real.norm_of_nonneg hΞ_pos.le, Real.norm_of_nonneg (by positivity)]
  have hscale := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hmu_lb hΞ_pos.le).trans hlog_ub)
    (by positivity : 0 ≤ ν ^ 2 * S * κ / (1 - κ))
  have hcancel : ν ^ 2 * S * κ / (1 - κ) * ((1 - κ) / (ν ^ 2 * S * κ) * relevantXi ν κ S η) =
      relevantXi ν κ S η := by
    have := hν0.ne'; have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'; field_simp
  exact (hcancel ▸ hscale).trans_eq (by ring)

/-- Vanishing-viscosity limit $\Xi \to 0$ as $\nu \to 0^+$. -/
theorem tendsto_relevantXi_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    Tendsto (fun ν ↦ relevantXi ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (relevantXi_isBigO_sq_abs_log hκ₀ hκ₁ hS hη).trans_tendsto tendsto_sq_abs_log

private lemma exp_mul_relevantXi_asymp {κ S η : ℝ} {g : ℝ → ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hg : g =O[nhdsWithin 0 (Set.Ioi 0)] (fun _ ↦ (1 : ℝ))) :
    (fun ν ↦ Real.exp (g ν * relevantXi ν κ S η) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) :=
  isBigO_exp_sub_one tendsto_sq_abs_log ((hg.mul (relevantXi_isBigO_sq_abs_log hκ₀ hκ₁ hS hη))
    |>.congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _))

/-- Small-$\nu$ expansion $\exp(2 \mu_- \Xi) = 1 + O(\nu^2 |\ln \nu|)$. -/
theorem exp_two_muMinus_relevantXi_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) :=
  exp_mul_relevantXi_asymp hκ₀ hκ₁ hS hη
    ((isBigO_one_of_sub tendsto_sq_nhdsGT (muMinus_asymp_nu hS hκ₀ hκ₁)).const_mul_left 2)

/-- Small-$\nu$ expansion $\exp(\lambda_+ \Xi) = 1 + O(\nu^2 |\ln \nu|)$. -/
theorem exp_lambdaPlus_relevantXi_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ Real.exp (lambdaPlus ν S * relevantXi ν κ S η) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) :=
  exp_mul_relevantXi_asymp hκ₀ hκ₁ hS hη
    (isBigO_one_of_sub tendsto_sq_nhdsGT (lambdaPlus_asymp_nu hS))

private lemma nu_sq_mul_exp_two_muPlus_asymp {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ ν ^ 2 * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 2 * (1 - κ) ^ 2 / (S * η))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁; have hφ0 := tendsto_sq_abs_log
  have hmm := (muMinus_asymp_nu hS hκ₀ hκ₁).trans isBigO_sq_abs_log
  have hDm := (coeffDMinus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log
  have hDp := (coeffDPlus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log
  have hmuP := (nu_sq_mul_muPlus_asymp hS hκ₀ hκ₁).trans isBigO_sq_abs_log
  have heM_0 := (exp_two_muMinus_relevantXi_asymp_nu hκ₀ hκ₁ hS hη).congr'
    (Eventually.of_forall fun ν ↦ show _ =
      (Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) - 0 by ring) EventuallyEq.rfl
  have hq_m := (isBigO_div_sub (div_ne_zero (neg_ne_zero.mpr (by positivity)) h1κ.ne')
    hφ0 heM_0 hmm).congr' (Eventually.of_forall fun _ ↦ show _ =
      (Real.exp (2 * muMinus _ κ S * relevantXi _ κ S η) - 1) / muMinus _ κ S - 0 by ring)
    EventuallyEq.rfl
  have hDm_term := (isBigO_mul_sub hφ0 hDm hq_m).neg_left.congr'
    (Eventually.of_forall fun _ ↦ show _ = (2 * κ - coeffDMinus _ κ S η *
      ((Real.exp (2 * muMinus _ κ S * relevantXi _ κ S η) - 1) / muMinus _ κ S)) - 2 * κ by ring)
    EventuallyEq.rfl
  refine (isBigO_sq_abs_log.add (isBigO_div_sub (by positivity) hφ0
    (isBigO_mul_sub hφ0 hDm_term hmuP) hDp)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have hInt := (interfaceIntegralFun_eq_exp hν hκ₀.ne' hS η (relevantXi ν κ S η)).symm.trans
    (interfaceIntegralFun_relevantXi hν hκ₀ hκ₁ hS hη)
  have := (coeffDPlus_pos hν hκ₀ hκ₁ hS hη).ne'; have := muPlus_ne_zero hν hκ₀.ne' hS
  have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'; have := hη.ne'
  have h1 : coeffDPlus ν κ S η *
      ((Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S) =
      2 * κ - coeffDMinus ν κ S η *
        ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S) := by linarith
  have hsolve : Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) = 1 +
      (2 * κ - coeffDMinus ν κ S η *
        ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S)) *
        muPlus ν κ S / coeffDPlus ν κ S η := by rw [← h1]; field_simp; ring
  rw [hsolve]; field_simp; ring

/-- Small-$\nu$ expansion
$\exp(2 \mu_+ \Xi) = \frac{2 (1 - \kappa)^2}{\nu^2 S \eta} (1 + O(\nu^2 |\ln \nu|))$. -/
theorem exp_two_muPlus_relevantXi_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) -
        2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η))
      =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ν ↦ (2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η)) * (ν ^ 2 * |Real.log ν|)) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  obtain ⟨C, _, hC⟩ := (nu_sq_mul_exp_two_muPlus_asymp hκ₀ hκ₁ hS hη).exists_pos
  rw [isBigOWith_iff] at hC; refine IsBigO.of_bound (C * (S * η / (2 * (1 - κ) ^ 2))) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with ν (hν : 0 < ν) hνC
  have := hν.ne'; have := hS.ne'; have := hη.ne'; have := h1κ.ne'
  rw [show Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η) =
      (ν ^ 2 * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 2 * (1 - κ) ^ 2 / (S * η)) /
        ν ^ 2 by field_simp,
    show 2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η) * (ν ^ 2 * |Real.log ν|) =
      2 * (1 - κ) ^ 2 / (S * η) * |Real.log ν| by field_simp,
    norm_div, Real.norm_of_nonneg (sq_nonneg ν),
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (1 - κ) ^ 2 / (S * η) * |Real.log ν|),
    div_le_iff₀ (by positivity : 0 < ν ^ 2)]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ν ^ 2 * |Real.log ν|)] at hνC
  exact hνC.trans_eq (by field_simp)

/-- Sharp small-$\nu$ asymptotic formula
$\Xi = \frac{\nu^2 S \kappa}{2 (1 - \kappa)} \ln\left(\frac{2 (1 - \kappa)^2}{\nu^2 S \eta}\right)
(1 + O(\nu^2))$. -/
theorem relevantXi_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ relevantXi ν κ S η - ν ^ 2 * S * κ / (2 * (1 - κ)) *
        Real.log (2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η)))
      =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ν ↦ (ν ^ 2 * S * κ / (2 * (1 - κ)) *
          Real.log (2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η))) * ν ^ 2) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  set c₀ : ℝ := 2 * (1 - κ) ^ 2 / (S * η); have hc₀ : 0 < c₀ := by positivity
  set L : ℝ → ℝ := fun ν ↦ 2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η)
  have hlog_err : (fun ν ↦ 2 * muPlus ν κ S * relevantXi ν κ S η - Real.log (L ν))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
    refine (isBigO_log_one_add tendsto_sq_abs_log
      ((nu_sq_mul_exp_two_muPlus_asymp hκ₀ hκ₁ hS hη).const_mul_left c₀⁻¹)).congr' ?_
      EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    have := hν.ne'; have := hS.ne'; have := hη.ne'; have := hc₀.ne'
    have hL_pos : 0 < L ν := by dsimp only [L]; positivity
    rw [show 1 + c₀⁻¹ * (ν ^ 2 * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - c₀) =
        Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) / L ν by
        dsimp only [L, c₀]; field_simp; ring,
      Real.log_div (Real.exp_ne_zero _) hL_pos.ne', Real.log_exp]
  have hL_lb : ∀ᶠ ν in nhdsWithin 0 (Set.Ioi 0),
      0 < ν ∧ 0 < |Real.log ν| ∧ |Real.log ν| ≤ Real.log (L ν) := by
    filter_upwards [eventually_Ioo_nhdsGT
      (lt_min (Real.exp_pos (-1)) (Real.exp_pos (-|Real.log c₀|)))] with ν ⟨hν0, hνm⟩
    have h1 : Real.log ν < -1 := by
      simpa using Real.log_lt_log hν0 (hνm.trans_le (min_le_left _ _))
    have h2 : Real.log ν < -|Real.log c₀| := by
      simpa using Real.log_lt_log hν0 (hνm.trans_le (min_le_right _ _))
    have habs : |Real.log ν| = -Real.log ν := abs_of_neg (by linarith)
    rw [show L ν = c₀ / ν ^ 2 by dsimp only [L, c₀]; ring,
      Real.log_div hc₀.ne' (pow_ne_zero 2 hν0.ne'), Real.log_pow, Nat.cast_ofNat]
    exact ⟨hν0, by linarith, by linarith [neg_abs_le (Real.log c₀)]⟩
  have hnum_sq : (fun ν ↦ (2 * muPlus ν κ S * relevantXi ν κ S η) / Real.log (L ν) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2) := by
    obtain ⟨C, hC_pos, hC⟩ := hlog_err.exists_pos; rw [isBigOWith_iff] at hC
    refine IsBigO.of_bound C ?_
    filter_upwards [hL_lb, hC] with ν ⟨_, hlog_pos, hlog_le⟩ hνC
    have hL_pos : 0 < Real.log (L ν) := hlog_pos.trans_le hlog_le
    rw [div_sub_one hL_pos.ne', norm_div, Real.norm_of_nonneg hL_pos.le,
      Real.norm_of_nonneg (sq_nonneg ν), div_le_iff₀ hL_pos]
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ν ^ 2 * |Real.log ν|)] at hνC
    exact hνC.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg ν)) hC_pos.le).trans_eq (by ring))
  have hden_sq := ((nu_sq_mul_muPlus_asymp hS hκ₀ hκ₁).const_mul_left 2).congr'
    (Eventually.of_forall fun _ ↦ show _ = 2 * (_ ^ 2 * muPlus _ κ S) - 2 * ((1 - κ) / (S * κ))
      by ring) EventuallyEq.rfl
  obtain ⟨C, _, hC⟩ := (isBigO_div_sub (by positivity) tendsto_sq_nhdsGT hnum_sq hden_sq).exists_pos
  rw [isBigOWith_iff] at hC; refine IsBigO.of_bound (C * (2 * (1 - κ) / (S * κ))) ?_
  filter_upwards [hL_lb, hC] with ν ⟨hν, hlog_pos, hlog_le⟩ hνC
  have hL_pos : 0 < Real.log (L ν) := hlog_pos.trans_le hlog_le
  have := muPlus_ne_zero hν hκ₀.ne' hS
  have := hν.ne'; have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'; have := hL_pos.ne'
  have hid : relevantXi ν κ S η - ν ^ 2 * S * κ / (2 * (1 - κ)) * Real.log (L ν) =
      (ν ^ 2 * Real.log (L ν)) *
        (2 * muPlus ν κ S * relevantXi ν κ S η / Real.log (L ν) / (2 * (ν ^ 2 * muPlus ν κ S)) -
          1 / (2 * ((1 - κ) / (S * κ)))) := by field_simp
  have h1_nn : 0 ≤ ν ^ 2 * Real.log (L ν) := by positivity
  have h2_nn : 0 ≤ ν ^ 2 * S * κ / (2 * (1 - κ)) * Real.log (L ν) * ν ^ 2 := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg ν)] at hνC
  change ‖relevantXi ν κ S η - ν ^ 2 * S * κ / (2 * (1 - κ)) * Real.log (L ν)‖ ≤
    C * (2 * (1 - κ) / (S * κ)) * ‖ν ^ 2 * S * κ / (2 * (1 - κ)) * Real.log (L ν) * ν ^ 2‖
  rw [hid, norm_mul, Real.norm_of_nonneg h1_nn, Real.norm_of_nonneg h2_nn]
  exact (mul_le_mul_of_nonneg_left hνC h1_nn).trans_eq (by field_simp)

/-! ### 3. Pointwise and Measure-Sense Limits of `V` -/

/-- Canonical right-tail rapid-decay amplitude $C_-$ of the relevant wave. -/
noncomputable def relevantCMinus (ν κ S η : ℝ) : ℝ :=
  coeffCMinus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η) (relevantBPlus ν κ S η)

/-- Canonical right-tail slow-mode amplitude $C_+$ of the relevant wave. -/
noncomputable def relevantCPlus (ν κ S η : ℝ) : ℝ :=
  coeffCPlus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η) (relevantBPlus ν κ S η)

theorem relevantCMinus_def (ν κ S η : ℝ) : relevantCMinus ν κ S η =
    coeffCMinus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) := by
  rfl

theorem relevantCPlus_def (ν κ S η : ℝ) : relevantCPlus ν κ S η =
    coeffCPlus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) := by
  rfl

/-- Strict positivity $C_- > 0$ for the relevant wave. -/
theorem relevantCMinus_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < relevantCMinus ν κ S η :=
  relevantCMinus_def ν κ S η ▸ coeffCMinus_relevant_pos hν hκ₀ hκ₁ hS hη

/-- Strict positivity $C_+ > 0$ for the relevant wave. -/
theorem relevantCPlus_pos {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) : 0 < relevantCPlus ν κ S η :=
  relevantCPlus_def ν κ S η ▸ coeffCPlus_relevant_pos hν hκ₀ hκ₁ hS hη

/-- Right-tail formula $V(X) = C_- \exp(\lambda_- X) + C_+ \exp(\lambda_+ X)$ for $X \ge \Xi$. -/
theorem relevantWaveDeriv_of_le {ν κ S η X : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : relevantXi ν κ S η ≤ X) :
    relevantWaveDeriv ν κ S η X =
      relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X) +
        relevantCPlus ν κ S η * Real.exp (lambdaPlus ν S * X) := by
  rw [relevantWaveDeriv_eq, waveDerivProfile_of_le hν hS (relevantXi_pos hν hκ₀ hκ₁ hS hη).le hX,
    ← relevantCMinus_def, ← relevantCPlus_def]

private lemma relevantB_mul_exp_eq {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    relevantBMinus ν κ S η * Real.exp (muMinus ν κ S * relevantXi ν κ S η) =
        coeffDMinus ν κ S η * Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) ∧
      relevantBPlus ν κ S η * Real.exp (muPlus ν κ S * relevantXi ν κ S η) =
        coeffDPlus ν κ S η * Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) :=
  ⟨by rw [relevantBMinus_eq hν hκ₀ hκ₁ hS hη, mul_assoc, ← Real.exp_add]; congr 2; ring,
   by rw [relevantBPlus_eq hν hκ₀ hκ₁ hS hη, mul_assoc, ← Real.exp_add]; congr 2; ring⟩

/-- Small-$\nu$ asymptotic expansion $C_+ = (\eta + 2 S) + O(\nu^2 |\ln \nu|)$ as $\nu \to 0^+$. -/
theorem relevantCPlus_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ relevantCPlus ν κ S η - (η + 2 * S))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁; have hφ0 := tendsto_sq_abs_log
  have htauMM := nu_sq_mul_sub_one ((tauMM_asymp_nu hS hκ₀ hκ₁).congr'
    (Eventually.of_forall fun _ ↦ show _ = tauMM _ κ S - (-(1 - κ) / (S * κ)) / _ ^ 2 by ring)
    EventuallyEq.rfl)
  have hp1 := isBigO_mul_sub hφ0 (isBigO_mul_sub hφ0 (htauMM.trans isBigO_sq_abs_log)
    ((coeffDMinus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log))
    (exp_two_muMinus_relevantXi_asymp_nu hκ₀ hκ₁ hS hη)
  have hp2 := isBigO_mul_sub hφ0 (isBigO_mul_sub hφ0
    ((tauMP_asymp_nu hS hκ₀ hκ₁).trans isBigO_sq_abs_log)
    ((coeffDPlus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log))
    (nu_sq_mul_exp_two_muPlus_asymp hκ₀ hκ₁ hS hη)
  have hnum := isBigO_mul_sub hφ0 (isBigO_add_sub hp1 hp2) (exp_mul_relevantXi_asymp hκ₀ hκ₁ hS hη
    (isBigO_one_of_sub tendsto_sq_nhdsGT (lambdaPlus_asymp_nu hS)).neg_left)
  refine (isBigO_div_sub (by positivity : 1 / S ≠ 0) hφ0 hnum
    ((nu_sq_mul_lambdaDiff_asymp hS).trans isBigO_sq_abs_log)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  obtain ⟨hBm, hBp⟩ := relevantB_mul_exp_eq hν hκ₀ hκ₁ hS hη
  have := pow_ne_zero 2 hν.ne'; have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'; have := hη.ne'
  rw [relevantCPlus_def, coeffCPlus_def, mul_assoc (tauMM ν κ S) (relevantBMinus ν κ S η), hBm,
    mul_assoc (tauMP ν κ S) (relevantBPlus ν κ S η), hBp]
  field_simp

/-- Vanishing-viscosity limit $C_+ \to \eta + 2 S$ as $\nu \to 0^+$. -/
theorem tendsto_relevantCPlus_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    Tendsto (fun ν ↦ relevantCPlus ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (η + 2 * S)) :=
  tendsto_of_sub_isBigO tendsto_sq_abs_log (relevantCPlus_asymp_nu hκ₀ hκ₁ hS hη)

/-- Exact boundary-layer integral $\int_{\Xi}^{\infty} C_- \exp(\lambda_- X)\,\mathrm{d}X =
-(C_- / \lambda_-) \exp(\lambda_- \Xi)$. -/
theorem integral_Ici_relevantCMinus_exp {ν κ S η : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ∫ X in Set.Ici (relevantXi ν κ S η), relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X) =
      -(relevantCMinus ν κ S η / lambdaMinus ν S) *
        Real.exp (lambdaMinus ν S * relevantXi ν κ S η) := by
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_Ioi (lambdaMinus_lt_zero hν hS)]; ring

/-- Small-$\nu$ expansion
$-(C_- / \lambda_-) \exp(\lambda_- \Xi) = 2 (1 - \kappa) + O(\nu^2 |\ln \nu|)$ as $\nu \to 0^+$. -/
theorem relevantCMinus_boundaryMass_asymp_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    (fun ν ↦ -(relevantCMinus ν κ S η / lambdaMinus ν S) *
        Real.exp (lambdaMinus ν S * relevantXi ν κ S η) - 2 * (1 - κ))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ν ↦ ν ^ 2 * |Real.log ν|) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁; have hφ0 := tendsto_sq_abs_log
  have hp1_sub := isBigO_mul_sub hφ0 (isBigO_mul_sub hφ0
    ((nu_sq_mul_tauPM_asymp hS hκ₀ hκ₁).trans isBigO_sq_abs_log)
    ((coeffDMinus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log))
    (exp_two_muMinus_relevantXi_asymp_nu hκ₀ hκ₁ hS hη)
  have hp1_sq := (isBigO_sq_abs_log.mul (isBigO_one_of_sub hφ0 hp1_sub)).congr'
    (Eventually.of_forall fun ν ↦ show _ = ν ^ 2 * ((ν ^ 2 * tauPM ν κ S) * coeffDMinus ν κ S η *
      Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η)) - 0 by ring)
    (Eventually.of_forall fun _ ↦ mul_one _)
  have hp2 := isBigO_mul_sub hφ0 (isBigO_mul_sub hφ0
    ((nu_sq_mul_tauPP_asymp hS hκ₀ hκ₁).trans isBigO_sq_abs_log)
    ((coeffDPlus_asymp_nu hκ₀ hκ₁ hS η).trans isBigO_sq_abs_log))
    (nu_sq_mul_exp_two_muPlus_asymp hκ₀ hκ₁ hS hη)
  have hden := isBigO_mul_sub hφ0 ((nu_sq_mul_lambdaMinus_asymp hS).trans isBigO_sq_abs_log)
    ((nu_sq_mul_lambdaDiff_asymp hS).trans isBigO_sq_abs_log)
  have hd_ne : (-1 / S) * (1 / S) ≠ 0 :=
    mul_ne_zero (div_ne_zero (by norm_num) hS.ne') (one_div_ne_zero hS.ne')
  refine (isBigO_div_sub hd_ne hφ0 (isBigO_add_sub hp1_sq hp2) hden).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  obtain ⟨hBm, hBp⟩ := relevantB_mul_exp_eq hν hκ₀ hκ₁ hS hη
  have := pow_ne_zero 2 hν.ne'; have := lambdaMinus_ne_zero hν hS
  have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne
  have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have := Real.exp_ne_zero (lambdaMinus ν S * relevantXi ν κ S η)
  have := hS.ne'; have := hκ₀.ne'; have := h1κ.ne'; have := hη.ne'
  rw [relevantCMinus_def, coeffCMinus_def, mul_assoc (tauPM ν κ S) (relevantBMinus ν κ S η), hBm,
    mul_assoc (tauPP ν κ S) (relevantBPlus ν κ S η), hBp,
    show -lambdaMinus ν S * relevantXi ν κ S η = -(lambdaMinus ν S * relevantXi ν κ S η) by ring,
    Real.exp_neg]
  field_simp; ring

/-- Vanishing-viscosity limit $-(C_- / \lambda_-) \exp(\lambda_- \Xi) \to 2 (1 - \kappa)$. -/
theorem tendsto_relevantCMinus_boundaryMass_nu {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    Tendsto (fun ν ↦ -(relevantCMinus ν κ S η / lambdaMinus ν S) *
        Real.exp (lambdaMinus ν S * relevantXi ν κ S η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (1 - κ))) :=
  tendsto_of_sub_isBigO tendsto_sq_abs_log (relevantCMinus_boundaryMass_asymp_nu hκ₀ hκ₁ hS hη)

/-- Pointwise left-phase derivative convergence $V(X) \to \eta \exp(S X)$ for $X < 0$. -/
theorem tendsto_relevantWaveDeriv_of_neg_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X < 0) :
    Tendsto (fun ν ↦ relevantWaveDeriv ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (η * Real.exp (S * X))) := by
  refine (by simpa [add_zero] using (tendsto_exp_comp ((tendsto_lambdaPlus_nu hS).mul
    (tendsto_const_nhds.add (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη)))).const_mul η :
    Tendsto _ _ _).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds (neg_pos.mpr hX))] with ν
    (hν : 0 < ν) hΞ
  exact (relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη (by linarith)).symm

private lemma tendsto_inv_lambdaMinus_nu {S : ℝ} (hS : 0 < S) :
    Tendsto (fun ν ↦ (lambdaMinus ν S)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hq := tendsto_sq_nhdsGT.div
    (tendsto_of_sub_isBigO tendsto_sq_nhdsGT (nu_sq_mul_lambdaMinus_asymp hS))
    (div_ne_zero (by norm_num) hS.ne')
  rw [zero_div] at hq; refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have := pow_ne_zero 2 hν.ne'; have := lambdaMinus_ne_zero hν hS
  change ν ^ 2 / (ν ^ 2 * lambdaMinus ν S) = (lambdaMinus ν S)⁻¹; field_simp

private lemma tendsto_exp_lambdaMinus_shift {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) :
    Tendsto (fun ν ↦ (-lambdaMinus ν S) * Real.exp (lambdaMinus ν S * δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hatTop : Tendsto (fun ν ↦ -lambdaMinus ν S * δ) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine tendsto_atTop_mono (f := fun ν ↦ (2 * S)⁻¹ * δ * (ν ^ 2)⁻¹) (fun ν ↦ ?_) ?_
    · have hlb : 1 / (2 * ν ^ 2 * S) ≤ -lambdaMinus ν S := by
        rw [lambdaMinus_def, neg_div]
        linarith [Real.sqrt_nonneg ((1 / (2 * ν ^ 2 * S)) ^ 2 + 1 / ν ^ 2)]
      exact (by ring : (2 * S)⁻¹ * δ * (ν ^ 2)⁻¹ = 1 / (2 * ν ^ 2 * S) * δ).trans_le
        (mul_le_mul_of_nonneg_right hlb hδ.le)
    · exact Tendsto.const_mul_atTop (by positivity)
        (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          tendsto_sq_nhdsGT
          (eventually_nhdsWithin_of_forall fun _ (hν : 0 < _) ↦ sq_pos_of_pos hν)))
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hatTop).mul_const δ⁻¹
  rw [zero_mul] at h; refine h.congr' (Eventually.of_forall fun ν ↦ ?_)
  have := hδ.ne'; dsimp only [Function.comp_def]; rw [pow_one, neg_mul, neg_neg]; field_simp

/-- Pointwise vanishing $C_- \exp(\lambda_- X) \to 0$ as $\nu \to 0^+$ for fixed $X > 0$. -/
theorem tendsto_relevantCMinus_exp_of_pos_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : 0 < X) :
    Tendsto (fun ν ↦ relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hprod : Tendsto (fun ν ↦ (-(relevantCMinus ν κ S η / lambdaMinus ν S) *
        Real.exp (lambdaMinus ν S * relevantXi ν κ S η)) *
      ((-lambdaMinus ν S) * Real.exp (lambdaMinus ν S * (X / 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (tendsto_relevantCMinus_boundaryMass_nu hκ₀ hκ₁ hS hη).mul
      (tendsto_exp_lambdaMinus_shift hS (half_pos hX))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
    exact mul_nonneg (relevantCMinus_pos hν hκ₀ hκ₁ hS hη).le (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin,
      (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds (half_pos hX))] with ν
      (hν : 0 < ν) hΞ
    have hlm := lambdaMinus_lt_zero hν hS; have hC := relevantCMinus_pos hν hκ₀ hκ₁ hS hη
    have hid : (-(relevantCMinus ν κ S η / lambdaMinus ν S) *
          Real.exp (lambdaMinus ν S * relevantXi ν κ S η)) *
        ((-lambdaMinus ν S) * Real.exp (lambdaMinus ν S * (X / 2))) =
        relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * (relevantXi ν κ S η + X / 2)) := by
      have := hlm.ne; rw [mul_mul_mul_comm, ← Real.exp_add]
      congr 1 <;> [field_simp; (congr 1; ring)]
    rw [hid]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le

/-- Pointwise right-phase derivative convergence $V(X) \to (\eta + 2 S) \exp(S X)$ for $X > 0$. -/
theorem tendsto_relevantWaveDeriv_of_pos_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : 0 < X) :
    Tendsto (fun ν ↦ relevantWaveDeriv ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((η + 2 * S) * Real.exp (S * X))) := by
  have hlim : Tendsto (fun ν ↦ relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X) +
      relevantCPlus ν κ S η * Real.exp (lambdaPlus ν S * X)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((η + 2 * S) * Real.exp (S * X))) := by
    simpa using (tendsto_relevantCMinus_exp_of_pos_nu hκ₀ hκ₁ hS hη hX).add
      ((tendsto_relevantCPlus_nu hκ₀ hκ₁ hS hη).mul
        (tendsto_exp_comp ((tendsto_lambdaPlus_nu hS).mul_const X)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds hX)] with ν (hν : 0 < ν) hΞ
  exact (relevantWaveDeriv_of_le hν hκ₀ hκ₁ hS hη hΞ.le).symm

/-- Limiting regular derivative profile $V_0(X)$, equal to $\eta \exp(S X)$ on $(-\infty, 0)$,
$(\eta + 2 S) \exp(S X)$ on $(0, \infty)$, and $0$ at $X = 0$. -/
noncomputable def vanishingViscosityLimitDeriv (S η X : ℝ) : ℝ :=
  if X < 0 then η * Real.exp (S * X) else if 0 < X then (η + 2 * S) * Real.exp (S * X) else 0

theorem vanishingViscosityLimitDeriv_def (S η X : ℝ) : vanishingViscosityLimitDeriv S η X =
    if X < 0 then η * Real.exp (S * X) else if 0 < X then (η + 2 * S) * Real.exp (S * X) else 0 :=
  by rfl

/-- Zero convention $V_0(0) = 0$ at the sharp interface. -/
@[simp, grind =] theorem vanishingViscosityLimitDeriv_zero (S η : ℝ) :
    vanishingViscosityLimitDeriv S η 0 = 0 := by simp [vanishingViscosityLimitDeriv]

/-- Evaluation of `vanishingViscosityLimitDeriv` on $(-\infty, 0)$. -/
theorem vanishingViscosityLimitDeriv_of_neg {S η X : ℝ} (hX : X < 0) :
    vanishingViscosityLimitDeriv S η X = η * Real.exp (S * X) := by
  simp [vanishingViscosityLimitDeriv, hX]

/-- Evaluation of `vanishingViscosityLimitDeriv` on $(0, \infty)$. -/
theorem vanishingViscosityLimitDeriv_of_pos {S η X : ℝ} (hX : 0 < X) :
    vanishingViscosityLimitDeriv S η X = (η + 2 * S) * Real.exp (S * X) := by
  simp [vanishingViscosityLimitDeriv, not_lt.mpr hX.le, hX]

private lemma integrable_mul_of_cs {ψ φ : ℝ → ℝ} (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) : Integrable (fun X ↦ ψ X * φ X) volume :=
  (hψ.mul hφ).integrable_of_hasCompactSupport hcs.mul_left

/-- Spinodal Dirac-mass convergence $\int_{-\Xi}^{\Xi} V(X) \varphi(X)\,\mathrm{d}X \to
2 \kappa \varphi(0)$ as $\nu \to 0^+$ for continuous $\varphi$. -/
theorem tendsto_integral_spinodal_relevantWaveDeriv {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun ν ↦ ∫ X in (-relevantXi ν κ S η)..(relevantXi ν κ S η),
        relevantWaveDeriv ν κ S η X * φ X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * κ * φ 0)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hφ_δ⟩ := Metric.continuousAt_iff.mp
    (hφ.continuousAt (x := 0)) (ε / (4 * κ)) (by positivity)
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds (half_pos hδ))] with ν
    (hν : 0 < ν) hΞ_δ
  let Ξ := relevantXi ν κ S η; let V := relevantWaveDeriv ν κ S η
  have hΞ := relevantXi_pos hν hκ₀ hκ₁ hS hη
  have hVc : Continuous V := (isTravelingWaveDerivSol_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).1
  have hVInt : ∫ X in (-Ξ)..Ξ, V X = 2 * κ :=
    (satisfiesDerivConstraints_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).2.2
  have hVφ_ii : IntervalIntegrable (fun X ↦ V X * φ X) volume (-Ξ) Ξ :=
    (hVc.mul hφ : Continuous fun X ↦ V X * φ X).intervalIntegrable (-Ξ) Ξ
  have hV0_ii : IntervalIntegrable (fun X ↦ V X * φ 0) volume (-Ξ) Ξ :=
    (hVc.intervalIntegrable (μ := volume) (-Ξ) Ξ).mul_const (φ 0)
  have hdiff : (∫ X in (-Ξ)..Ξ, V X * φ X) - 2 * κ * φ 0 =
      ∫ X in (-Ξ)..Ξ, V X * (φ X - φ 0) := by
    rw [← hVInt, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub hVφ_ii hV0_ii]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun X ↦ V X * (φ X - φ 0)) (g := fun X ↦ V X * (ε / (4 * κ))) (by linarith : -Ξ ≤ Ξ)
    (Eventually.of_forall fun X (hX : X ∈ Set.Ioc (-Ξ) Ξ) ↦ by
      have hVp := (relevantWaveDeriv_pos hν hκ₀ hκ₁ hS hη X).le
      have hX_δ : dist X 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
      rw [norm_mul, Real.norm_of_nonneg hVp]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hφ_δ hX_δ).le) hVp)
    ((hVc.intervalIntegrable (μ := volume) (-Ξ) Ξ).mul_const (ε / (4 * κ)))
  rw [intervalIntegral.integral_mul_const, hVInt] at hle
  linarith [show 2 * κ * (ε / (4 * κ)) = ε / 2 by have := hκ₀.ne'; field_simp; ring]

/-- Boundary-layer Dirac-mass convergence
$\int_{\Xi}^{\infty} C_- \exp(\lambda_- X) \varphi(X)\,\mathrm{d}X \to 2 (1 - \kappa) \varphi(0)$
as $\nu \to 0^+$ for continuous compactly supported $\varphi$. -/
theorem tendsto_integral_Ici_relevantCMinus_exp {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto (fun ν ↦ ∫ X in Set.Ici (relevantXi ν κ S η),
        relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X) * φ X)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (1 - κ) * φ 0)) := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  obtain ⟨Mφ, hMφ⟩ := hφ_cs.exists_bound_of_continuous hφ
  set B : ℝ := max Mφ 0 + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [le_max_right Mφ 0]
  have hφ_B : ∀ X, ‖φ X - φ 0‖ ≤ 2 * B := fun X ↦
    (norm_sub_le _ _).trans (by dsimp only [B]; linarith [hMφ X, hMφ 0, le_max_left Mφ 0])
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hφ_δ⟩ := Metric.continuousAt_iff.mp
    (hφ.continuousAt (x := 0)) (ε / 12) (by positivity)
  set δ := δ₀ / 2; have hδ : 0 < δ := half_pos hδ₀
  have hM_lim := tendsto_relevantCMinus_boundaryMass_nu hκ₀ hκ₁ hS hη
  have htail : Tendsto (fun ν ↦ -(relevantCMinus ν κ S η / lambdaMinus ν S) *
      Real.exp (lambdaMinus ν S * δ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_relevantCMinus_exp_of_pos_nu hκ₀ hκ₁ hS hη hδ).mul
        (tendsto_inv_lambdaMinus_nu hS).neg
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds (half_pos hδ)),
    hM_lim.eventually (Iio_mem_nhds (by linarith [sub_pos.mpr hκ₁] : 2 * (1 - κ) < 3)),
    (hM_lim.mul_const (φ 0)).eventually
      (Metric.ball_mem_nhds (2 * (1 - κ) * φ 0) (by positivity : 0 < ε / 3)),
    htail.eventually (Metric.ball_mem_nhds 0 (by positivity : 0 < ε / (6 * B)))]
    with ν (hν : 0 < ν) hΞ_δ hM_lt3 hMφ_ε htail_ε
  let Ξ := relevantXi ν κ S η
  have hΞ_pos := relevantXi_pos hν hκ₀ hκ₁ hS hη; have hΞδ : Ξ < δ := hΞ_δ.trans (half_lt_self hδ)
  have hC_pos := relevantCMinus_pos hν hκ₀ hκ₁ hS hη; have hlm_neg := lambdaMinus_lt_zero hν hS
  let g : ℝ → ℝ := fun X ↦ relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X)
  have hg_nn : ∀ X, 0 ≤ g X := fun _ ↦ mul_nonneg hC_pos.le (Real.exp_pos _).le
  have hg_int : IntegrableOn g (Set.Ioi Ξ) volume :=
    (integrableOn_exp_mul_Ioi hlm_neg Ξ).const_mul _
  have hg_val : ∫ X in Set.Ioi Ξ, g X =
      -(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ) := by
    rw [← integral_Ici_eq_integral_Ioi, integral_Ici_relevantCMinus_exp hν hS]
  have hgφ_int : IntegrableOn (fun X ↦ g X * φ X) (Set.Ioi Ξ) volume :=
    (integrable_mul_of_cs (continuous_const.mul (cont_exp_mul _)) hφ hφ_cs).integrableOn
  have hsub : (∫ X in Set.Ioi Ξ, g X * φ X) -
      (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ) * φ 0) =
      ∫ X in Set.Ioi Ξ, g X * (φ X - φ 0) := by
    rw [← hg_val, ← integral_mul_const, ← integral_sub hgφ_int (hg_int.mul_const (φ 0))]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  let dom : ℝ → ℝ := fun X ↦ (ε / 12) * g X + 2 * B * (Set.Ioi δ).indicator g X
  have hdom_int : IntegrableOn dom (Set.Ioi Ξ) volume :=
    (hg_int.const_mul (ε / 12)).add ((hg_int.indicator measurableSet_Ioi).const_mul (2 * B))
  have hnorm_le := (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (hgφ_int.sub (hg_int.mul_const (φ 0))).norm hdom_int measurableSet_Ioi
      fun X hX ↦ by
        change ‖g X * φ X - g X * φ 0‖ ≤ dom X
        rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hg_nn X)]; dsimp only [dom]
        by_cases hXδ : X ≤ δ
        · have hdX : dist X 0 < δ₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (hΞ_pos.trans hX)]
            exact hXδ.trans_lt (half_lt_self hδ₀)
          rw [Set.indicator_of_notMem (not_lt.mpr hXδ), mul_zero, add_zero]
          nlinarith [hg_nn X, show ‖φ X - φ 0‖ ≤ ε / 12 by simpa [Real.dist_eq] using (hφ_δ hdX).le]
        · rw [Set.indicator_of_mem (not_le.mp hXδ)]
          nlinarith [hφ_B X, hg_nn X, mul_nonneg (by positivity : 0 ≤ ε / 12) (hg_nn X)])
  have hdom_val : ∫ X in Set.Ioi Ξ, dom X =
      (ε / 12) * (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ)) +
        2 * B * (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * δ)) := by
    change ∫ X in Set.Ioi Ξ, ((ε / 12) * g X + 2 * B * (Set.Ioi δ).indicator g X) = _
    rw [integral_add (hg_int.const_mul _) ((hg_int.indicator measurableSet_Ioi).const_mul _),
      integral_const_mul (ε / 12), integral_const_mul (2 * B),
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right hΞδ.le, hg_val]
    dsimp only [g]; rw [integral_const_mul, integral_exp_mul_Ioi hlm_neg]; ring
  have hnorm_le' : |∫ X in Set.Ioi Ξ, g X * (φ X - φ 0)| ≤
      (ε / 12) * (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ)) +
        2 * B * (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * δ)) := by
    simpa [Real.norm_eq_abs, mul_sub, hdom_val] using hnorm_le
  rw [Real.dist_eq, sub_zero, abs_of_pos
    (mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg hC_pos hlm_neg)) (Real.exp_pos _))] at htail_ε
  have hmulB := (mul_lt_mul_of_pos_left htail_ε (by positivity : 0 < 2 * B)).trans_eq
    (by have := hB_pos.ne'; field_simp; ring : 2 * B * (ε / (6 * B)) = ε / 3)
  rw [Real.dist_eq] at hMφ_ε ⊢
  have htri : |(∫ X in Set.Ioi Ξ, g X * φ X) - 2 * (1 - κ) * φ 0| ≤
      |∫ X in Set.Ioi Ξ, g X * (φ X - φ 0)| +
        |-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ) * φ 0 -
          2 * (1 - κ) * φ 0| := by
    rw [show (∫ X in Set.Ioi Ξ, g X * φ X) - 2 * (1 - κ) * φ 0 =
      (∫ X in Set.Ioi Ξ, g X * (φ X - φ 0)) +
        (-(relevantCMinus ν κ S η / lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Ξ) * φ 0 -
          2 * (1 - κ) * φ 0) by linarith [hsub]]
    exact abs_add_le _ _
  change |(∫ X in Set.Ioi Ξ, g X * φ X) - 2 * (1 - κ) * φ 0| < ε; nlinarith

/-- Full distributional / Radon-measure limit of $V$:
$\int_{\mathbb{R}} V(X) \varphi(X)\,\mathrm{d}X \to 2 \varphi(0) +
\int_{\mathbb{R}} V_0(X) \varphi(X)\,\mathrm{d}X$ as $\nu \to 0^+$. -/
theorem tendsto_integral_relevantWaveDeriv_mul {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    Tendsto (fun ν ↦ ∫ X, relevantWaveDeriv ν κ S η X * φ X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * φ 0 + ∫ X, vanishingViscosityLimitDeriv S η X * φ X)) := by
  let F_reg : ℝ → ℝ → ℝ := fun ν X ↦
    (Set.Iio (-relevantXi ν κ S η)).indicator
      (fun Y ↦ η * Real.exp (lambdaPlus ν S * (Y + relevantXi ν κ S η)) * φ Y) X +
    (Set.Ioi (relevantXi ν κ S η)).indicator
      (fun Y ↦ relevantCPlus ν κ S η * Real.exp (lambdaPlus ν S * Y) * φ Y) X
  let bound : ℝ → ℝ := fun X ↦
    (η * Real.exp (2 * S) + (η + 2 * S + 1) * Real.exp (2 * S * |X|)) * ‖φ X‖
  have hbound_int : Integrable bound volume :=
    (((continuous_const.add (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)))).mul hφ.norm)
      |>.integrable_of_hasCompactSupport (hφ_cs.norm.mul_left))
  have hF_meas : ∀ ν, AEStronglyMeasurable (F_reg ν) volume := fun ν ↦
    ((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.add continuous_const)))).mul
        hφ).aestronglyMeasurable.indicator measurableSet_Iio).add
    ((((continuous_const.mul (cont_exp_mul _)).mul
      hφ).aestronglyMeasurable.indicator measurableSet_Ioi)))
  have hF_dom : ∀ᶠ ν in nhdsWithin 0 (Set.Ioi 0), ∀ X, ‖F_reg ν X‖ ≤ bound X := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds zero_lt_one),
      (tendsto_lambdaPlus_nu hS).eventually (Iio_mem_nhds (by linarith : S < 2 * S)),
      (tendsto_relevantCPlus_nu hκ₀ hκ₁ hS hη).eventually
        (Iio_mem_nhds (by linarith : η + 2 * S < η + 2 * S + 1))]
      with ν (hν : 0 < ν) hΞ1 hlp2 hCP_ub X
    have hΞ_pos := relevantXi_pos hν hκ₀ hκ₁ hS hη; have hlp_pos := lambdaPlus_pos hν hS
    have hCP_pos := relevantCPlus_pos hν hκ₀ hκ₁ hS hη
    dsimp only [F_reg, bound]
    rcases lt_or_ge X (-relevantXi ν κ S η) with hL | hL
    · rw [Set.indicator_of_mem hL, Set.indicator_of_notMem (not_lt.mpr (by linarith)), add_zero,
        norm_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hη.le).trans
          (le_add_of_nonneg_right (by positivity))) (norm_nonneg _)
    · rw [Set.indicator_of_notMem (not_lt.mpr hL), zero_add]
      by_cases hR : relevantXi ν κ S η < X
      · rw [Set.indicator_of_mem hR, norm_mul, Real.norm_of_nonneg (by positivity)]
        have hexp : Real.exp (lambdaPlus ν S * X) ≤ Real.exp (2 * S * |X|) :=
          Real.exp_le_exp.mpr (by rw [abs_of_pos (hΞ_pos.trans hR)]; nlinarith)
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul hCP_ub.le hexp (Real.exp_pos _).le (by positivity)).trans
            (le_add_of_nonneg_left (by positivity))) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hR, norm_zero]; positivity
  have hreg_lim : Tendsto (fun ν ↦ ∫ X, F_reg ν X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ X, vanishingViscosityLimitDeriv S η X * φ X)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall hF_meas) (hF_dom.mono fun _ h ↦ Eventually.of_forall h) hbound_int ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with X hX0
    rcases hX0.lt_or_gt with hlt | hgt
    · rw [vanishingViscosityLimitDeriv_of_neg hlt]
      refine (by simpa [add_zero] using ((tendsto_exp_comp ((tendsto_lambdaPlus_nu hS).mul
        ((tendsto_const_nhds (x := X)).add
          (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη)))).const_mul η).mul_const (φ X) :
        Tendsto _ _ _).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds (neg_pos.mpr hlt))]
        with ν (hν : 0 < ν) hΞ
      have := relevantXi_pos hν hκ₀ hκ₁ hS hη; dsimp only [F_reg]
      rw [Set.indicator_of_mem (by linarith : X < -relevantXi ν κ S η),
        Set.indicator_of_notMem (not_lt.mpr (by linarith : X ≤ relevantXi ν κ S η)), add_zero]
    · rw [vanishingViscosityLimitDeriv_of_pos hgt]
      refine (((tendsto_relevantCPlus_nu hκ₀ hκ₁ hS hη).mul
        (tendsto_exp_comp ((tendsto_lambdaPlus_nu hS).mul_const X))).mul_const (φ X)).congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        (tendsto_relevantXi_nu hκ₀ hκ₁ hS hη).eventually (Iio_mem_nhds hgt)]
        with ν (hν : 0 < ν) hΞ
      have := relevantXi_pos hν hκ₀ hκ₁ hS hη; dsimp only [F_reg]
      rw [Set.indicator_of_notMem (not_lt.mpr (by linarith : -relevantXi ν κ S η ≤ X)),
        Set.indicator_of_mem hΞ, zero_add]
  have hsum := ((tendsto_integral_spinodal_relevantWaveDeriv hκ₀ hκ₁ hS hη hφ).add
    (tendsto_integral_Ici_relevantCMinus_exp hκ₀ hκ₁ hS hη hφ hφ_cs)).add hreg_lim
  rw [show 2 * κ * φ 0 + 2 * (1 - κ) * φ 0 + ∫ X, vanishingViscosityLimitDeriv S η X * φ X =
      2 * φ 0 + ∫ X, vanishingViscosityLimitDeriv S η X * φ X by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hF_dom] with ν (hν : 0 < ν) hdom_ν
  let Ξ := relevantXi ν κ S η; let V := relevantWaveDeriv ν κ S η
  have hΞ_pos := relevantXi_pos hν hκ₀ hκ₁ hS hη
  have hVc : Continuous V := (isTravelingWaveDerivSol_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).1
  have h_mid_int : Integrable ((Set.Icc (-Ξ) Ξ).indicator fun X ↦ V X * φ X) volume :=
    (integrable_mul_of_cs hVc hφ hφ_cs).integrableOn.integrable_indicator measurableSet_Icc
  have h_fast_int : Integrable ((Set.Ioi Ξ).indicator fun X ↦
      relevantCMinus ν κ S η * Real.exp (lambdaMinus ν S * X) * φ X) volume :=
    (integrable_mul_of_cs (continuous_const.mul (cont_exp_mul _)) hφ hφ_cs).integrableOn
      |>.integrable_indicator measurableSet_Ioi
  have h_reg_int : Integrable (F_reg ν) volume :=
    hbound_int.mono' (hF_meas ν) (Eventually.of_forall hdom_ν)
  have hpart : (fun X ↦ V X * φ X) =
      fun a ↦ (((Set.Icc (-Ξ) Ξ).indicator fun X ↦ V X * φ X) +
        (Set.Ioi Ξ).indicator fun X ↦ relevantCMinus ν κ S η *
          Real.exp (lambdaMinus ν S * X) * φ X) a + F_reg ν a := funext fun X ↦ by
    dsimp only [Pi.add_apply, F_reg, V, Ξ]
    rcases lt_or_ge X (-relevantXi ν κ S η) with hL | hL
    · rw [Set.indicator_of_notMem (fun h : X ∈ Set.Icc _ _ ↦ hL.not_ge h.1),
        Set.indicator_of_notMem (not_lt.mpr (by linarith : X ≤ relevantXi ν κ S η)),
        Set.indicator_of_mem hL, Set.indicator_of_notMem
          (not_lt.mpr (by linarith : X ≤ relevantXi ν κ S η)),
        relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη hL.le]; ring
    · rcases le_or_gt X (relevantXi ν κ S η) with hM | hR
      · rw [Set.indicator_of_mem (show X ∈ Set.Icc _ _ from ⟨hL, hM⟩),
          Set.indicator_of_notMem (not_lt.mpr hM), Set.indicator_of_notMem (not_lt.mpr hL),
          Set.indicator_of_notMem (not_lt.mpr hM)]; ring
      · rw [Set.indicator_of_notMem (fun h : X ∈ Set.Icc _ _ ↦ hR.not_ge h.2),
          Set.indicator_of_mem hR, Set.indicator_of_notMem (not_lt.mpr hL),
          Set.indicator_of_mem hR, relevantWaveDeriv_of_le hν hκ₀ hκ₁ hS hη hR.le]; ring
  conv_rhs => rw [hpart]
  rw [integral_add (h_mid_int.add h_fast_int) h_reg_int]
  dsimp only [Pi.add_apply]
  rw [integral_add h_mid_int h_fast_int,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -Ξ ≤ Ξ),
    integral_indicator measurableSet_Ioi, ← integral_Ici_eq_integral_Ioi]

/-! ### 4. Pointwise Convergence of `U` and Headline Limit Theorem -/

private lemma intervalIntegral_exp_mul (r : ℝ) (hr : r ≠ 0) (a b : ℝ) :
    ∫ Y in a..b, Real.exp (r * Y) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hhd : ∀ Y ∈ Set.uIcc a b, HasDerivAt (fun Z ↦ Real.exp (r * Z) / r) (Real.exp (r * Y)) Y :=
    fun Y _ ↦ (((hasDerivAt_id' Y).const_mul r).exp.div_const r).congr_deriv (by simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd ((cont_exp_mul r).intervalIntegrable a b)]
  ring

/-- Limiting vanishing-viscosity wave profile $U_0(X)$, equal to
$-\kappa - \eta S^{-1} (1 - \exp(S X))$ for $X < 0$,
$2 - \kappa + (\eta + 2 S) S^{-1} (\exp(S X) - 1)$ for $X > 0$, and $1 - \kappa$ at $X = 0$. -/
noncomputable def vanishingViscosityLimitProfile (κ S η X : ℝ) : ℝ :=
  if X < 0 then -κ - η * S⁻¹ * (1 - Real.exp (S * X))
  else if 0 < X then 2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1)
  else 1 - κ

theorem vanishingViscosityLimitProfile_def (κ S η X : ℝ) :
    vanishingViscosityLimitProfile κ S η X =
      if X < 0 then -κ - η * S⁻¹ * (1 - Real.exp (S * X))
      else if 0 < X then 2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1)
      else 1 - κ := by rfl

/-- Midpoint value $U_0(0) = 1 - \kappa$ at the sharp interface. -/
@[simp, grind =] theorem vanishingViscosityLimitProfile_zero (κ S η : ℝ) :
    vanishingViscosityLimitProfile κ S η 0 = 1 - κ := by simp [vanishingViscosityLimitProfile]

/-- Evaluation of `vanishingViscosityLimitProfile` on $(-\infty, 0)$. -/
theorem vanishingViscosityLimitProfile_of_neg {κ S η X : ℝ} (hX : X < 0) :
    vanishingViscosityLimitProfile κ S η X = -κ - η * S⁻¹ * (1 - Real.exp (S * X)) := by
  simp [vanishingViscosityLimitProfile, hX]

/-- Evaluation of `vanishingViscosityLimitProfile` on $(0, \infty)$. -/
theorem vanishingViscosityLimitProfile_of_pos {κ S η X : ℝ} (hX : 0 < X) :
    vanishingViscosityLimitProfile κ S η X =
      2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1) := by
  simp [vanishingViscosityLimitProfile, not_lt.mpr hX.le, hX]

/-- Strict left-phase confinement $U_0(X) < -\kappa$ for $X < 0$. -/
theorem vanishingViscosityLimitProfile_lt_neg_kappa {κ S η X : ℝ}
    (hS : 0 < S) (hη : 0 < η) (hX : X < 0) :
    vanishingViscosityLimitProfile κ S η X < -κ := by
  rw [vanishingViscosityLimitProfile_of_neg hX]
  linarith [mul_pos (mul_pos hη (inv_pos.mpr hS))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hS hX)))]

/-- Strict right-phase confinement $\kappa < U_0(X)$ for $X > 0$ when $\kappa < 1$. -/
theorem kappa_lt_vanishingViscosityLimitProfile {κ S η X : ℝ}
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) (hX : 0 < X) :
    κ < vanishingViscosityLimitProfile κ S η X := by
  rw [vanishingViscosityLimitProfile_of_pos hX]
  linarith [mul_pos (mul_pos (by positivity : 0 < η + 2 * S) (inv_pos.mpr hS))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hS hX)))]

/-- Strict spatial monotonicity of `vanishingViscosityLimitProfile` across $\mathbb{R}$. -/
theorem strictMono_vanishingViscosityLimitProfile {κ S η : ℝ} (hS : 0 < S) (hη : 0 < η) :
    StrictMono (vanishingViscosityLimitProfile κ S η) := by
  have hp_gt : ∀ z > 0, 2 - κ < vanishingViscosityLimitProfile κ S η z := fun z hz ↦ by
    rw [vanishingViscosityLimitProfile_of_pos hz]
    linarith [mul_pos (mul_pos (by positivity : 0 < η + 2 * S) (inv_pos.mpr hS))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hS hz)))]
  intro x y hxy
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · rcases lt_trichotomy y 0 with hy0 | rfl | hy0
    · rw [vanishingViscosityLimitProfile_of_neg hx0, vanishingViscosityLimitProfile_of_neg hy0]
      linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hS))
        (mul_pos hη (inv_pos.mpr hS))]
    · rw [vanishingViscosityLimitProfile_zero]
      linarith [vanishingViscosityLimitProfile_lt_neg_kappa (κ := κ) hS hη hx0]
    · linarith [vanishingViscosityLimitProfile_lt_neg_kappa (κ := κ) hS hη hx0, hp_gt y hy0]
  · rw [vanishingViscosityLimitProfile_zero]; linarith [hp_gt y hxy]
  · rw [vanishingViscosityLimitProfile_of_pos hx0,
      vanishingViscosityLimitProfile_of_pos (hx0.trans hxy)]
    linarith [mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hS))
      (mul_pos (by positivity : 0 < η + 2 * S) (inv_pos.mpr hS))]

/-- For $S > 0$, `η ↦ vanishingViscosityLimitProfile κ S η` is injective (`Main result` part 2). -/
theorem vanishingViscosityLimitProfile_injective_eta {κ S : ℝ} (hS : 0 < S) :
    Function.Injective (vanishingViscosityLimitProfile κ S) := by
  intro η₁ η₂ hEq; have hval := congrFun hEq (-1)
  rw [vanishingViscosityLimitProfile_of_neg (by norm_num : (-1 : ℝ) < 0),
    vanishingViscosityLimitProfile_of_neg (by norm_num : (-1 : ℝ) < 0)] at hval
  have hexp_lt : Real.exp (S * (-1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hS.ne') (sub_ne_zero.mpr hexp_lt.ne'))
    (by linear_combination -hval)

/-- Pointwise left-phase convergence $U(X) \to -\kappa - \eta S^{-1} (1 - \exp(S X))$ for $X <
0$. -/
theorem tendsto_relevantWaveProfile_of_neg_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X < 0) :
    Tendsto (fun ν ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-κ - η * S⁻¹ * (1 - Real.exp (S * X)))) := by
  have hΞ0 := tendsto_relevantXi_nu hκ₀ hκ₁ hS hη; have hlp := tendsto_lambdaPlus_nu hS
  have hexp : Tendsto (fun ν ↦ Real.exp (lambdaPlus ν S * (X + relevantXi ν κ S η)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (S * X))) := by
    simpa [add_zero] using tendsto_exp_comp (hlp.mul (tendsto_const_nhds.add hΞ0))
  refine (tendsto_const_nhds.sub (((hlp.inv₀ hS.ne').const_mul η).mul
    (tendsto_const_nhds.sub hexp))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hΞ0.eventually (Iio_mem_nhds (neg_pos.mpr hX))] with ν
    (hν : 0 < ν) hΞ
  let Ξ := relevantXi ν κ S η
  rw [relevantWaveProfile_def, travelingWaveProfile_def, ← relevantWaveDeriv_def,
    waveProfileOfDeriv_eq_neg_kappa_sub]
  have hint : ∫ Y in X..(-Ξ), relevantWaveDeriv ν κ S η Y =
      (η * Real.exp (lambdaPlus ν S * Ξ)) * ∫ Y in X..(-Ξ), Real.exp (lambdaPlus ν S * Y) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun Y hY ↦ ?_
    rw [Set.uIcc_of_le (by linarith : X ≤ -Ξ)] at hY
    rw [relevantWaveDeriv_of_le_neg hν hκ₀ hκ₁ hS hη hY.2, add_comm Y Ξ, mul_add, Real.exp_add]
    ring
  rw [hint, intervalIntegral_exp_mul _ (lambdaPlus_ne_zero hν hS) X (-Ξ)]
  have he0 : Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * (-Ξ)) = 1 := by
    rw [← Real.exp_add, show lambdaPlus ν S * Ξ + lambdaPlus ν S * (-Ξ) = 0 by ring, Real.exp_zero]
  have heX : Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * X) =
      Real.exp (lambdaPlus ν S * (X + Ξ)) := by rw [← Real.exp_add]; congr 1; ring
  rw [show η * Real.exp (lambdaPlus ν S * Ξ) *
      ((Real.exp (lambdaPlus ν S * (-Ξ)) - Real.exp (lambdaPlus ν S * X)) / lambdaPlus ν S) =
      η * (lambdaPlus ν S)⁻¹ * (Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * (-Ξ)) -
        Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * X)) by ring, he0, heX]

/-- Pointwise right-phase convergence
$U(X) \to 2 - \kappa + (\eta + 2 S) S^{-1} (\exp(S X) - 1)$ for $X > 0$. -/
theorem tendsto_relevantWaveProfile_of_pos_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : 0 < X) :
    Tendsto (fun ν ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1))) := by
  have hΞ0 := tendsto_relevantXi_nu hκ₀ hκ₁ hS hη; have hlp := tendsto_lambdaPlus_nu hS
  have hCM_X : Tendsto (fun ν ↦ (relevantCMinus ν κ S η / lambdaMinus ν S) *
      Real.exp (lambdaMinus ν S * X)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_relevantCMinus_exp_of_pos_nu hκ₀ hκ₁ hS hη hX).mul (tendsto_inv_lambdaMinus_nu hS)
  have heΞ : Tendsto (fun ν ↦ Real.exp (lambdaPlus ν S * relevantXi ν κ S η))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by simpa using tendsto_exp_comp (hlp.mul hΞ0)
  have hsum := (((tendsto_const_nhds (x := κ)).add
    (tendsto_relevantCMinus_boundaryMass_nu hκ₀ hκ₁ hS hη)).add hCM_X).add
    (((tendsto_relevantCPlus_nu hκ₀ hκ₁ hS hη).mul (hlp.inv₀ hS.ne')).mul
      ((tendsto_exp_comp (hlp.mul_const X)).sub heΞ))
  rw [show κ + 2 * (1 - κ) + 0 + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1) =
      2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1) by ring] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hΞ0.eventually (Iio_mem_nhds hX)] with ν (hν : 0 < ν) hΞ
  set Ξ := relevantXi ν κ S η
  have hVc := (isTravelingWaveDerivSol_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).1
  have hInt := (satisfiesDerivConstraints_relevantWaveDeriv hν hκ₀ hκ₁ hS hη).2.2
  have hlm_ne := lambdaMinus_ne_zero hν hS; have hlp_ne := lambdaPlus_ne_zero hν hS
  rw [relevantWaveProfile_def, travelingWaveProfile_def, ← relevantWaveDeriv_def,
    waveProfileOfDeriv_eq_kappa_add hVc hInt]
  have hint : ∫ Y in Ξ..X, relevantWaveDeriv ν κ S η Y =
      relevantCMinus ν κ S η * (∫ Y in Ξ..X, Real.exp (lambdaMinus ν S * Y)) +
        relevantCPlus ν κ S η * ∫ Y in Ξ..X, Real.exp (lambdaPlus ν S * Y) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (((cont_exp_mul _).intervalIntegrable (μ := volume) Ξ X).const_mul _)
        (((cont_exp_mul _).intervalIntegrable (μ := volume) Ξ X).const_mul _)]
    exact intervalIntegral.integral_congr fun Y hY ↦
      relevantWaveDeriv_of_le hν hκ₀ hκ₁ hS hη ((Set.uIcc_of_le hΞ.le ▸ hY).1)
  rw [hint, intervalIntegral_exp_mul _ hlm_ne Ξ X, intervalIntegral_exp_mul _ hlp_ne Ξ X]
  field_simp; ring

/-- Unified pointwise convergence $U(X) \to U_0(X)$ as $\nu \to 0^+$ for $X \neq 0$. -/
theorem tendsto_relevantWaveProfile_of_ne_zero_nu {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X ≠ 0) :
    Tendsto (fun ν ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (vanishingViscosityLimitProfile κ S η X)) := by
  rcases hX.lt_or_gt with hlt | hgt
  · rw [vanishingViscosityLimitProfile_of_neg hlt]
    exact tendsto_relevantWaveProfile_of_neg_nu hκ₀ hκ₁ hS hη hlt
  · rw [vanishingViscosityLimitProfile_of_pos hgt]
    exact tendsto_relevantWaveProfile_of_pos_nu hκ₀ hκ₁ hS hη hgt

/-- **Limit of vanishing viscosity**: for fixed $0 < \kappa < 1$, $S > 0$,
and $\eta > 0$ independent of $\nu$, the relevant traveling waves satisfy `\label{AsyXi}` and
pointwise convergence `\label{ConvU}` for all $X < 0$ and $X > 0$. -/
theorem vanishingViscosity_limit_relevantWave {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    ((fun ν ↦ relevantXi ν κ S η - ν ^ 2 * S * κ / (2 * (1 - κ)) *
          Real.log (2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η)))
        =O[nhdsWithin 0 (Set.Ioi 0)]
          (fun ν ↦ (ν ^ 2 * S * κ / (2 * (1 - κ)) *
            Real.log (2 * (1 - κ) ^ 2 / (ν ^ 2 * S * η))) * ν ^ 2)) ∧
      Tendsto (fun ν ↦ relevantXi ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ X < 0, Tendsto (fun ν ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-κ - η * S⁻¹ * (1 - Real.exp (S * X))))) ∧
      (∀ X > 0, Tendsto (fun ν ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1)))) :=
  ⟨relevantXi_asymp_nu hκ₀ hκ₁ hS hη, tendsto_relevantXi_nu hκ₀ hκ₁ hS hη,
    fun _ hX ↦ tendsto_relevantWaveProfile_of_neg_nu hκ₀ hκ₁ hS hη hX,
    fun _ hX ↦ tendsto_relevantWaveProfile_of_pos_nu hκ₀ hκ₁ hS hη hX⟩

/-! ### 5. Compatibility with the Hysteretic Sharp-Interface Limit Model -/

/-- Limiting chemical-potential / pressure profile $P_0(X) := \Phi'(U_0(X))$. -/
noncomputable def vanishingViscosityLimitPressure (κ S η X : ℝ) : ℝ :=
  trilinPhiPrime κ (vanishingViscosityLimitProfile κ S η X)

theorem vanishingViscosityLimitPressure_def (κ S η X : ℝ) :
    vanishingViscosityLimitPressure κ S η X =
      trilinPhiPrime κ (vanishingViscosityLimitProfile κ S η X) := by rfl

/-- Away from $X = 0$, the limiting pressure satisfies $P_0(X) = U_0(X) - \mathrm{sgn}(X)$. -/
theorem vanishingViscosityLimitPressure_eq_sub_sign {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X ≠ 0) :
    vanishingViscosityLimitPressure κ S η X =
      vanishingViscosityLimitProfile κ S η X - Real.sign X := by
  rw [vanishingViscosityLimitPressure_def]
  rcases hX.lt_or_gt with hlt | hgt
  · rw [trilinPhiPrime_of_le_neg hκ₀ (vanishingViscosityLimitProfile_lt_neg_kappa hS hη hlt).le,
      Real.sign_of_neg hlt]; ring
  · rw [trilinPhiPrime_of_le hκ₀ (kappa_lt_vanishingViscosityLimitProfile hκ₁ hS hη hgt).le,
      Real.sign_of_pos hgt]

private lemma tendsto_nhdsWithin_zero_of_eq {f g : ℝ → ℝ} {s : Set ℝ} {v : ℝ}
    (hg : Continuous g) (hg0 : g 0 = v) (hfg : ∀ X ∈ s, f X = g X) :
    Tendsto f (nhdsWithin 0 s) (nhds v) :=
  (hg0 ▸ (hg.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun X hX ↦ (hfg X hX).symm)

/-- Spatial jump $\llbracket U_0 \rrbracket_{X = 0} = 2$ of the limiting profile across $X = 0$. -/
theorem hasSpatialJump_vanishingViscosityLimitProfile (κ S η : ℝ) :
    HasSpatialJump (vanishingViscosityLimitProfile κ S η) 0 2 :=
  ⟨-κ, 2 - κ,
    tendsto_nhdsWithin_zero_of_eq (g := fun X ↦ -κ - η * S⁻¹ * (1 - Real.exp (S * X)))
      (continuous_const.sub (continuous_const.mul (continuous_const.sub (cont_exp_mul S))))
      (by simp) (fun _ hX ↦ vanishingViscosityLimitProfile_of_neg hX),
    tendsto_nhdsWithin_zero_of_eq (g := fun X ↦ 2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1))
      (continuous_const.add (continuous_const.mul ((cont_exp_mul S).sub continuous_const)))
      (by simp) (fun _ hX ↦ vanishingViscosityLimitProfile_of_pos hX), by ring⟩

/-- Left interface trace $\lim_{X \nearrow 0} P_0(X) = 1 - \kappa$. -/
theorem tendsto_vanishingViscosityLimitPressure_nhdsLT {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    Tendsto (vanishingViscosityLimitPressure κ S η) (nhdsWithin 0 (Set.Iio 0)) (nhds (1 - κ)) :=
  tendsto_nhdsWithin_zero_of_eq (g := fun X ↦ -κ - η * S⁻¹ * (1 - Real.exp (S * X)) + 1)
    ((continuous_const.sub (continuous_const.mul (continuous_const.sub (cont_exp_mul S)))).add
      continuous_const) (by simp; ring) fun X (hX : X < 0) ↦ by
      rw [vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hX.ne,
        vanishingViscosityLimitProfile_of_neg hX, Real.sign_of_neg hX]; ring

/-- Right interface trace $\lim_{X \searrow 0} P_0(X) = 1 - \kappa$. -/
theorem tendsto_vanishingViscosityLimitPressure_nhdsGT {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    Tendsto (vanishingViscosityLimitPressure κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - κ)) :=
  tendsto_nhdsWithin_zero_of_eq
    (g := fun X ↦ 2 - κ + (η + 2 * S) * S⁻¹ * (Real.exp (S * X) - 1) - 1)
    ((continuous_const.add (continuous_const.mul ((cont_exp_mul S).sub continuous_const))).sub
      continuous_const) (by simp; ring) fun X (hX : 0 < X) ↦ by
      rw [vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hX.ne',
        vanishingViscosityLimitProfile_of_pos hX, Real.sign_of_pos hX]

/-- Zero pressure jump $\llbracket P_0 \rrbracket_{X = 0} = 0$ across $X = 0$. -/
theorem hasSpatialJump_vanishingViscosityLimitPressure {κ S η : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    HasSpatialJump (vanishingViscosityLimitPressure κ S η) 0 0 :=
  ⟨1 - κ, 1 - κ, tendsto_vanishingViscosityLimitPressure_nhdsLT hκ₀ hκ₁ hS hη,
    tendsto_vanishingViscosityLimitPressure_nhdsGT hκ₀ hκ₁ hS hη, sub_self _⟩

private lemma exp_branch_calculus {U P V : ℝ → ℝ} {S a b c X : ℝ} (hS : S ≠ 0)
    (hU : U =ᶠ[𝓝 X] fun Y ↦ a + b * S⁻¹ * Real.exp (S * Y))
    (hP : P =ᶠ[𝓝 X] fun Y ↦ a + c + b * S⁻¹ * Real.exp (S * Y))
    (hV : V =ᶠ[𝓝 X] fun Y ↦ b * Real.exp (S * Y)) (hVX : V X = b * Real.exp (S * X)) :
    HasDerivAt U (V X) X ∧ HasDerivAt P (V X) X ∧ HasDerivAt V (S * V X) X ∧
      ContDiffAt ℝ 2 P X ∧ iteratedDeriv 2 U X = S * V X ∧
      iteratedDeriv 2 P X = iteratedDeriv 2 U X := by
  let f : ℝ → ℝ := fun Y ↦ a + b * S⁻¹ * Real.exp (S * Y)
  let p : ℝ → ℝ := fun Y ↦ a + c + b * S⁻¹ * Real.exp (S * Y)
  let v : ℝ → ℝ := fun Y ↦ b * Real.exp (S * Y)
  have hdf : ∀ Y, HasDerivAt f (v Y) Y := fun Y ↦
    ((hasDerivAt_const Y a).add ((((hasDerivAt_id' Y).const_mul S).exp).const_mul
      (b * S⁻¹))).congr_deriv (by dsimp only [v]; field_simp; ring)
  have hdp : ∀ Y, HasDerivAt p (v Y) Y := fun Y ↦
    ((hasDerivAt_const Y (a + c)).add ((((hasDerivAt_id' Y).const_mul S).exp).const_mul
      (b * S⁻¹))).congr_deriv (by dsimp only [v]; field_simp; ring)
  have hdv : ∀ Y, HasDerivAt v (S * v Y) Y := fun Y ↦
    ((((hasDerivAt_id' Y).const_mul S).exp).const_mul b).congr_deriv (by dsimp only [v]; ring)
  have hcd_p : ContDiff ℝ 2 p := contDiff_const.add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hit_f : iteratedDeriv 2 f X = S * v X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = v from funext fun Y ↦ (hdf Y).deriv,
      (hdv X).deriv]
  have hit_p : iteratedDeriv 2 p X = S * v X := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv p = v from funext fun Y ↦ (hdp Y).deriv,
      (hdv X).deriv]
  exact ⟨hVX ▸ (hdf X).congr_of_eventuallyEq hU, hVX ▸ (hdp X).congr_of_eventuallyEq hP,
    hVX ▸ (hdv X).congr_of_eventuallyEq hV, hcd_p.contDiffAt.congr_of_eventuallyEq hP,
    (hU.iteratedDeriv_eq 2).trans (hit_f.trans (congrArg (S * ·) hVX.symm)),
    (hP.iteratedDeriv_eq 2).trans (hit_p.trans (hit_f.symm.trans (hU.iteratedDeriv_eq 2).symm))⟩

private lemma limitProfile_branch_calculus {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X ≠ 0) :
    HasDerivAt (vanishingViscosityLimitProfile κ S η) (vanishingViscosityLimitDeriv S η X) X ∧
      HasDerivAt (vanishingViscosityLimitPressure κ S η) (vanishingViscosityLimitDeriv S η X) X ∧
      HasDerivAt (vanishingViscosityLimitDeriv S η)
        (S * vanishingViscosityLimitDeriv S η X) X ∧
      ContDiffAt ℝ 2 (vanishingViscosityLimitPressure κ S η) X ∧
      iteratedDeriv 2 (vanishingViscosityLimitProfile κ S η) X =
        S * vanishingViscosityLimitDeriv S η X ∧
      iteratedDeriv 2 (vanishingViscosityLimitPressure κ S η) X =
        iteratedDeriv 2 (vanishingViscosityLimitProfile κ S η) X := by
  rcases hX.lt_or_gt with hlt | hgt
  · refine exp_branch_calculus (a := -κ - η * S⁻¹) (b := η) (c := 1) hS.ne' ?_ ?_ ?_
      (vanishingViscosityLimitDeriv_of_neg hlt)
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with Y hY
      rw [vanishingViscosityLimitProfile_of_neg hY]; ring
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with Y hY
      rw [vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hY.ne,
        vanishingViscosityLimitProfile_of_neg hY, Real.sign_of_neg hY]; ring
    · filter_upwards [isOpen_Iio.mem_nhds hlt] with Y hY
      exact vanishingViscosityLimitDeriv_of_neg hY
  · refine exp_branch_calculus (a := 2 - κ - (η + 2 * S) * S⁻¹) (b := η + 2 * S) (c := -1)
      hS.ne' ?_ ?_ ?_ (vanishingViscosityLimitDeriv_of_pos hgt)
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with Y hY
      rw [vanishingViscosityLimitProfile_of_pos hY]; ring
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with Y hY
      rw [vanishingViscosityLimitPressure_eq_sub_sign hκ₀ hκ₁ hS hη hY.ne',
        vanishingViscosityLimitProfile_of_pos hY, Real.sign_of_pos hY]; ring
    · filter_upwards [isOpen_Ioi.mem_nhds hgt] with Y hY
      exact vanishingViscosityLimitDeriv_of_pos hY

/-- Pressure-slope jump $\llbracket \mathrm{d}P_0 / \mathrm{d}X \rrbracket_{X = 0} = 2 S$. -/
theorem hasSpatialJump_deriv_vanishingViscosityLimitPressure {κ S η : ℝ} (hκ₀ : 0 < κ)
    (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    HasSpatialJump (deriv (vanishingViscosityLimitPressure κ S η)) 0 (2 * S) :=
  ⟨η, η + 2 * S,
    tendsto_nhdsWithin_zero_of_eq (continuous_const.mul (cont_exp_mul S)) (by simp)
      fun X (hX : X < 0) ↦ ((limitProfile_branch_calculus hκ₀ hκ₁ hS hη hX.ne).2.1.deriv).trans
        (vanishingViscosityLimitDeriv_of_neg hX),
    tendsto_nhdsWithin_zero_of_eq (continuous_const.mul (cont_exp_mul S)) (by simp)
      fun X (hX : 0 < X) ↦ ((limitProfile_branch_calculus hκ₀ hκ₁ hS hη hX.ne').2.1.deriv).trans
        (vanishingViscosityLimitDeriv_of_pos hX), by ring⟩

/-- Classical bulk ODE chain
$S U_0'(X) = S V_0(X) = V_0'(X) = U_0''(X) = P_0''(X)$ for $X \neq 0$. -/
theorem vanishingViscosityLimit_bulk_ode_chain {κ S η X : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) (hX : X ≠ 0) :
    S * deriv (vanishingViscosityLimitProfile κ S η) X =
        S * vanishingViscosityLimitDeriv S η X ∧
      S * vanishingViscosityLimitDeriv S η X =
        deriv (vanishingViscosityLimitDeriv S η) X ∧
      deriv (vanishingViscosityLimitDeriv S η) X =
        iteratedDeriv 2 (vanishingViscosityLimitProfile κ S η) X ∧
      iteratedDeriv 2 (vanishingViscosityLimitProfile κ S η) X =
        iteratedDeriv 2 (vanishingViscosityLimitPressure κ S η) X := by
  obtain ⟨hdU, _, hdV, _, hitU, hitP⟩ := limitProfile_branch_calculus hκ₀ hκ₁ hS hη hX
  exact ⟨congrArg (S * ·) hdU.deriv, hdV.deriv.symm, hdV.deriv.trans hitU.symm, hitP.symm⟩

private lemma tendsto_add_nhdsLT (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x + c) (nhdsWithin (-c) (Set.Iio (-c))) (nhdsWithin 0 (Set.Iio 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : Continuous fun x : ℝ ↦ x + c := by fun_prop
      simpa using (hc.tendsto (-c)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hx : _ < -c) ↦ show _ + c < 0 by linarith)

private lemma tendsto_add_nhdsGT (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x + c) (nhdsWithin (-c) (Set.Ioi (-c))) (nhdsWithin 0 (Set.Ioi 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : Continuous fun x : ℝ ↦ x + c := by fun_prop
      simpa using (hc.tendsto (-c)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hx : -c < _) ↦ show 0 < _ + c by linarith)

private lemma hasSpatialJump_comp_add_right {g : ℝ → ℝ} {j : ℝ} (hg : HasSpatialJump g 0 j)
    (c : ℝ) : HasSpatialJump (fun x ↦ g (x + c)) (-c) j := by
  rw [hasSpatialJump_iff] at hg ⊢; obtain ⟨lL, lR, hL, hR, hj⟩ := hg
  exact ⟨lL, lR, hL.comp (tendsto_add_nhdsLT c), hR.comp (tendsto_add_nhdsGT c), hj⟩

/-- **Compatibility with the hysteretic sharp-interface limit model (`Main result` part 2)**:
for all $0 < \kappa < 1$, $S > 0$, and $\eta > 0$, the left-moving traveling wave
$u(t, x) = U_0(x + S t)$ with interface $\xi(t) = -S t$ satisfies
`IsHystereticSharpInterfaceSol`. -/
theorem isHystereticSharpInterfaceSol_vanishingViscosityLimit {κ S η : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsHystereticSharpInterfaceSol κ (fun t ↦ -S * t)
      (travelingWave S (vanishingViscosityLimitProfile κ S η)) := by
  rw [isHystereticSharpInterfaceSol_iff, isSharpSingleInterface_iff, isBulkDiffusionSol_iff,
    satisfiesStefanCondition_iff, satisfiesHystereticFlowRule_iff]
  have hdξ : ∀ t : ℝ, HasDerivAt (fun s ↦ -S * s) (-S) t := fun t ↦
    ((hasDerivAt_id' t).const_mul (-S)).congr_deriv (mul_one (-S))
  refine ⟨⟨fun t x hx ↦ vanishingViscosityLimitProfile_lt_neg_kappa hS hη (by linarith),
    fun t x hx ↦ kappa_lt_vanishingViscosityLimitProfile hκ₁ hS hη (by linarith)⟩,
    fun t x hx ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨hdU, _, _, hcdP, hitU, hitP⟩ :=
      limitProfile_branch_calculus hκ₀ hκ₁ hS hη (fun h0 ↦ hx (by linarith) : x + S * t ≠ 0)
    have hdt : HasDerivAt (fun s ↦ travelingWave S (vanishingViscosityLimitProfile κ S η) s x)
        (S * vanishingViscosityLimitDeriv S η (x + S * t)) t :=
      (hdU.comp t ((((hasDerivAt_id' t).const_mul S).const_add x).congr_deriv
        (mul_one S))).congr_deriv (mul_comm _ S)
    have hp_eq : (fun y ↦ trilinPhiPrime κ
        (travelingWave S (vanishingViscosityLimitProfile κ S η) t y)) =
        fun y ↦ vanishingViscosityLimitPressure κ S η (y + S * t) := funext fun _ ↦ rfl
    refine ⟨hdt.differentiableAt, hp_eq ▸ hcdP.comp x (contDiffAt_id.add contDiffAt_const), ?_⟩
    rw [hdt.deriv, hp_eq,
      congrFun (iteratedDeriv_comp_add_const 2 (vanishingViscosityLimitPressure κ S η) (S * t)) x,
      hitP, hitU]
  · have hp_eq : (fun x ↦ trilinPhiPrime κ
        (travelingWave S (vanishingViscosityLimitProfile κ S η) t x)) =
        fun x ↦ vanishingViscosityLimitPressure κ S η (x + S * t) := funext fun _ ↦ rfl
    have hdp_diff : ∀ᶠ x in nhdsWithin (-S * t) {-S * t}ᶜ,
        DifferentiableAt ℝ (fun y ↦ trilinPhiPrime κ
          (travelingWave S (vanishingViscosityLimitProfile κ S η) t y)) x := by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -S * t)
      rw [hp_eq]
      exact (((limitProfile_branch_calculus hκ₀ hκ₁ hS hη
        (fun h0 ↦ hx (by linarith) : x + S * t ≠ 0)).2.1).comp x
        ((hasDerivAt_id' x).add_const (S * t))).differentiableAt
    have hdp_eq : deriv (fun x ↦ trilinPhiPrime κ
        (travelingWave S (vanishingViscosityLimitProfile κ S η) t x)) =
        fun x ↦ deriv (vanishingViscosityLimitPressure κ S η) (x + S * t) := funext fun x ↦ by
      rw [hp_eq, deriv_comp_add_const]
    have hc_eq : -(S * t) = -S * t := by ring
    refine ⟨(hdξ t).differentiableAt, hdp_diff,
      hp_eq ▸ hc_eq ▸ hasSpatialJump_comp_add_right
        (hasSpatialJump_vanishingViscosityLimitPressure hκ₀ hκ₁ hS hη) (S * t),
      hc_eq ▸ hasSpatialJump_comp_add_right
        (hasSpatialJump_vanishingViscosityLimitProfile κ S η) (S * t), 2 * S,
      hdp_eq ▸ hc_eq ▸ hasSpatialJump_comp_add_right
        (hasSpatialJump_deriv_vanishingViscosityLimitPressure hκ₀ hκ₁ hS hη) (S * t),
      by rw [(hdξ t).deriv]; ring⟩
  · have hc_eq : -(S * t) = -S * t := by ring
    exact ⟨(hdξ t).differentiableAt, 1 - κ,
      hc_eq ▸ (tendsto_vanishingViscosityLimitPressure_nhdsLT hκ₀ hκ₁ hS hη).comp
        (tendsto_add_nhdsLT (S * t)),
      hc_eq ▸ (tendsto_vanishingViscosityLimitPressure_nhdsGT hκ₀ hκ₁ hS hη).comp
        (tendsto_add_nhdsGT (S * t)),
      fun _ ↦ rfl, fun hgt ↦ by rw [(hdξ t).deriv] at hgt; linarith,
      fun hmem ↦ absurd hmem.2 (lt_irrefl _)⟩

/-- Right-moving increasing sharp-interface symmetry twin $(t, x) \mapsto -U_0(-x + S t)$ with
interface $\xi(t) = S t$ (`Main result` symmetry). -/
theorem isHystereticSharpInterfaceSol_reflectBoth_vanishingViscosityLimit {κ S η : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S) (hη : 0 < η) :
    IsHystereticSharpInterfaceSol κ (fun t ↦ S * t)
      (fun t x ↦ -travelingWave S (vanishingViscosityLimitProfile κ S η) t (-x)) := by
  simpa [neg_mul] using
    (isHystereticSharpInterfaceSol_vanishingViscosityLimit hκ₀ hκ₁ hS hη).reflectBoth

end Papers.arxiv_2311_11573
