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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Bilinear Limiting Case as $\kappa \to 0^+$

Formalizes the bilinear limit $\kappa \to 0^+$ for the vanishing-viscosity
relevant traveling waves of viscous forward-backward diffusion, together with the sharp-interface
derivative jump, non-$C^1$ regularity, inhomogeneous linear distributional ODE, and 2D viscous
diffusion PDE at $\kappa = 0$, for Carina Geldhauser, Michael Herrmann, and Dirk Janßen,
*Traveling phase interfaces in viscous forward-backward diffusion equations* (`arXiv:2311.11573v1`,
`paper.tex`, lines 1251–1399).

## Main declarations
* Small-$\kappa$ asymptotics: `coeffDMinus_asymp_kappa`,
  `coeffDPlus_asymp_kappa`, `tendsto_coeffDPlus_kappa`, `tauMM_mul_coeffDMinus_asymp_kappa`,
  `tauMP_mul_coeffDPlus_asymp_kappa`, `tauPM_mul_coeffDMinus_asymp_kappa`,
  `tauPP_mul_coeffDPlus_asymp_kappa`.
* Interface half-width asymptotics: `relevantXi_le_div`,
  `relevantXi_isBigO_kappa`, `tendsto_relevantXi_kappa`, `exp_two_muMinus_relevantXi_asymp_kappa`,
  `exp_two_muPlus_relevantXi_asymp_kappa`, `relevantXi_asymp_kappa`, `relevantXi_asymp_kappa_rel`.
* Outer coefficients, bilinear limit profile, and `\label{ThmConv2}`:
  `coeffCMinus_relevant_asymp_kappa`, `coeffCPlus_relevant_asymp_kappa`,
  `coeffAPlus_relevant_asymp_kappa`, `tendsto_relevantWaveDeriv_of_neg`,
  `tendsto_relevantWaveDeriv_of_pos`, `bilinearLimitProfile`, `tendsto_relevantWaveProfile_kappa`,
  `bilinearLimit_relevantWave`.
* Sharp interface and distributional equations at $\kappa = 0$ (lines 1251, 1393–1399):
  `continuous_bilinearLimitProfile`, `strictMono_bilinearLimitProfile`,
  `bilinearLimitProfile_lt_zero`, `bilinearLimitProfile_pos`, `sign_bilinearLimitProfile_eq`,
  `isSharpSingleInterface_bilinearLimitProfile`, `hasSpatialJump_deriv_bilinearLimitProfile`,
  `not_contDiff_one_bilinearLimitProfile`, `bilinearLimitProfile_distributional_ode`,
  `isViscousDiffusionSol_bilinearLimitProfile`.

## Source correspondence
* Lines 1251–1399 (`\label{ThmConv2}`, `\label{X2}`–`\label{X6}`): small-$\kappa$ expansions,
  pointwise convergence of $V$ and $U$, derivative jump, 1D distributional ODE, and 2D PDE.

## Formalization Notes
None.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2311_11573

/-! ### 1. Elementary Small-$\kappa$ Asymptotics -/

private lemma isBigO_kappa_one :
    (fun κ : ℝ ↦ κ) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [Real.norm_of_nonneg h0.le, norm_one, mul_one]; exact h1.le
private lemma isBigO_sq_kappa :
    (fun κ : ℝ ↦ κ ^ 2) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ : ℝ ↦ κ) := by
  refine IsBigO.of_bound 1 ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (sq_nonneg κ), Real.norm_of_nonneg h0.le, one_mul]; nlinarith
private lemma isBigO_mul_const_right {l : Filter ℝ} {f g : ℝ → ℝ} (hf : f =O[l] g) (c : ℝ) :
    (fun x ↦ f x * c) =O[l] g :=
  (hf.const_mul_left c).congr' (Eventually.of_forall fun _ ↦ mul_comm _ _) EventuallyEq.rfl
private lemma tendsto_of_sub_isBigO_kappa {f : ℝ → ℝ} {c : ℝ}
    (hO : (fun κ ↦ f κ - c) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ)) :
    Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) := by
  simpa using (hO.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0))
    |>.add_const c)
private lemma isBigO_add_sub_kappa {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun κ ↦ f κ - a) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ))
    (hg : (fun κ ↦ g κ - b) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ)) :
    (fun κ ↦ (f κ + g κ) - (a + b)) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
  (hf.add hg).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
private lemma isBigO_mul_sub_kappa {f g : ℝ → ℝ} {a b : ℝ}
    (hf : (fun κ ↦ f κ - a) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ))
    (hg : (fun κ ↦ g κ - b) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ)) :
    (fun κ ↦ f κ * g κ - a * b) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hf1 : f =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    simpa using (hf.trans isBigO_kappa_one).add (isBigO_const_const a one_ne_zero _)
  exact ((show (fun κ ↦ f κ * (g κ - b)) =O[nhdsWithin 0 (Set.Ioi 0)] fun κ ↦ κ by
      simpa using hf1.mul hg).add (isBigO_mul_const_right hf b)).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
private lemma isBigO_div_sub_kappa {f g : ℝ → ℝ} {a b : ℝ} (hb : b ≠ 0)
    (hf : (fun κ ↦ f κ - a) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ))
    (hg : (fun κ ↦ g κ - b) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ)) :
    (fun κ ↦ f κ / g κ - a / b) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hinv : (fun κ ↦ (g κ)⁻¹ - b⁻¹) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
    ((hasDerivAt_inv hb).isBigO_sub.comp_tendsto (tendsto_of_sub_isBigO_kappa hg)).trans hg
  simpa only [div_eq_mul_inv] using isBigO_mul_sub_kappa hf hinv
private lemma muMinus_isBigO_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ muMinus ν κ S) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  simpa using ((muMinus_asymp_kappa hν hS).trans isBigO_sq_kappa).add
    ((isBigO_refl (fun κ : ℝ ↦ κ) _).const_mul_left (-S))
private lemma kappa_mul_muPlus_asymp {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    (fun κ ↦ κ * muPlus ν κ S - 1 / (ν ^ 2 * S))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine ((isBigO_refl (fun κ : ℝ ↦ κ) _).mul (muPlus_asymp_kappa hν hS)).congr' ?_
    (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have := hκ.ne'; have := hν.ne'; have := hS.ne'; field_simp
private lemma coeffDMinus_div_kappa_asymp {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ coeffDMinus ν κ S η / κ - lambdaMinus ν S * ν ^ 2 * S * η)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hm : (fun κ ↦ κ * muMinus ν κ S) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
    (show (fun κ ↦ κ * muMinus ν κ S) =O[nhdsWithin 0 (Set.Ioi 0)] fun κ ↦ κ ^ 2 by
      simpa [sq] using (isBigO_refl (fun κ : ℝ ↦ κ) _).mul (muMinus_isBigO_kappa hν hS)).trans
      isBigO_sq_kappa
  have hden : (fun κ ↦ κ * (tauPP ν κ S - tauPM ν κ S) - 1 / (ν ^ 2 * S))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := ((kappa_mul_muPlus_asymp hν hS).sub
    hm).congr' (Eventually.of_forall fun κ ↦ by dsimp only; rw [tauPP_sub_tauPM]; ring) .rfl
  have hnum : (fun κ ↦ tauPP ν κ S * η - lambdaMinus ν S * η)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
    simpa [sub_mul] using isBigO_mul_const_right (tauPP_asymp_kappa hν hS) η
  refine (isBigO_div_sub_kappa (by positivity) hnum hden).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have := hκ.ne'; have := hν.ne'; have := hS.ne'
  have := (tauPP_sub_tauPM_pos hν hκ.ne' hS).ne'; rw [coeffDMinus_def]; field_simp

/-- Small-$\kappa$ asymptotic $D_- = \lambda_- \nu^2 S \kappa \eta + O(\kappa^2)$. -/
theorem coeffDMinus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ coeffDMinus ν κ S η - lambdaMinus ν S * ν ^ 2 * S * κ * η)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ ^ 2) := by
  refine ((isBigO_refl (fun κ : ℝ ↦ κ) _).mul (coeffDMinus_div_kappa_asymp hν hS η)).congr' ?_
    (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ); have := hκ.ne'; field_simp

private lemma coeffDMinus_isBigO_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ coeffDMinus ν κ S η) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hlin : (fun κ ↦ lambdaMinus ν S * ν ^ 2 * S * κ * η)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
    ((isBigO_refl (fun κ : ℝ ↦ κ) _).const_mul_left (lambdaMinus ν S * ν ^ 2 * S * η)).congr'
      (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  simpa using ((coeffDMinus_asymp_kappa hν hS η).trans isBigO_sq_kappa).add hlin

/-- Small-$\kappa$ asymptotic $D_+ = \eta + O(\kappa)$ as $\kappa \to 0^+$. -/
theorem coeffDPlus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ coeffDPlus ν κ S η - η) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine (coeffDMinus_isBigO_kappa hν hS η).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  linarith [coeffDMinus_add_coeffDPlus hν hκ.ne' hS η]

/-- Limit $D_+ \to \eta$ as $\kappa \to 0^+$. -/
theorem tendsto_coeffDPlus_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    Tendsto (fun κ ↦ coeffDPlus ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds η) :=
  tendsto_of_sub_isBigO_kappa (coeffDPlus_asymp_kappa hν hS η)

/-- Small-$\kappa$ asymptotic $\tau_{--} D_- = -\lambda_- \eta + O(\kappa)$. -/
theorem tauMM_mul_coeffDMinus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ tauMM ν κ S * coeffDMinus ν κ S η - (-lambdaMinus ν S * η))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hMM : (fun κ ↦ κ * tauMM ν κ S - (-1 / (ν ^ 2 * S)))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
    refine ((isBigO_refl (fun κ : ℝ ↦ κ) _).mul (tauMM_asymp_kappa hν hS)).congr' ?_
      (Eventually.of_forall fun _ ↦ by ring)
    filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hκ.ne'; have := hν.ne'; have := hS.ne'; field_simp
  refine (isBigO_mul_sub_kappa hMM (coeffDMinus_div_kappa_asymp hν hS η)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have := hκ.ne'; have := hν.ne'; have := hS.ne'; field_simp

/-- Small-$\kappa$ asymptotic $\tau_{-+} D_+ = \lambda_+ \eta + O(\kappa)$. -/
theorem tauMP_mul_coeffDPlus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ tauMP ν κ S * coeffDPlus ν κ S η - lambdaPlus ν S * η)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) :=
  isBigO_mul_sub_kappa (tauMP_asymp_kappa hν hS) (coeffDPlus_asymp_kappa hν hS η)

/-- Small-$\kappa$ asymptotic $\tau_{++} D_+ = \lambda_- \eta + O(\kappa)$. -/
theorem tauPP_mul_coeffDPlus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ tauPP ν κ S * coeffDPlus ν κ S η - lambdaMinus ν S * η)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) :=
  isBigO_mul_sub_kappa (tauPP_asymp_kappa hν hS) (coeffDPlus_asymp_kappa hν hS η)

/-- Small-$\kappa$ asymptotic $\tau_{+-} D_- = -\lambda_- \eta + O(\kappa)$. -/
theorem tauPM_mul_coeffDMinus_asymp_kappa {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    (fun κ ↦ tauPM ν κ S * coeffDMinus ν κ S η - (-lambdaMinus ν S * η))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine (tauPP_mul_coeffDPlus_asymp_kappa hν hS η).neg_left.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  linarith [tauPM_mul_coeffDMinus_add_tauPP_mul_coeffDPlus hν hκ.ne' hS η]

/-! ### 2. Interface Half-Width Asymptotics -/

private lemma coeffDMinus_exp_div_bounds {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (hS : 0 < S) (hη : 0 < η) :
    2 * coeffDMinus ν κ S η * relevantXi ν κ S η ≤ coeffDMinus ν κ S η *
        ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S) ∧
      coeffDMinus ν κ S η *
        ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S) ≤ 0 := by
  have hΞ := relevantXi_pos hν hκ₀ hκ₁ hS hη; have hDm := coeffDMinus_lt_zero hν hκ₀ hκ₁ hS hη
  have hmm := muMinus_lt_zero hν hκ₀.ne' hS
  have hdiv : (Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S ≤
      2 * relevantXi ν κ S η := (div_le_iff_of_neg hmm).mpr
    (by linarith [Real.add_one_le_exp (2 * muMinus ν κ S * relevantXi ν κ S η)])
  have he : Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1 ≤ 0 := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : 2 * muMinus ν κ S * relevantXi ν κ S η ≤ 0)]
  exact ⟨(mul_le_mul_of_nonpos_left hdiv hDm.le).trans_eq' (by ring),
    mul_nonpos_of_nonpos_of_nonneg hDm.le (div_nonneg_of_nonpos he hmm.le)⟩

/-- Upper bound $\Xi \le \kappa / \eta$ for $\nu > 0$, $0 < \kappa < 1$, $S > 0$, $\eta > 0$. -/
theorem relevantXi_le_div {ν κ S η : ℝ} (hν : 0 < ν) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (hS : 0 < S)
    (hη : 0 < η) : relevantXi ν κ S η ≤ κ / η := by
  have hDp := coeffDPlus_pos hν hκ₀ hκ₁ hS hη; have hmp := muPlus_pos hν hκ₀.ne' hS
  have hdiv : 2 * relevantXi ν κ S η ≤
      (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S := (le_div_iff₀
    hmp).mpr (by linarith [Real.add_one_le_exp (2 * muPlus ν κ S * relevantXi ν κ S η)])
  have hp_lb : 2 * coeffDPlus ν κ S η * relevantXi ν κ S η ≤ coeffDPlus ν κ S η *
      ((Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S) :=
    (mul_le_mul_of_nonneg_left hdiv hDp.le).trans_eq' (by ring)
  have hm_lb := (coeffDMinus_exp_div_bounds hν hκ₀ hκ₁ hS hη).1
  have hInt := interfaceIntegralFun_relevantXi hν hκ₀ hκ₁ hS hη
  rw [interfaceIntegralFun_eq_exp hν hκ₀.ne' hS] at hInt
  exact (le_div_iff₀ hη).mpr (by nlinarith [coeffDMinus_add_coeffDPlus hν hκ₀.ne' hS η])

/-- Order bound $\Xi = O(\kappa)$ as $\kappa \to 0^+$. -/
theorem relevantXi_isBigO_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ relevantXi ν κ S η) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine IsBigO.of_bound (1 / η) ?_; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [Real.norm_of_nonneg (relevantXi_pos hν h0 h1 hS hη).le, Real.norm_of_nonneg h0.le]
  exact (relevantXi_le_div hν h0 h1 hS hη).trans_eq (by ring)

/-- Vanishing interface half-width $\Xi \to 0$ as $\kappa \to 0^+$. -/
theorem tendsto_relevantXi_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    Tendsto (fun κ ↦ relevantXi ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  tendsto_of_sub_isBigO_kappa (by simpa using relevantXi_isBigO_kappa hν hS hη)

private lemma exp_sub_one_isBigO {f g : ℝ → ℝ} (hf : f =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] g)
    (ht : Tendsto f (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0)) :
    (fun κ ↦ Real.exp (f κ) - 1) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] g :=
  IsBigO.trans (by simpa only [Function.comp_def, Real.exp_zero, sub_zero] using
    (Real.hasDerivAt_exp 0).isBigO_sub.comp_tendsto ht) hf
private lemma exp_const_mul_relevantXi_asymp {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (r : ℝ) : (fun κ ↦ Real.exp (r * relevantXi ν κ S η) - 1)
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
  exp_sub_one_isBigO ((relevantXi_isBigO_kappa hν hS hη).const_mul_left r)
    (by simpa using (tendsto_relevantXi_kappa hν hS hη).const_mul r)
private lemma log_sub_isBigO_kappa {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : (fun κ ↦ f κ - c) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ)) :
    (fun κ ↦ Real.log (f κ) - Real.log c) =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) :=
  ((Real.hasDerivAt_log hc.ne').isBigO_sub.comp_tendsto (tendsto_of_sub_isBigO_kappa hf)).trans hf

/-- Small-$\kappa$ asymptotic $\exp(2 \mu_- \Xi) = 1 + O(\kappa^2)$. -/
theorem exp_two_muMinus_relevantXi_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ ^ 2) := by
  have h1 := ((muMinus_isBigO_kappa hν hS).const_mul_left 2).mul (relevantXi_isBigO_kappa hν hS hη)
  have ht := Tendsto.mul ((tendsto_muMinus_kappa hν hS).const_mul 2)
    (tendsto_relevantXi_kappa hν hS hη)
  exact exp_sub_one_isBigO (by simpa [sq, mul_assoc] using h1) (by simpa using ht)

/-- Small-$\kappa$ asymptotic $\exp(2 \mu_+ \Xi) = 1 + \frac{2}{\nu^2 S \eta} + O(\kappa)$. -/
theorem exp_two_muPlus_relevantXi_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - (1 + 2 / (ν ^ 2 * S * η)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hIm : (fun κ ↦ coeffDMinus ν κ S η *
      ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ ^ 2) := by
    refine (IsBigO.of_bound 1 ?_).trans (show (fun κ ↦ 2 * coeffDMinus ν κ S η *
        relevantXi ν κ S η) =O[nhdsWithin 0 (Set.Ioi 0)] fun κ ↦ κ ^ 2 by
      simpa [sq, mul_assoc] using ((coeffDMinus_isBigO_kappa hν hS η).const_mul_left 2).mul
        (relevantXi_isBigO_kappa hν hS hη))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
    obtain ⟨hlb, hub⟩ := coeffDMinus_exp_div_bounds hν h0 h1 hS hη
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonpos hub, abs_of_nonpos (by linarith)]
    linarith
  have hIp : (fun κ ↦ coeffDPlus ν κ S η *
      (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / (κ * muPlus ν κ S) - 2)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
    obtain ⟨C, hC⟩ := hIm.bound; refine IsBigO.of_bound C ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hC] with κ ⟨h0, h1⟩ hκC
    have hInt := interfaceIntegralFun_relevantXi hν h0 h1 hS hη
    rw [interfaceIntegralFun_eq_exp hν h0.ne' hS] at hInt
    have hκ0 := h0.ne'; have hm0 := muPlus_ne_zero hν hκ0 hS
    have hstep : coeffDPlus ν κ S η *
        (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / (κ * muPlus ν κ S) * κ =
        coeffDPlus ν κ S η *
          ((Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / muPlus ν κ S) := by field_simp
    rw [show coeffDPlus ν κ S η *
        (Real.exp (2 * muPlus ν κ S * relevantXi ν κ S η) - 1) / (κ * muPlus ν κ S) - 2 =
        -(coeffDMinus ν κ S η *
          ((Real.exp (2 * muMinus ν κ S * relevantXi ν κ S η) - 1) / muMinus ν κ S)) / κ by
      rw [eq_div_iff hκ0, sub_mul, hstep]; linarith [hInt],
      norm_div, norm_neg, Real.norm_of_nonneg h0.le, div_le_iff₀ h0]
    rw [Real.norm_of_nonneg (sq_nonneg κ)] at hκC; nlinarith
  refine (isBigO_mul_sub_kappa hIp (isBigO_div_sub_kappa hη.ne' (kappa_mul_muPlus_asymp hν hS)
    (coeffDPlus_asymp_kappa hν hS η))).congr' ?_ EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  have := (coeffDPlus_pos hν h0 h1 hS hη).ne'; have := muPlus_ne_zero hν h0.ne' hS
  have := h0.ne'; have := hν.ne'; have := hS.ne'; have := hη.ne'; field_simp; ring

/-- Small-$\kappa$ asymptotic $\Xi = \frac{\nu^2 S \kappa}{2} \ln(1 + \frac{2}{\nu^2 S \eta}) +
O(\kappa^2)$. -/
theorem relevantXi_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ relevantXi ν κ S η - ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η)))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ ^ 2) := by
  have hlog : (fun κ ↦ 2 * muPlus ν κ S * relevantXi ν κ S η -
      Real.log (1 + 2 / (ν ^ 2 * S * η))) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
    simpa [Real.log_exp] using log_sub_isBigO_kappa (by positivity)
      (exp_two_muPlus_relevantXi_asymp_kappa hν hS hη)
  have hden : (fun κ ↦ 2 * (κ * muPlus ν κ S) - 2 * (1 / (ν ^ 2 * S)))
      =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun κ ↦ κ) := by
    simpa [mul_sub] using (kappa_mul_muPlus_asymp hν hS).const_mul_left 2
  refine ((isBigO_refl (fun κ : ℝ ↦ κ) _).mul
    (isBigO_div_sub_kappa (by positivity) hlog hden)).congr' ?_
      (Eventually.of_forall fun _ ↦ by ring)
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  have := hκ.ne'; have := muPlus_ne_zero hν hκ.ne' hS; have := hν.ne'; have := hS.ne'; field_simp

/-- Multiplicative small-$\kappa$ asymptotic
$\Xi = \frac{\nu^2 S \kappa}{2} \ln(1 + \frac{2}{\nu^2 S \eta})(1 + O(\kappa))$. -/
theorem relevantXi_asymp_kappa_rel {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ relevantXi ν κ S η - ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η)))
      =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun κ ↦ (ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η))) * κ) := by
  set m := ν ^ 2 * S / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η))
  have hm : 0 < m := mul_pos (by positivity)
    (Real.log_pos (by linarith [show 0 < 2 / (ν ^ 2 * S * η) by positivity]))
  refine (relevantXi_asymp_kappa hν hS hη).trans (IsBigO.of_bound (1 / m) ?_)
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  rw [show ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η)) * κ = m * κ ^ 2 by
      dsimp only [m]; ring,
    Real.norm_of_nonneg (sq_nonneg κ), Real.norm_of_nonneg (by positivity), ← mul_assoc,
    one_div_mul_cancel hm.ne', one_mul]

/-! ### 3. Wave Coefficients, Bilinear Limit Profile, and `\label{ThmConv2}` -/

private lemma exp_mul_self_two (r x : ℝ) :
    Real.exp (r * x) * Real.exp (r * x) = Real.exp (2 * r * x) := by
  rw [← Real.exp_add]; congr 1; ring
private lemma tendsto_real_exp {l : Filter ℝ} {f : ℝ → ℝ} {a : ℝ} (hf : Tendsto f l (nhds a)) :
    Tendsto (fun x ↦ Real.exp (f x)) l (nhds (Real.exp a)) :=
  (Real.continuous_exp.tendsto a).comp hf
private lemma intervalIntegral_exp_const_mul (r : ℝ) (hr : r ≠ 0) (a b : ℝ) :
    ∫ Y in a..b, Real.exp (r * Y) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hhd : ∀ Y ∈ Set.uIcc a b, HasDerivAt (fun Z ↦ Real.exp (r * Z) / r) (Real.exp (r * Y)) Y :=
    fun Y _ ↦ (((hasDerivAt_id' Y).const_mul r).exp.div_const r).congr_deriv (by simp [hr])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]; ring

/-- Small-$\kappa$ asymptotic $C_- = -\frac{\lambda_-}{\lambda_+ - \lambda_-} \frac{2}{\nu^2 S} +
O(\kappa)$ for the relevant wave. -/
theorem coeffCMinus_relevant_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ coeffCMinus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η)
        (relevantBPlus ν κ S η) -
        (-(lambdaMinus ν S / (lambdaPlus ν S - lambdaMinus ν S)) * (2 / (ν ^ 2 * S))))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hsum := isBigO_add_sub_kappa
    (isBigO_mul_sub_kappa (tauPM_mul_coeffDMinus_asymp_kappa hν hS η)
      ((exp_two_muMinus_relevantXi_asymp_kappa hν hS hη).trans isBigO_sq_kappa))
    (isBigO_mul_sub_kappa (tauPP_mul_coeffDPlus_asymp_kappa hν hS η)
      (exp_two_muPlus_relevantXi_asymp_kappa hν hS hη))
  have hexp := isBigO_mul_const_right (exp_const_mul_relevantXi_asymp hν hS hη (-lambdaMinus ν S))
    (1 / (lambdaMinus ν S - lambdaPlus ν S))
  refine (isBigO_mul_sub_kappa hsum (by simpa [sub_mul, one_mul] using hexp)).congr' ?_ .rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [coeffCMinus_def, relevantBMinus_eq hν h0 h1 hS hη, relevantBPlus_eq hν h0 h1 hS hη]
  have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne
  have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have := hν.ne'; have := hS.ne'; have := hη.ne'; simp_rw [mul_assoc, exp_mul_self_two]
  field_simp; ring

/-- Small-$\kappa$ asymptotic $C_+ = \eta + \frac{2}{\nu^2 S} \frac{\lambda_+}{\lambda_+ -
\lambda_-} + O(\kappa)$ for the relevant wave. -/
theorem coeffCPlus_relevant_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ coeffCPlus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η)
        (relevantBPlus ν κ S η) -
        (η + (2 / (ν ^ 2 * S)) * (lambdaPlus ν S / (lambdaPlus ν S - lambdaMinus ν S))))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  have hsum := isBigO_add_sub_kappa
    (isBigO_mul_sub_kappa (tauMM_mul_coeffDMinus_asymp_kappa hν hS η)
      ((exp_two_muMinus_relevantXi_asymp_kappa hν hS hη).trans isBigO_sq_kappa))
    (isBigO_mul_sub_kappa (tauMP_mul_coeffDPlus_asymp_kappa hν hS η)
      (exp_two_muPlus_relevantXi_asymp_kappa hν hS hη))
  have hexp := isBigO_mul_const_right (exp_const_mul_relevantXi_asymp hν hS hη (-lambdaPlus ν S))
    (1 / (lambdaPlus ν S - lambdaMinus ν S))
  refine (isBigO_mul_sub_kappa hsum (by simpa [sub_mul, one_mul] using hexp)).congr' ?_ .rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [coeffCPlus_def, relevantBMinus_eq hν h0 h1 hS hη, relevantBPlus_eq hν h0 h1 hS hη]
  have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have := hν.ne'; have := hS.ne'; have := hη.ne'; simp_rw [mul_assoc, exp_mul_self_two]
  field_simp; ring

/-- Small-$\kappa$ asymptotic $A_+ = \eta + O(\kappa)$ for the relevant wave. -/
theorem coeffAPlus_relevant_asymp_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    (fun κ ↦ coeffAPlus ν κ S (relevantXi ν κ S η) (relevantBMinus ν κ S η)
        (relevantBPlus ν κ S η) - η) =O[nhdsWithin 0 (Set.Ioi 0)] (fun κ ↦ κ) := by
  refine ((exp_const_mul_relevantXi_asymp hν hS hη (lambdaPlus ν S)).const_mul_left η).congr' ?_
    EventuallyEq.rfl
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
  rw [coeffAPlus_relevant_eq hν h0 h1 hS hη]; ring

/-- Pointwise limit $V(X) \to \eta \exp(\lambda_+ X)$ as $\kappa \to 0^+$ for $X < 0$
(lines 1376–1378). -/
theorem tendsto_relevantWaveDeriv_of_neg {ν S η X : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (hX : X < 0) : Tendsto (fun κ ↦ relevantWaveDeriv ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (η * Real.exp (lambdaPlus ν S * X))) := by
  have harg := ((tendsto_relevantXi_kappa hν hS hη).const_add X).const_mul (lambdaPlus ν S)
  refine ((tendsto_real_exp (by simpa using harg)).const_mul η).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_relevantXi_kappa hν hS hη).eventually (Iio_mem_nhds (neg_pos.mpr hX))]
    with κ ⟨h0, h1⟩ hΞlt
  exact (relevantWaveDeriv_of_le_neg hν h0 h1 hS hη (by linarith [Set.mem_Iio.mp hΞlt])).symm

/-- Pointwise limit $V(X) \to \eta \exp(\lambda_+ X) + \frac{2}{\nu^2 S (\lambda_+ - \lambda_-)}
(\lambda_+ \exp(\lambda_+ X) - \lambda_- \exp(\lambda_- X))$ for $X > 0$ (lines 1376–1378). -/
theorem tendsto_relevantWaveDeriv_of_pos {ν S η X : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (hX : 0 < X) : Tendsto (fun κ ↦ relevantWaveDeriv ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (η * Real.exp (lambdaPlus ν S * X) +
        2 / (ν ^ 2 * S * (lambdaPlus ν S - lambdaMinus ν S)) *
          (lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) -
            lambdaMinus ν S * Real.exp (lambdaMinus ν S * X)))) := by
  have hlim := ((tendsto_of_sub_isBigO_kappa (coeffCMinus_relevant_asymp_kappa hν hS hη)).mul_const
    (Real.exp (lambdaMinus ν S * X))).add ((tendsto_of_sub_isBigO_kappa
    (coeffCPlus_relevant_asymp_kappa hν hS hη)).mul_const (Real.exp (lambdaPlus ν S * X)))
  rw [show (-(lambdaMinus ν S / (lambdaPlus ν S - lambdaMinus ν S)) * (2 / (ν ^ 2 * S))) *
        Real.exp (lambdaMinus ν S * X) +
      (η + 2 / (ν ^ 2 * S) * (lambdaPlus ν S / (lambdaPlus ν S - lambdaMinus ν S))) *
        Real.exp (lambdaPlus ν S * X) =
      η * Real.exp (lambdaPlus ν S * X) + 2 / (ν ^ 2 * S * (lambdaPlus ν S - lambdaMinus ν S)) *
        (lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) -
          lambdaMinus ν S * Real.exp (lambdaMinus ν S * X)) by
    have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
    have := hν.ne'; have := hS.ne'; field_simp; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (tendsto_relevantXi_kappa hν hS hη).eventually (Iio_mem_nhds hX)] with κ ⟨h0, h1⟩ hΞlt
  rw [relevantWaveDeriv_eq]
  exact (waveDerivProfile_of_le hν hS (relevantXi_pos hν h0 h1 hS hη).le
    (Set.mem_Iio.mp hΞlt).le).symm

/-- Bilinear limiting wave profile $U_0(X)$ as $\kappa \to 0^+$. -/
noncomputable def bilinearLimitProfile (ν S η X : ℝ) : ℝ :=
  η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) + if X < 0 then 0
    else 2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
      (Real.exp (lambdaPlus ν S * X) - Real.exp (lambdaMinus ν S * X))

/-- Function-level unfolding of `bilinearLimitProfile`. -/
theorem bilinearLimitProfile_def (ν S η : ℝ) : bilinearLimitProfile ν S η = fun X ↦
    η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) + if X < 0 then 0
      else 2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
        (Real.exp (lambdaPlus ν S * X) - Real.exp (lambdaMinus ν S * X)) := by rfl

/-- Pointwise evaluation formula for `bilinearLimitProfile`. -/
@[simp, grind =] theorem bilinearLimitProfile_apply (ν S η X : ℝ) :
    bilinearLimitProfile ν S η X =
      η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) + if X < 0 then 0
        else 2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
          (Real.exp (lambdaPlus ν S * X) - Real.exp (lambdaMinus ν S * X)) := by rfl

/-- Left-branch formula of `bilinearLimitProfile` for $X < 0$. -/
theorem bilinearLimitProfile_of_lt_zero {ν S η X : ℝ} (hX : X < 0) :
    bilinearLimitProfile ν S η X = η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) := by
  simp [bilinearLimitProfile_apply, hX]

/-- Closed left-branch formula of `bilinearLimitProfile` for $X \le 0$. -/
theorem bilinearLimitProfile_of_le_zero {ν S η X : ℝ} (hX : X ≤ 0) :
    bilinearLimitProfile ν S η X = η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) := by
  rcases hX.lt_or_eq with hlt | rfl <;> simp [bilinearLimitProfile_apply, *]

/-- Right-branch formula of `bilinearLimitProfile` for $X \ge 0$. -/
theorem bilinearLimitProfile_of_nonneg {ν S η X : ℝ} (hX : 0 ≤ X) :
    bilinearLimitProfile ν S η X = η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) +
      2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
        (Real.exp (lambdaPlus ν S * X) - Real.exp (lambdaMinus ν S * X)) := by
  simp [bilinearLimitProfile_apply, not_lt.mpr hX]

/-- Zero normalization $U_0(0) = 0$ for `bilinearLimitProfile`. -/
theorem bilinearLimitProfile_zero (ν S η : ℝ) : bilinearLimitProfile ν S η 0 = 0 := by
  simp [bilinearLimitProfile_apply]

/-- Pointwise convergence $U(X) \to U_0(X)$ on $\mathbb{R}$ as $\kappa \to 0^+$
(`\label{ThmConv2}`, lines 1269–1270). -/
theorem tendsto_relevantWaveProfile_kappa {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (X : ℝ) : Tendsto (fun κ ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bilinearLimitProfile ν S η X)) := by
  have hκ_lim : Tendsto (fun κ : ℝ ↦ κ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)
  have hlp0 := lambdaPlus_ne_zero hν hS; have hlm0 := lambdaMinus_ne_zero hν hS
  rcases lt_trichotomy X 0 with hXlt | rfl | hXgt
  · rw [bilinearLimitProfile_of_lt_zero hXlt]
    have harg := ((tendsto_relevantXi_kappa hν hS hη).const_add X).const_mul (lambdaPlus ν S)
    have he := tendsto_real_exp (a := lambdaPlus ν S * X) (by simpa using harg)
    refine (show Tendsto (fun κ ↦ -κ + η / lambdaPlus ν S *
        (Real.exp (lambdaPlus ν S * (X + relevantXi ν κ S η)) - 1)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1))) by
      simpa using hκ_lim.neg.add ((he.sub_const 1).const_mul (η / lambdaPlus ν S))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_relevantXi_kappa hν hS hη).eventually (Iio_mem_nhds (neg_pos.mpr hXlt))]
      with κ ⟨h0, h1⟩ hΞlt
    set Ξ := relevantXi ν κ S η
    rw [relevantWaveProfile_def, travelingWaveProfile_def, waveProfileOfDeriv_apply,
      ← relevantWaveDeriv_def, show ∫ Y in (-Ξ)..X, relevantWaveDeriv ν κ S η Y =
        ∫ Y in (-Ξ)..X, η * Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * Y) from
        intervalIntegral.integral_congr fun Y hY ↦ by
          rw [Set.uIcc_of_ge (by linarith [Set.mem_Iio.mp hΞlt] : X ≤ -Ξ)] at hY
          rw [relevantWaveDeriv_of_le_neg hν h0 h1 hS hη hY.2, mul_add, Real.exp_add]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral_exp_const_mul _ hlp0 (-Ξ) X, mul_neg]
    have he0 : Real.exp (lambdaPlus ν S * Ξ) * Real.exp (-(lambdaPlus ν S * Ξ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have heX : Real.exp (lambdaPlus ν S * Ξ) * Real.exp (lambdaPlus ν S * X) =
        Real.exp (lambdaPlus ν S * (X + Ξ)) := by rw [← Real.exp_add]; congr 1; ring
    symm; field_simp; linear_combination -η * he0 + η * heX
  · rw [bilinearLimitProfile_zero]
    have hmem : ∀ᶠ κ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        relevantWaveProfile ν κ S η 0 ∈ Set.Icc (-κ) κ := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with κ ⟨h0, h1⟩
      have hSol := isTravelingWaveDerivSol_relevantWaveDeriv hν h0 h1 hS hη
      have hCon := satisfiesDerivConstraints_relevantWaveDeriv hν h0 h1 hS hη
      rw [relevantWaveProfile_def, travelingWaveProfile_def, ← relevantWaveDeriv_def]
      exact waveProfileOfDeriv_mem_Icc hSol.1 hCon.2.1 hCon.2.2
        ⟨by linarith [relevantXi_pos hν h0 h1 hS hη], (relevantXi_pos hν h0 h1 hS hη).le⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hκ_lim.neg) hκ_lim
      (hmem.mono fun _ h ↦ h.1) (hmem.mono fun _ h ↦ h.2)
  · rw [bilinearLimitProfile_of_nonneg hXgt.le]
    have hCM := (tendsto_of_sub_isBigO_kappa
      (coeffCMinus_relevant_asymp_kappa hν hS hη)).div_const (lambdaMinus ν S)
    have hCP := (tendsto_of_sub_isBigO_kappa
      (coeffCPlus_relevant_asymp_kappa hν hS hη)).div_const (lambdaPlus ν S)
    have heSub : ∀ r : ℝ, Tendsto (fun κ ↦ Real.exp (r * X) - Real.exp (r * relevantXi ν κ S η))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (r * X) - 1)) := fun r ↦ by
      simpa using (tendsto_const_nhds (x := Real.exp (r * X))).sub
        (tendsto_real_exp (a := 0) (by simpa using (tendsto_relevantXi_kappa hν hS hη).const_mul r))
    have hlim := (hκ_lim.add (hCM.mul (heSub (lambdaMinus ν S)))).add
      (hCP.mul (heSub (lambdaPlus ν S)))
    rw [show 0 + (-(lambdaMinus ν S / (lambdaPlus ν S - lambdaMinus ν S)) *
          (2 / (ν ^ 2 * S))) / lambdaMinus ν S * (Real.exp (lambdaMinus ν S * X) - 1) +
        (η + 2 / (ν ^ 2 * S) * (lambdaPlus ν S / (lambdaPlus ν S - lambdaMinus ν S))) /
          lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) =
        η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * X) - 1) +
          2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
            (Real.exp (lambdaPlus ν S * X) - Real.exp (lambdaMinus ν S * X)) by
      rw [lambdaPlus_sub_lambdaMinus hν hS]
      have : Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) ≠ 0 := by positivity
      have := hν.ne'; have := hS.ne'; field_simp; ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_relevantXi_kappa hν hS hη).eventually (Iio_mem_nhds hXgt)] with κ ⟨h0, h1⟩ hΞlt
    set Ξ := relevantXi ν κ S η
    have hSol := isTravelingWaveDerivSol_relevantWaveDeriv hν h0 h1 hS hη
    have hCon := satisfiesDerivConstraints_relevantWaveDeriv hν h0 h1 hS hη
    have hi : ∀ r c : ℝ, IntervalIntegrable (fun Y ↦ c * Real.exp (r * Y)) volume Ξ X := fun r c ↦
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
        Ξ X).const_mul c
    rw [relevantWaveProfile_def, travelingWaveProfile_def, ← relevantWaveDeriv_def,
      waveProfileOfDeriv_eq_kappa_add hSol.1 hCon.2.2 X,
      show ∫ Y in Ξ..X, relevantWaveDeriv ν κ S η Y = ∫ Y in Ξ..X,
        (coeffCMinus ν κ S Ξ (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) *
          Real.exp (lambdaMinus ν S * Y) +
        coeffCPlus ν κ S Ξ (relevantBMinus ν κ S η) (relevantBPlus ν κ S η) *
          Real.exp (lambdaPlus ν S * Y)) from
        intervalIntegral.integral_congr fun Y hY ↦ by
          rw [Set.uIcc_of_le (Set.mem_Iio.mp hΞlt).le] at hY
          rw [relevantWaveDeriv_eq,
            waveDerivProfile_of_le hν hS (relevantXi_pos hν h0 h1 hS hη).le hY.1],
      intervalIntegral.integral_add (hi _ _) (hi _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral_exp_const_mul _ hlm0 Ξ X,
      intervalIntegral_exp_const_mul _ hlp0 Ξ X]; ring

/-- **Bilinear limiting case**: for fixed $\nu > 0$, $S > 0$, and $\eta > 0$,
$\Xi = \frac{\nu^2 S \kappa}{2} \ln(1 + \frac{2}{\nu^2 S \eta})(1 + O(\kappa)) \to 0$ as
$\kappa \to 0^+$, and `relevantWaveProfile ν κ S η` converges pointwise on $\mathbb{R}$ to
`bilinearLimitProfile ν S η`. -/
theorem bilinearLimit_relevantWave {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    ((fun κ ↦ relevantXi ν κ S η - ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η)))
      =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun κ ↦ (ν ^ 2 * S * κ / 2 * Real.log (1 + 2 / (ν ^ 2 * S * η))) * κ)) ∧
    Tendsto (fun κ ↦ relevantXi ν κ S η) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ X : ℝ, Tendsto (fun κ ↦ relevantWaveProfile ν κ S η X) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (bilinearLimitProfile ν S η X)) :=
  ⟨relevantXi_asymp_kappa_rel hν hS hη, tendsto_relevantXi_kappa hν hS hη,
    tendsto_relevantWaveProfile_kappa hν hS hη⟩

/-! ### 4. Regularity, Derivative Jump, and Distributional Equations at $\kappa = 0$ -/

private lemma cont_exp_mul (r : ℝ) : Continuous fun X : ℝ ↦ Real.exp (r * X) :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)
private lemma hasDerivAt_exp_mul (r X : ℝ) :
    HasDerivAt (fun Y ↦ Real.exp (r * Y)) (r * Real.exp (r * X)) X :=
  (((hasDerivAt_id' X).const_mul r).exp).congr_deriv (by ring)
private lemma hasDerivAt_bilinear_left {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η X : ℝ) :
    HasDerivAt (fun Y ↦ η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * Y) - 1))
      (η * Real.exp (lambdaPlus ν S * X)) X := by
  have := lambdaPlus_ne_zero hν hS
  exact (((hasDerivAt_exp_mul (lambdaPlus ν S) X).sub_const 1).const_mul
    (η / lambdaPlus ν S)).congr_deriv (by field_simp)
private lemma hasDerivAt_bilinear_right {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η X : ℝ) :
    HasDerivAt (fun Y ↦ η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * Y) - 1) +
        2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
          (Real.exp (lambdaPlus ν S * Y) - Real.exp (lambdaMinus ν S * Y)))
      (η * Real.exp (lambdaPlus ν S * X) + 2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
        (lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) -
          lambdaMinus ν S * Real.exp (lambdaMinus ν S * X))) X :=
  (hasDerivAt_bilinear_left hν hS η X).fun_add
    (((hasDerivAt_exp_mul (lambdaPlus ν S) X).fun_sub
      (hasDerivAt_exp_mul (lambdaMinus ν S) X)).const_mul
        (2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2)) |>.congr_deriv (by ring))

/-- Global continuity of `bilinearLimitProfile ν S η` on $\mathbb{R}$. -/
theorem continuous_bilinearLimitProfile (ν S η : ℝ) : Continuous (bilinearLimitProfile ν S η) := by
  have hcL : ContinuousOn (bilinearLimitProfile ν S η) (Set.Iic 0) :=
    (continuous_const.mul ((cont_exp_mul _).sub continuous_const)).continuousOn.congr
      fun _ hX ↦ bilinearLimitProfile_of_le_zero hX
  have hcR : ContinuousOn (bilinearLimitProfile ν S η) (Set.Ici 0) :=
    ((continuous_const.mul ((cont_exp_mul _).sub continuous_const)).add
      (continuous_const.mul ((cont_exp_mul _).sub (cont_exp_mul _)))).continuousOn.congr
      fun _ hX ↦ bilinearLimitProfile_of_nonneg hX
  have hc := hcL.union_of_isClosed hcR isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hc; exact continuousOn_univ.mp hc

/-- Strict monotonicity of `bilinearLimitProfile ν S η` for $\nu > 0$, $S > 0$, $\eta > 0$. -/
theorem strictMono_bilinearLimitProfile {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η) :
    StrictMono (bilinearLimitProfile ν S η) := by
  have hL : StrictMonoOn (bilinearLimitProfile ν S η) (Set.Iic 0) := fun a ha b hb hab ↦ by
    rw [bilinearLimitProfile_of_le_zero ha, bilinearLimitProfile_of_le_zero hb]
    exact strictMonoOn_of_deriv_pos (convex_Iic 0)
      (continuous_iff_continuousAt.mpr fun Y ↦
        (hasDerivAt_bilinear_left hν hS η Y).continuousAt).continuousOn
      (fun Y _ ↦ by rw [(hasDerivAt_bilinear_left hν hS η Y).deriv]; positivity) ha hb hab
  have hR : StrictMonoOn (bilinearLimitProfile ν S η) (Set.Ici 0) := fun a ha b hb hab ↦ by
    rw [bilinearLimitProfile_of_nonneg ha, bilinearLimitProfile_of_nonneg hb]
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun Y ↦
        (hasDerivAt_bilinear_right hν hS η Y).continuousAt).continuousOn (fun Y _ ↦ ?_) ha hb hab
    rw [(hasDerivAt_bilinear_right hν hS η Y).deriv]
    have := lambdaPlus_pos hν hS; have := neg_pos.mpr (lambdaMinus_lt_zero hν hS)
    have hterm : 0 < lambdaPlus ν S * Real.exp (lambdaPlus ν S * Y) -
        lambdaMinus ν S * Real.exp (lambdaMinus ν S * Y) := by
      linarith [show 0 < (-lambdaMinus ν S) * Real.exp (lambdaMinus ν S * Y) by positivity,
        show 0 < lambdaPlus ν S * Real.exp (lambdaPlus ν S * Y) by positivity]
    positivity
  intro a b hab; rcases le_or_gt b 0 with hb0 | hb0
  · exact hL (hab.le.trans hb0) hb0 hab
  · exact (le_or_gt 0 a).elim (fun ha0 ↦ hR ha0 hb0.le hab)
      fun ha0 ↦ (hL ha0.le le_rfl ha0).trans (hR le_rfl hb0.le hb0)

/-- Strict negativity $U_0(X) < 0$ for $X < 0$. -/
theorem bilinearLimitProfile_lt_zero {ν S η X : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (hX : X < 0) : bilinearLimitProfile ν S η X < 0 :=
  (strictMono_bilinearLimitProfile hν hS hη hX).trans_eq (bilinearLimitProfile_zero ν S η)

/-- Strict positivity $U_0(X) > 0$ for $X > 0$. -/
theorem bilinearLimitProfile_pos {ν S η X : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (hX : 0 < X) : 0 < bilinearLimitProfile ν S η X :=
  (bilinearLimitProfile_zero ν S η).symm.trans_lt (strictMono_bilinearLimitProfile hν hS hη hX)

/-- Sign identity $\mathrm{sgn}(U_0(X)) = \mathrm{sgn}(X)$ for all $X \in \mathbb{R}$. -/
theorem sign_bilinearLimitProfile_eq {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) (hη : 0 < η)
    (X : ℝ) : Real.sign (bilinearLimitProfile ν S η X) = Real.sign X := by
  rcases lt_trichotomy X 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg (bilinearLimitProfile_lt_zero hν hS hη hlt), Real.sign_of_neg hlt]
  · simp
  · rw [Real.sign_of_pos (bilinearLimitProfile_pos hν hS hη hgt), Real.sign_of_pos hgt]

/-- Sharp single-interface property at $\kappa = 0$ (line 1251) along $\xi(t) = -S t$. -/
theorem isSharpSingleInterface_bilinearLimitProfile {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hη : 0 < η) :
    IsSharpSingleInterface 0 (fun t ↦ -S * t) (travelingWave S (bilinearLimitProfile ν S η)) :=
  ⟨fun t x hx ↦ by simpa using bilinearLimitProfile_lt_zero hν hS hη (by linarith : x + S * t < 0),
   fun t x hx ↦ by simpa using bilinearLimitProfile_pos hν hS hη (by linarith : 0 < x + S * t)⟩

/-- Sharp-interface derivative jump $\llbracket U_0' \rrbracket_{X = 0} = \frac{2}{\nu^2 S}$
(line 1251). -/
theorem hasSpatialJump_deriv_bilinearLimitProfile {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    HasSpatialJump (deriv (bilinearLimitProfile ν S η)) 0 (2 / (ν ^ 2 * S)) := by
  refine ⟨η, η + 2 / (ν ^ 2 * S), ?_, ?_, by ring⟩
  · have hc : Continuous fun X : ℝ ↦ η * Real.exp (lambdaPlus ν S * X) :=
      continuous_const.mul (cont_exp_mul (lambdaPlus ν S))
    refine (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X (hX : X < 0)
    have hloc : bilinearLimitProfile ν S η =ᶠ[nhds X]
        fun Y ↦ η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * Y) - 1) :=
      eventually_of_mem (isOpen_Iio.mem_nhds hX) fun _ hY ↦ bilinearLimitProfile_of_lt_zero hY
    rw [hloc.deriv_eq, (hasDerivAt_bilinear_left hν hS η X).deriv]
  · have hc : Continuous fun X : ℝ ↦ η * Real.exp (lambdaPlus ν S * X) +
        2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
          (lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) -
            lambdaMinus ν S * Real.exp (lambdaMinus ν S * X)) :=
      (continuous_const.mul (cont_exp_mul _)).add (continuous_const.mul
        ((continuous_const.mul (cont_exp_mul _)).sub (continuous_const.mul (cont_exp_mul _))))
    have hval : η * Real.exp (lambdaPlus ν S * 0) + 2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
        (lambdaPlus ν S * Real.exp (lambdaPlus ν S * 0) -
          lambdaMinus ν S * Real.exp (lambdaMinus ν S * 0)) = η + 2 / (ν ^ 2 * S) := by
      simp only [mul_zero, Real.exp_zero, mul_one]; rw [lambdaPlus_sub_lambdaMinus hν hS]
      have : Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) ≠ 0 := by positivity
      have := hν.ne'; have := hS.ne'; field_simp
    refine (tendsto_nhdsWithin_of_tendsto_nhds (hval ▸ hc.tendsto 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
    have hloc : bilinearLimitProfile ν S η =ᶠ[nhds X]
        fun Y ↦ η / lambdaPlus ν S * (Real.exp (lambdaPlus ν S * Y) - 1) +
          2 / Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2) *
            (Real.exp (lambdaPlus ν S * Y) - Real.exp (lambdaMinus ν S * Y)) :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hX)
        fun _ (hY : 0 < _) ↦ bilinearLimitProfile_of_nonneg hY.le
    rw [hloc.deriv_eq, (hasDerivAt_bilinear_right hν hS η X).deriv]

/-- Non-$C^1$ regularity of `bilinearLimitProfile ν S η` for $\nu > 0$ and $S > 0$ (line 1251). -/
theorem not_contDiff_one_bilinearLimitProfile {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (η : ℝ) :
    ¬ ContDiff ℝ 1 (bilinearLimitProfile ν S η) := fun hcd ↦ by
  have hj0 := hasSpatialJump_of_continuousAt (x₀ := 0) (hcd.continuous_deriv le_rfl).continuousAt
  linarith [(hasSpatialJump_deriv_bilinearLimitProfile (η := η) hν hS).unique hj0,
    show 0 < 2 / (ν ^ 2 * S) by positivity]

private noncomputable def expComb (ν S aP aM aZ X : ℝ) : ℝ :=
  aP * Real.exp (lambdaPlus ν S * X) + aM * Real.exp (lambdaMinus ν S * X) + aZ
private noncomputable def bilinearIbpBoundary (ν S aP aM aZ s : ℝ) (ψ : ℝ → ℝ) (X : ℝ) : ℝ :=
  let W := expComb ν S aP aM aZ X
  let W₁ := expComb ν S (lambdaPlus ν S * aP) (lambdaMinus ν S * aM) 0 X
  let W₂ := expComb ν S (lambdaPlus ν S ^ 2 * aP) (lambdaMinus ν S ^ 2 * aM) 0 X
  ν ^ 2 * S * (W * deriv (deriv ψ) X - W₁ * deriv ψ X + W₂ * ψ X) - S * W * ψ X -
    ((W - s) * deriv ψ X - W₁ * ψ X)

private lemma interval_ibp_bilinear {ν S : ℝ} (hν : 0 < ν) (hS : 0 < S) (aP aM aZ s : ℝ)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a b : ℝ) :
    ∫ X in a..b, (expComb ν S aP aM aZ X * (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X)
      - (expComb ν S aP aM aZ X - s) * deriv (deriv ψ) X) =
      bilinearIbpBoundary ν S aP aM aZ s ψ b - bilinearIbpBoundary ν S aP aM aZ s ψ a := by
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2; have hψ2 := (contDiff_infty_iff_deriv.mp hψ1).2
  have hp := lambdaPlus_char_eq hν hS; have hm := lambdaMinus_char_eq hν hS
  have hec : ∀ p m z X : ℝ, HasDerivAt (expComb ν S p m z)
      (expComb ν S (lambdaPlus ν S * p) (lambdaMinus ν S * m) 0 X) X := fun p m z X ↦
    ((((hasDerivAt_exp_mul (lambdaPlus ν S) X).const_mul p).fun_add
      ((hasDerivAt_exp_mul (lambdaMinus ν S) X).const_mul m)).add_const z).congr_deriv
      (by simp only [expComb]; ring)
  have hhd : ∀ X ∈ Set.uIcc a b, HasDerivAt (bilinearIbpBoundary ν S aP aM aZ s ψ)
      (expComb ν S aP aM aZ X * (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X) -
        (expComb ν S aP aM aZ X - s) * deriv (deriv ψ) X) X := fun X _ ↦ by
    have hW := hec aP aM aZ X
    have hW₁ := (hec (lambdaPlus ν S * aP) (lambdaMinus ν S * aM) 0 X).congr_deriv
      (show _ = expComb ν S (lambdaPlus ν S ^ 2 * aP) (lambdaMinus ν S ^ 2 * aM) 0 X by
        simp only [expComb]; ring)
    have hW₂ := (hec (lambdaPlus ν S ^ 2 * aP) (lambdaMinus ν S ^ 2 * aM) 0 X).congr_deriv
      (show _ = expComb ν S (lambdaPlus ν S ^ 3 * aP) (lambdaMinus ν S ^ 3 * aM) 0 X by
        simp only [expComb]; ring)
    have hd0 := (hψ.differentiable (by simp) X).hasDerivAt
    have hd1 := (hψ1.differentiable (by simp) X).hasDerivAt
    have hd2 := (hψ2.differentiable (by simp) X).hasDerivAt
    have hA := ((((hW.fun_mul hd2).fun_sub (hW₁.fun_mul hd1)).fun_add
      (hW₂.fun_mul hd0)).const_mul (ν ^ 2 * S)).fun_sub ((hW.const_mul S).fun_mul hd0)
    exact (hA.fun_sub (((hW.sub_const s).fun_mul hd1).fun_sub (hW₁.fun_mul hd0))).congr_deriv (by
      simp only [expComb]
      linear_combination (aP * lambdaPlus ν S * Real.exp (lambdaPlus ν S * X) * ψ X) * hp +
        (aM * lambdaMinus ν S * Real.exp (lambdaMinus ν S * X) * ψ X) * hm)
  have hW_c : Continuous (expComb ν S aP aM aZ) :=
    ((continuous_const.mul (cont_exp_mul _)).add (continuous_const.mul (cont_exp_mul _))).add
      continuous_const
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
    (((hW_c.mul ((continuous_const.mul (hψ.continuous_deriv (by simp))).add
      (continuous_const.mul (hψ2.continuous_deriv (by simp))))).sub
      ((hW_c.sub continuous_const).mul (hψ1.continuous_deriv (by simp)))).intervalIntegrable a b)

private lemma exists_radius_tsupport {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Set.Ioo (-R) R := by
  obtain ⟨r, hr⟩ := hf.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 1 + 1, by positivity, fun x hx ↦ ?_⟩
  have hx' := by simpa [Metric.mem_closedBall, Real.dist_eq] using hr hx
  exact ⟨by linarith [(abs_le.mp hx').1, le_max_left r 1],
    by linarith [(abs_le.mp hx').2, le_max_left r 1]⟩

/-- **Distributional inhomogeneous linear ODE at $\kappa = 0$** (lines 1395–1397):
`bilinearLimitProfile ν S η` solves $S U' - \nu^2 S U''' = (U - \mathrm{sgn}(X))''$ in
$\mathcal{D}'(\mathbb{R})$. -/
theorem bilinearLimitProfile_distributional_ode {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S) :
    ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ X, bilinearLimitProfile ν S η X *
          (-S * deriv ψ X + ν ^ 2 * S * iteratedDeriv 3 ψ X) ∂volume =
        ∫ X, (bilinearLimitProfile ν S η X - Real.sign X) * iteratedDeriv 2 ψ X ∂volume := by
  intro ψ hψ hψ_cs
  have hψ1 := (contDiff_infty_iff_deriv.mp hψ).2; have hψ2 := (contDiff_infty_iff_deriv.mp hψ1).2
  have hit2 : iteratedDeriv 2 ψ = deriv (deriv ψ) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [show iteratedDeriv 3 ψ = deriv (deriv (deriv ψ)) by rw [iteratedDeriv_succ, hit2], hit2]
  set U := bilinearLimitProfile ν S η
  have hU_loc : LocallyIntegrable U volume :=
    (continuous_bilinearLimitProfile ν S η).locallyIntegrable
  have hint1 : Integrable (fun X ↦ U X *
      (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X)) volume := by
    simpa only [smul_eq_mul, Pi.add_apply, Pi.mul_apply] using
      hU_loc.integrable_smul_right_of_hasCompactSupport
        ((continuous_const.mul (hψ.continuous_deriv (by simp))).add
          (continuous_const.mul (hψ2.continuous_deriv (by simp))))
        ((hψ_cs.deriv.mul_left (f := fun _ ↦ -S)).add
          (hψ_cs.deriv.deriv.deriv.mul_left (f := fun _ ↦ ν ^ 2 * S)))
  have hsgn_loc : LocallyIntegrable Real.sign volume :=
    (locallyIntegrable_const (μ := volume) (1 : ℝ)).mono
      ((show sgnKappa 0 = Real.sign from funext sgnKappa_zero_left) ▸
        (monotone_sgnKappa le_rfl).measurable.aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by simpa [Real.norm_eq_abs] using abs_sgnKappa_le_one le_rfl X)
  have hint2 : Integrable (fun X ↦ (U X - Real.sign X) * deriv (deriv ψ) X) volume := by
    simpa only [smul_eq_mul, Pi.sub_apply] using
      (hU_loc.sub hsgn_loc).integrable_smul_right_of_hasCompactSupport
        (hψ1.continuous_deriv (by simp)) hψ_cs.deriv.deriv
  let F : ℝ → ℝ := fun X ↦ U X * (-S * deriv ψ X + ν ^ 2 * S * deriv (deriv (deriv ψ)) X) -
    (U X - Real.sign X) * deriv (deriv ψ) X
  suffices hF0 : ∫ X, F X ∂volume = 0 by
    have hsub := integral_sub hint1 hint2; dsimp only [F] at hsub hF0; linarith
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport hψ_cs
  have hz : ∀ {g : ℝ → ℝ} {x : ℝ}, tsupport g ⊆ Set.Ioo (-R) R → x ∉ Set.Ioo (-R) R → g x = 0 :=
    fun hs hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hs h)
  have hs1 := (tsupport_deriv_subset (f := ψ)).trans hsupp
  have hs2 := (tsupport_deriv_subset (f := deriv ψ)).trans hs1
  have hs3 := (tsupport_deriv_subset (f := deriv (deriv ψ))).trans hs2
  have hF_ii : ∀ a b, IntervalIntegrable F volume a b := fun a b ↦ intervalIntegrable_iff.mpr
    (((hint1.sub hint2).locallyIntegrable.integrableOn_isCompact isCompact_uIcc).mono_set
      uIoc_subset_uIcc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun X hX ↦ by
        have hX' : X ∉ Set.Ioo (-R) R := fun h ↦ hX (Ioo_subset_Ioc_self h)
        simp [F, hz hs1 hX', hz hs2 hX', hz hs3 hX'],
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hF_ii (-R) 0) (hF_ii 0 R)]
  set rad := Real.sqrt (1 + 4 * ν ^ 2 * S ^ 2)
  have hIL := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with X hX0 hXmem
    rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hXmem
    have hlt := lt_of_le_of_ne hXmem.2 hX0
    simp only [F, U, expComb, bilinearLimitProfile_of_lt_zero hlt, Real.sign_of_neg hlt]
    ring)).trans (interval_ibp_bilinear hν hS (η / lambdaPlus ν S) 0 (-η / lambdaPlus ν S) (-1)
      hψ (-R) 0)
  have hIR := (intervalIntegral.integral_congr_ae (f := F) (by
    filter_upwards with X hXmem; rw [Set.uIoc_of_le hR.le] at hXmem
    simp only [F, U, expComb, bilinearLimitProfile_of_nonneg hXmem.1.le, Real.sign_of_pos hXmem.1]
    ring)).trans (interval_ibp_bilinear hν hS (η / lambdaPlus ν S + 2 / rad) (-2 / rad)
      (-η / lambdaPlus ν S) 1 hψ 0 R)
  rw [hIL, hIR]
  simp only [bilinearIbpBoundary, expComb, mul_zero, Real.exp_zero, mul_one,
    hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R), hz hsupp (by simp : R ∉ Set.Ioo (-R) R),
    hz hs1 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R), hz hs1 (by simp : R ∉ Set.Ioo (-R) R),
    hz hs2 (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R), hz hs2 (by simp : R ∉ Set.Ioo (-R) R)]
  have hrad_eq : rad = ν ^ 2 * S * (lambdaPlus ν S - lambdaMinus ν S) := by
    dsimp only [rad]; rw [lambdaPlus_sub_lambdaMinus hν hS]
    have := hν.ne'; have := hS.ne'; field_simp
  have := lambdaPlus_ne_zero hν hS; have := sub_ne_zero.mpr (lambdaMinus_lt_lambdaPlus hν hS).ne'
  have := hν.ne'; have := hS.ne'
  have hsum_lam : ν ^ 2 * S * (lambdaPlus ν S + lambdaMinus ν S) + 1 = 0 := by
    rw [lambdaPlus_add_lambdaMinus hν hS]; field_simp; ring
  rw [hrad_eq]; field_simp
  linear_combination (-2 * lambdaPlus ν S * ψ 0 * (lambdaPlus ν S - lambdaMinus ν S)) * hsum_lam

private def movShearHomeo0 (S : ℝ) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (q.1, q.2 - S * q.1)
  invFun p := (p.1, p.2 + S * p.1)
  left_inv q := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (continuous_const.mul continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (continuous_const.mul continuous_fst))
private lemma locallyIntegrable_trilinPhiPrime0_comp {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsLocallyFiniteMeasure μ]
    {u : α → ℝ} (hu : Continuous u) : LocallyIntegrable (fun x ↦ trilinPhiPrime 0 (u x)) μ :=
  (hu.abs.add (continuous_const : Continuous fun _ : α ↦ (1 : ℝ))).locallyIntegrable.mono
    (((measurable_id.sub (monotone_sgnKappa le_rfl).measurable).comp
      hu.measurable).aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |u x| + 1)] using
        abs_trilinPhiPrime_le le_rfl (u x))
private lemma int_snd_mul {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) {K : ℝ × ℝ → ℝ}
    (hKc : Continuous K) (hKcs : HasCompactSupport K) :
    Integrable (fun q : ℝ × ℝ ↦ f q.2 * K q) volume := by
  have hloc : LocallyIntegrable (fun q : ℝ × ℝ ↦ f q.2) volume := fun q ↦ by
    obtain ⟨s, hs, hsi⟩ := hf q.2
    refine ⟨Icc (q.1 - 1) (q.1 + 1) ×ˢ s,
      prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hs, ?_⟩
    change Integrable (fun p : ℝ × ℝ ↦ f p.2) ((volume.prod volume).restrict _)
    rw [← Measure.prod_restrict]
    exact ((integrable_const (1 : ℝ)).mul_prod hsi).congr (ae_of_all _ fun _ ↦ by simp)
  simpa only [smul_eq_mul] using hloc.integrable_smul_right_of_hasCompactSupport hKc hKcs
private lemma contDiff_testSpaceDeriv0 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testSpaceDeriv G) := by
  rw [show testSpaceDeriv G = fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1) from funext fun p ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s y ↦ G (s, y))
      (hG.differentiable (by simp) p)).deriv]
  exact (ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp (hG.fderiv_right (m := ∞) (by simp))
private lemma contDiff_testTimeDeriv0 {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (testTimeDeriv G) :=
  (contDiff_testSpaceDeriv0 (hG.comp (contDiff_snd.prodMk contDiff_fst))).comp
    (contDiff_snd.prodMk contDiff_fst)
private lemma tsupport_testSpaceDeriv0_subset (G : ℝ × ℝ → ℝ) :
    tsupport (testSpaceDeriv G) ⊆ tsupport G :=
  closure_minimal (fun p hp ↦ by
    by_contra hnot; have hev : (fun y ↦ G (p.1, y)) =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        ((isClosed_tsupport G).isOpen_compl.mem_nhds hnot)] with y hy
        using image_eq_zero_of_notMem_tsupport hy
    exact hp (by change deriv _ _ = 0; rw [hev.deriv_eq]; simp)) (isClosed_tsupport G)
private lemma hasCompactSupport_testTimeDeriv0 {G : ℝ × ℝ → ℝ} (hcs : HasCompactSupport G) :
    HasCompactSupport (testTimeDeriv G) := by
  have hswap : HasCompactSupport (G ∘ Prod.swap) := hcs.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)
  exact (HasCompactSupport.of_support_subset_isCompact hswap.isCompact
    ((subset_tsupport _).trans (tsupport_testSpaceDeriv0_subset _))).comp_homeomorph
      (Homeomorph.prodComm ℝ ℝ)
private lemma integral_snd_mul_timeDeriv_eq_zero {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hcs : HasCompactSupport G) :
    ∫ q : ℝ × ℝ, f q.2 * testTimeDeriv G q ∂volume = 0 := by
  rw [show (∫ q : ℝ × ℝ, f q.2 * testTimeDeriv G q ∂volume) =
      ∫ q : ℝ × ℝ, f q.2 * testTimeDeriv G q ∂(volume.prod volume) from rfl,
    integral_prod_symm _ (int_snd_mul hf (contDiff_testTimeDeriv0 hG).continuous
      (hasCompactSupport_testTimeDeriv0 hcs))]
  refine (integral_congr_ae (ae_of_all _ fun X ↦ ?_)).trans (integral_zero ℝ ℝ)
  dsimp only; rw [integral_const_mul]
  set g : ℝ → ℝ := fun t ↦ G (t, X)
  have hg : ContDiff ℝ 1 g := (hG.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  obtain ⟨R, hR, hsupp⟩ := exists_radius_tsupport
    (HasCompactSupport.of_support_subset_isCompact (hcs.isCompact.image continuous_fst)
      fun t (ht : g t ≠ 0) ↦ ⟨(t, X), subset_tsupport G ht, rfl⟩)
  have hz : ∀ {h : ℝ → ℝ} {t : ℝ}, tsupport h ⊆ Set.Ioo (-R) R → t ∉ Set.Ioo (-R) R → h t = 0 :=
    fun hs ht ↦ image_eq_zero_of_notMem_tsupport fun m ↦ ht (hs m)
  change f X * ∫ t, deriv g t ∂volume = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-R) R) fun t ht ↦
      hz ((tsupport_deriv_subset (f := g)).trans hsupp) (fun m ↦ ht (Ioo_subset_Ioc_self m)),
    ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt)
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-R) R),
    hz hsupp (by simp : R ∉ Set.Ioo (-R) R), hz hsupp (by simp : (-R : ℝ) ∉ Set.Ioo (-R) R),
    sub_self, mul_zero]

/-- **2D Viscous Diffusion Solution at $\kappa = 0$** (line 1251): the traveling wave
`travelingWave S (bilinearLimitProfile ν S η)` solves the 2D viscous PDE
`IsViscousDiffusionSol ν (trilinPhiPrime 0)` on $\mathbb{R} \times \mathbb{R}$. -/
theorem isViscousDiffusionSol_bilinearLimitProfile {ν S η : ℝ} (hν : 0 < ν) (hS : 0 < S)
    (hη : 0 < η) :
    IsViscousDiffusionSol ν (trilinPhiPrime 0) (travelingWave S (bilinearLimitProfile ν S η)) := by
  set U := bilinearLimitProfile ν S η
  have hU_c : Continuous U := continuous_bilinearLimitProfile ν S η
  have hu_c : Continuous (Function.uncurry (travelingWave S U)) :=
    hU_c.comp (continuous_snd.add (continuous_const.mul continuous_fst))
  have hmp : MeasurePreserving (movShearHomeo0 S) volume volume :=
    (MeasurePreserving.id volume).skew_product
      (measurable_snd.sub (measurable_const.mul measurable_fst)) (ae_of_all _ fun t ↦ by
        simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-(S * t))).map_eq)
  refine ⟨hu_c.locallyIntegrable, locallyIntegrable_trilinPhiPrime0_comp hu_c, fun φ hφ hcs ↦ ?_⟩
  let Φ : ℝ × ℝ → ℝ := φ ∘ movShearHomeo0 S
  have hΦ : ContDiff ℝ ∞ Φ := hφ.comp
    (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst)))
  have hcs_Φ : HasCompactSupport Φ := hcs.comp_homeomorph (movShearHomeo0 S)
  have hφ_eq : ∀ s x, φ (s, x) = Φ (s, x + S * s) := fun s x ↦ by simp [Φ, movShearHomeo0]
  have hdt_pt : ∀ t x, testTimeDeriv φ (t, x) =
      testTimeDeriv Φ (t, x + S * t) + S * testSpaceDeriv Φ (t, x + S * t) := fun t x ↦ by
    have hdiff := hΦ.differentiable (by simp) (t, x + S * t)
    have hγ : HasDerivAt (fun s ↦ x + S * s) S t := by
      simpa using ((hasDerivAt_id' t).const_mul S).const_add x
    have hd_t : testTimeDeriv Φ (t, x + S * t) = timeFDeriv Φ t (x + S * t) :=
      (hasDerivAt_parameterCurve hdiff).deriv
    have hd_x : testSpaceDeriv Φ (t, x + S * t) = fderiv ℝ Φ (t, x + S * t) (0, 1) :=
      (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s y ↦ Φ (s, y)) hdiff).deriv
    change deriv (fun s ↦ φ (s, x)) t = _
    rw [show (fun s ↦ φ (s, x)) = fun s ↦ Φ (s, x + S * s) from funext fun s ↦ hφ_eq s x,
      (TauCeti.hasDerivAt_comp_prodMk (F := Φ) hdiff hγ).deriv, hd_t, hd_x, spatialFDeriv_apply,
      show ((0 : ℝ), S) = S • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, smul_eq_mul]
  have hdxx_eq : testSpaceSecondDeriv Φ = testSpaceDeriv (testSpaceDeriv Φ) :=
    funext fun _ ↦ by simp [iteratedDeriv_succ, testSpaceDeriv_def]
  have hcd_dxx : ContDiff ℝ ∞ (testSpaceSecondDeriv Φ) :=
    hdxx_eq ▸ contDiff_testSpaceDeriv0 (contDiff_testSpaceDeriv0 hΦ)
  have hcs_of : ∀ {G : ℝ × ℝ → ℝ}, tsupport G ⊆ tsupport Φ → HasCompactSupport G := fun hsub ↦
    HasCompactSupport.of_support_subset_isCompact hcs_Φ.isCompact ((subset_tsupport _).trans hsub)
  have hcs_dxx : HasCompactSupport (testSpaceSecondDeriv Φ) :=
    hcs_of (hdxx_eq ▸ (tsupport_testSpaceDeriv0_subset _).trans (tsupport_testSpaceDeriv0_subset Φ))
  have hcomm_dxxt : testSpaceSecondTimeDeriv Φ = testTimeDeriv (testSpaceSecondDeriv Φ) := by
    ext ⟨t, X⟩
    have hc1 : ∀ y, deriv (fun r ↦ deriv (fun s ↦ Φ (s, r)) t) y =
        deriv (fun s ↦ deriv (fun x ↦ Φ (s, x)) y) t := fun _ ↦
      (deriv_deriv_comm (hΦ.contDiffAt.of_le (by simp))).symm
    have hc2 := (deriv_deriv_comm ((contDiff_testSpaceDeriv0 hΦ).contDiffAt.of_le (by simp))
      (t := t) (x := X)).symm
    simp only [testSpaceSecondTimeDeriv_apply, iteratedDeriv_succ, iteratedDeriv_zero,
      testTimeDeriv_apply, hdxx_eq, testSpaceDeriv_apply] at hc2 ⊢
    rwa [funext hc1]
  have hdxx_q : ∀ q, testSpaceSecondDeriv φ (movShearHomeo0 S q) =
      iteratedDeriv 2 (fun Y ↦ Φ (q.1, Y)) q.2 := fun q ↦ by
    change iteratedDeriv 2 (fun x ↦ φ (q.1, x)) (q.2 - S * q.1) = _; simp_rw [hφ_eq q.1]
    rw [congrFun (iteratedDeriv_comp_add_const 2 (fun Y ↦ Φ (q.1, Y)) (S * q.1)) (q.2 - S * q.1),
      sub_add_cancel]
  have hdxxt_q : ∀ q, testSpaceSecondTimeDeriv φ (movShearHomeo0 S q) =
      testSpaceSecondTimeDeriv Φ q + S * iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 := fun q ↦ by
    change iteratedDeriv 2 (fun x ↦ testTimeDeriv φ (q.1, x)) (q.2 - S * q.1) = _
    simp_rw [hdt_pt q.1]
    rw [congrFun (iteratedDeriv_comp_add_const 2
      (fun Y ↦ testTimeDeriv Φ (q.1, Y) + S * testSpaceDeriv Φ (q.1, Y)) (S * q.1))
      (q.2 - S * q.1), sub_add_cancel]
    have hcd1 : ContDiffAt ℝ 2 (fun Y ↦ testTimeDeriv Φ (q.1, Y)) q.2 :=
      ((contDiff_testTimeDeriv0 hΦ).comp
        (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by simp)
    have hcd2 : ContDiffAt ℝ 2 (fun Y ↦ S * testSpaceDeriv Φ (q.1, Y)) q.2 :=
      (contDiff_const.mul ((contDiff_testSpaceDeriv0 hΦ).comp
        (contDiff_const.prodMk contDiff_id))).contDiffAt.of_le (by simp)
    change iteratedDeriv 2 ((fun Y ↦ testTimeDeriv Φ (q.1, Y)) +
      fun Y ↦ S * testSpaceDeriv Φ (q.1, Y)) q.2 = _
    have hd3 : iteratedDeriv 2 (fun Y ↦ testSpaceDeriv Φ (q.1, Y)) q.2 =
        iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 := by
      simp only [testSpaceDeriv_apply]
      exact congrFun (iteratedDeriv_succ' (n := 2) (f := fun Y ↦ Φ (q.1, Y))).symm q.2
    rw [iteratedDeriv_add hcd1 hcd2, iteratedDeriv_const_mul_field, hd3,
      testSpaceSecondTimeDeriv_apply]
  let KX : ℝ × ℝ → ℝ := fun q ↦ -S * testSpaceDeriv Φ q +
    ν ^ 2 * S * iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2
  have hdx3_eq : (fun q : ℝ × ℝ ↦ iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2) =
      testSpaceDeriv (testSpaceSecondDeriv Φ) :=
    funext fun _ ↦ by simp [iteratedDeriv_succ, testSpaceSecondDeriv_def]
  have hint_t1 : Integrable (fun q : ℝ × ℝ ↦ U q.2 * testTimeDeriv Φ q) volume :=
    int_snd_mul hU_c.locallyIntegrable (contDiff_testTimeDeriv0 hΦ).continuous
      (hasCompactSupport_testTimeDeriv0 hcs_Φ)
  have hint_t2 : Integrable (fun q : ℝ × ℝ ↦ U q.2 * testSpaceSecondTimeDeriv Φ q) volume :=
    int_snd_mul hU_c.locallyIntegrable (hcomm_dxxt ▸ (contDiff_testTimeDeriv0 hcd_dxx).continuous)
      (hcomm_dxxt ▸ hasCompactSupport_testTimeDeriv0 hcs_dxx)
  have hcs_dx3 : HasCompactSupport fun q : ℝ × ℝ ↦ iteratedDeriv 3 (fun Y ↦ Φ (q.1, Y)) q.2 :=
    hdx3_eq ▸ HasCompactSupport.of_support_subset_isCompact hcs_dxx.isCompact
      ((subset_tsupport _).trans (tsupport_testSpaceDeriv0_subset _))
  have hint_KX : Integrable (fun q : ℝ × ℝ ↦ U q.2 * KX q) volume :=
    (int_snd_mul hU_c.locallyIntegrable
      ((continuous_const.mul (contDiff_testSpaceDeriv0 hΦ).continuous).add
        (continuous_const.mul (hdx3_eq ▸ (contDiff_testSpaceDeriv0 hcd_dxx).continuous)))
      (((hcs_of (tsupport_testSpaceDeriv0_subset Φ)).mul_left (f := fun _ ↦ -S)).add
        (hcs_dx3.mul_left (f := fun _ ↦ ν ^ 2 * S)))).congr (ae_of_all _ fun _ ↦ rfl)
  have hKT_zero : ∫ q : ℝ × ℝ, U q.2 *
      (-testTimeDeriv Φ q + ν ^ 2 * testSpaceSecondTimeDeriv Φ q) ∂volume = 0 := by
    have heq : (fun q : ℝ × ℝ ↦ U q.2 *
        (-testTimeDeriv Φ q + ν ^ 2 * testSpaceSecondTimeDeriv Φ q)) =
      fun q ↦ -(U q.2 * testTimeDeriv Φ q) + ν ^ 2 * (U q.2 * testSpaceSecondTimeDeriv Φ q) :=
      funext fun _ ↦ by ring
    rw [heq, integral_add hint_t1.fun_neg (hint_t2.const_mul (ν ^ 2)), integral_neg,
      integral_const_mul, integral_snd_mul_timeDeriv_eq_zero hU_c.locallyIntegrable hΦ hcs_Φ,
      hcomm_dxxt, integral_snd_mul_timeDeriv_eq_zero hU_c.locallyIntegrable hcd_dxx hcs_dxx]; ring
  have hint_R : Integrable
      (fun q : ℝ × ℝ ↦ trilinPhiPrime 0 (U q.2) * testSpaceSecondDeriv Φ q) volume :=
    int_snd_mul (locallyIntegrable_trilinPhiPrime0_comp hU_c) hcd_dxx.continuous hcs_dxx
  have hKX_eq : ∫ q : ℝ × ℝ, U q.2 * KX q ∂volume =
      ∫ q : ℝ × ℝ, trilinPhiPrime 0 (U q.2) * testSpaceSecondDeriv Φ q ∂volume := by
    change ∫ q : ℝ × ℝ, U q.2 * KX q ∂(volume.prod volume) =
      ∫ q : ℝ × ℝ, trilinPhiPrime 0 (U q.2) * testSpaceSecondDeriv Φ q ∂(volume.prod volume)
    rw [integral_prod _ hint_KX, integral_prod _ hint_R]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    have hcs_t : HasCompactSupport fun X ↦ Φ (t, X) :=
      HasCompactSupport.of_support_subset_isCompact (hcs_Φ.isCompact.image continuous_snd)
        fun X (hX : Φ (t, X) ≠ 0) ↦ ⟨(t, X), subset_tsupport Φ hX, rfl⟩
    exact (bilinearLimitProfile_distributional_ode hν hS (fun X ↦ Φ (t, X))
      (hΦ.comp (contDiff_const.prodMk contDiff_id)) hcs_t).trans
      (integral_congr_ae (ae_of_all _ fun X ↦ by
        dsimp only; rw [trilinPhiPrime_zero_left, sign_bilinearLimitProfile_eq hν hS hη X,
          testSpaceSecondDeriv_apply]))
  have hic : ∀ g : ℝ × ℝ → ℝ, (∫ q, g (movShearHomeo0 S q) ∂volume) = ∫ p, g p ∂volume :=
    fun g ↦ hmp.integral_comp' (f := (movShearHomeo0 S).toMeasurableEquiv) g
  rw [← hic (fun p ↦ travelingWave S U p.1 p.2 *
      (-testTimeDeriv φ p + ν ^ 2 * testSpaceSecondTimeDeriv φ p)),
    ← hic (fun p ↦ trilinPhiPrime 0 (travelingWave S U p.1 p.2) * testSpaceSecondDeriv φ p),
    show (∫ q : ℝ × ℝ, travelingWave S U (movShearHomeo0 S q).1 (movShearHomeo0 S q).2 *
        (-testTimeDeriv φ (movShearHomeo0 S q) +
          ν ^ 2 * testSpaceSecondTimeDeriv φ (movShearHomeo0 S q)) ∂volume) =
      (∫ q : ℝ × ℝ, U q.2 * (-testTimeDeriv Φ q + ν ^ 2 * testSpaceSecondTimeDeriv Φ q) ∂volume) +
        ∫ q : ℝ × ℝ, U q.2 * KX q ∂volume by
      rw [← integral_add (hint_t1.fun_neg.add (hint_t2.const_mul (ν ^ 2)) |>.congr
        (ae_of_all _ fun _ ↦ by dsimp; ring)) hint_KX]
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      dsimp only
      have h1 : travelingWave S U (movShearHomeo0 S q).1 (movShearHomeo0 S q).2 = U q.2 := by
        simp [movShearHomeo0]
      have h2 : testTimeDeriv φ (movShearHomeo0 S q) =
          testTimeDeriv Φ q + S * testSpaceDeriv Φ q := by
        simpa [movShearHomeo0, sub_add_cancel] using hdt_pt q.1 (q.2 - S * q.1)
      rw [h1, h2, hdxxt_q q]; dsimp only [KX]; ring,
    hKT_zero, zero_add, hKX_eq]
  exact integral_congr_ae (ae_of_all _ fun q ↦ by
    dsimp only
    have h1 : travelingWave S U (movShearHomeo0 S q).1 (movShearHomeo0 S q).2 = U q.2 := by
      simp [movShearHomeo0]
    rw [h1, hdxx_q q, testSpaceSecondDeriv_apply])

end Papers.arxiv_2311_11573
