module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Papers.arxiv_2303_04683.SystemModel

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametric Closed-Form Solution of Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ (§5.3, App. B)

Formalizes Section 5.3 (Eqs. 24–28, Theorem 2 `\label{thmsolveP3}`) and Appendix B (Lemma B.1
`\label{lemb.1}`, Appendix B.2 `\label{applambdastar}`) of `arXiv:2303.04683v1`, together with
two counterexamples on genuine `FDMANetwork` instances showing necessity of the repaired hypotheses.

## Main declarations

* `Papers.arxiv_2303_04683.FDMANetwork.psiSNR`
* `Papers.arxiv_2303_04683.FDMANetwork.marginalUtilityInv`
* `Papers.arxiv_2303_04683.FDMANetwork.gammaRate`
* `Papers.arxiv_2303_04683.FDMANetwork.bandwidthFn`, `FDMANetwork.totalBandwidthFn`
* `Papers.arxiv_2303_04683.FDMANetwork.optBandwidthP3`, `FDMANetwork.optPowerP3`
* `Papers.arxiv_2303_04683.FDMANetwork.theorem2_isGlobalOptP3`,
  `FDMANetwork.isGlobalOptP3_iff_eq_optP3`
* `Papers.arxiv_2303_04683.FDMANetwork.strictAntiOn_totalBandwidthFn`
* `Papers.arxiv_2303_04683.FDMANetwork.tendsto_totalBandwidthFn_zero_right`,
  `FDMANetwork.tendsto_totalBandwidthFn_atTop`
* `Papers.arxiv_2303_04683.FDMANetwork.existsUnique_lambdaSharp`,
  `FDMANetwork.existsUnique_isGlobalOptP3`
* `Papers.arxiv_2303_04683.FDMANetwork.exists_doubling_upper_bound`,
  `FDMANetwork.bisectionStep_invariant`
* `Papers.arxiv_2303_04683.exists_counterexample_lemmaB1_without_deriv_tendsto_zero`
* `Papers.arxiv_2303_04683.exists_counterexample_theorem2_linear_utility`

## Source correspondence

* Section 5.3 Eqs. (24)–(28), Theorem 2: `FDMANetwork.psiSNR`, `FDMANetwork.marginalUtilityInv`,
  `FDMANetwork.gammaRate`, `FDMANetwork.bandwidthFn`, `FDMANetwork.optBandwidthP3`,
  `FDMANetwork.optPowerP3`, `FDMANetwork.theorem2_isGlobalOptP3`,
  `FDMANetwork.isGlobalOptP3_iff_eq_optP3`.
* Appendix B.1 Lemma B.1 (`\label{lemb.1}`, Results ①–③):
  `FDMANetwork.strictAntiOn_totalBandwidthFn`, `FDMANetwork.tendsto_totalBandwidthFn_zero_right`,
  `FDMANetwork.tendsto_totalBandwidthFn_atTop`, `FDMANetwork.existsUnique_lambdaSharp`,
  `FDMANetwork.existsUnique_isGlobalOptP3`.
* Appendix B.2 Doubling and bisection search:
  `FDMANetwork.exists_doubling_upper_bound`, `FDMANetwork.bisectionStep`,
  `FDMANetwork.bisectionStep_invariant`.

## Formalization Notes

1. **Theorem 2 (`\label{thmsolveP3}`, lines 1577–1624)**: omits strict concavity of $f_n$ (plus the
   Appendix B asymptotic condition $\lim_{x \to \infty} f_n'(x) = 0$ and boundary regularity at
   $0$); see `exists_counterexample_theorem2_linear_utility` and
   `FDMANetwork.theorem2_isGlobalOptP3`.
2. **Lemma B.1 (`\label{lemb.1}`, lines 3133–3161)**: omits $\lim_{x \to \infty} f_n'(x) = 0$,
   needed to rule out $f_n'(x) \ge L > 0$ where Eq. (26) can fail uniqueness; see
   `exists_counterexample_lemmaB1_without_deriv_tendsto_zero` and
   `FDMANetwork.existsUnique_lambdaSharp`.
-/

@[expose] public section
noncomputable section
open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2303_04683
namespace FDMANetwork
variable {N : ℕ}

/-! ### 1. Lambert-$W$ SNR Function $\psi_n(\lambda)$ (Eq. 27, Appendix B.1) -/

/-- Argument $e^{-1}(\frac{g_n \lambda}{\nu_n \beta_n \sigma_n^2} - 1)$ in $\psi_n(\lambda)$. -/
def psiArg (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) : ℝ :=
  Real.exp (-1) * (sys.channelGain n * lam / (ν n * β n * sys.noisePSD n) - 1)
theorem psiArg_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) :
    sys.psiArg β ν n lam =
      Real.exp (-1) * (sys.channelGain n * lam / (ν n * β n * sys.noisePSD n) - 1) := rfl

/-- Closed-form KKT SNR function $\psi_n(\lambda) := \exp(1 + W(\mathrm{psiArg})) - 1$. -/
def psiSNR (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) : ℝ :=
  Real.exp (1 + Real.lambertW (sys.psiArg β ν n lam)) - 1
theorem psiSNR_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) :
    sys.psiSNR β ν n lam = Real.exp (1 + Real.lambertW (sys.psiArg β ν n lam)) - 1 := rfl

@[simp, grind =] theorem psiArg_zero (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) :
    sys.psiArg β ν n 0 = -Real.exp (-1) := by simp [psiArg_def]
@[simp, grind =] theorem psiSNR_zero (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) :
    sys.psiSNR β ν n 0 = 0 := by simp [psiSNR_def, Real.lambertW_neg_exp_neg_one]

theorem psiArg_gt_neg_exp_neg_one (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    -Real.exp (-1) < sys.psiArg β ν n lam := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have : 0 < sys.channelGain n * lam / (ν n * β n * sys.noisePSD n) := by positivity
  rw [psiArg_def]; nlinarith [Real.exp_pos (-1)]

theorem psiArg_ge_neg_exp_neg_one (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 ≤ lam) :
    -Real.exp (-1) ≤ sys.psiArg β ν n lam :=
  (eq_or_lt_of_le hlam).elim (fun h ↦ by simp [← h])
    fun h ↦ (sys.psiArg_gt_neg_exp_neg_one hwf n hβ hν h).le

theorem psiSNR_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 < sys.psiSNR β ν n lam := by
  have hW := Real.lambertW_neg_one_lt (sys.psiArg_gt_neg_exp_neg_one hwf n hβ hν hlam)
  rw [psiSNR_def]; linarith [Real.one_lt_exp_iff.mpr (show 0 < 1 + Real.lambertW _ by linarith)]

theorem psiSNR_nonneg (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ sys.psiSNR β ν n lam :=
  (eq_or_lt_of_le hlam).elim (fun h ↦ by simp [← h]) fun h ↦ (sys.psiSNR_pos hwf n hβ hν h).le

theorem strictMonoOn_psiSNR_Ici (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) :
    StrictMonoOn (sys.psiSNR β ν n) (Ici 0) := fun x hx y hy hxy ↦ by
  have hg := hwf.channelGain_pos n; have hden := mul_pos (mul_pos hν hβ) (hwf.noisePSD_pos n)
  have harg_lt : sys.psiArg β ν n x < sys.psiArg β ν n y := mul_lt_mul_of_pos_left
    (by linarith [div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy hg) hden]) (Real.exp_pos (-1))
  have hW_lt := Real.lambertW_strictMonoOn (sys.psiArg_ge_neg_exp_neg_one hwf n hβ hν hx)
    (sys.psiArg_ge_neg_exp_neg_one hwf n hβ hν hy) harg_lt
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) 1

theorem strictMonoOn_psiSNR (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) :
    StrictMonoOn (sys.psiSNR β ν n) (Ioi 0) :=
  (sys.strictMonoOn_psiSNR_Ici hwf n hβ hν).mono Ioi_subset_Ici_self

theorem continuousOn_psiSNR (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) :
    ContinuousOn (sys.psiSNR β ν n) (Ici 0) := by
  have harg : Continuous (sys.psiArg β ν n) := by unfold psiArg; fun_prop
  exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.add
    (Real.continuousOn_lambertW.comp harg.continuousOn
      (fun _ hlam ↦ sys.psiArg_ge_neg_exp_neg_one hwf n hβ hν hlam)))).sub continuousOn_const

theorem tendsto_psiSNR_zero_right (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) :
    Tendsto (sys.psiSNR β ν n) (𝓝[Ioi 0] 0) (𝓝 0) := by
  have ht : Tendsto (sys.psiSNR β ν n) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt, psiSNR_zero] using (sys.continuousOn_psiSNR hwf n hβ hν) 0 (by simp)
  exact ht.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

theorem tendsto_psiSNR_atTop (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) :
    Tendsto (sys.psiSNR β ν n) atTop atTop := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hc : 0 < Real.exp (-1) * (sys.channelGain n / (ν n * β n * sys.noisePSD n)) := by positivity
  have harg : Tendsto (sys.psiArg β ν n) atTop atTop :=
    ((tendsto_id.const_mul_atTop hc).atTop_add (tendsto_const_nhds (x := -Real.exp (-1)))).congr
      fun _ ↦ by simp only [psiArg_def, id_eq]; ring
  exact ((Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_left atTop 1 (Real.tendsto_lambertW_atTop.comp harg))).atTop_add
      (tendsto_const_nhds (x := (-1 : ℝ)))).congr fun _ ↦ by simp [psiSNR_def, sub_eq_add_neg]

/-- Exact equivalence between the KKT SNR ratio equation and $\vartheta = \psi_n(\lambda)$. -/
theorem vartheta_eq_psiSNR_iff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n)
    {ϑ lam : ℝ} (hϑ : 0 < ϑ) (hlam : 0 < lam) :
    ((Real.logb 2 (1 + ϑ) - ϑ / ((1 + ϑ) * Real.log 2)) * ν n) /
        (sys.channelGain n / (sys.noisePSD n * (1 + ϑ) * Real.log 2)) =
      lam / β n ↔ ϑ = sys.psiSNR β ν n lam := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; have h1ϑ : 0 < 1 + ϑ := by linarith
  have harg := sys.psiArg_gt_neg_exp_neg_one hwf n hβ hν hlam; set u : ℝ := Real.log (1 + ϑ) - 1
  have hu_ge : -1 ≤ u := by linarith [Real.log_pos (show 1 < 1 + ϑ by linarith)]
  have hexp_u : Real.exp (u + 1) = 1 + ϑ := by
    rw [show u + 1 = Real.log (1 + ϑ) by ring, Real.exp_log h1ϑ]
  have hstep1 : ((Real.logb 2 (1 + ϑ) - ϑ / ((1 + ϑ) * Real.log 2)) * ν n) /
      (sys.channelGain n / (sys.noisePSD n * (1 + ϑ) * Real.log 2)) =
      (Real.exp 1 * (u * Real.exp u) + 1) * (ν n * sys.noisePSD n / sys.channelGain n) := by
    rw [← show (1 + ϑ) * Real.log (1 + ϑ) - ϑ = Real.exp 1 * (u * Real.exp u) + 1 by
      rw [show Real.log (1 + ϑ) = u + 1 by ring, ← hexp_u,
        show ϑ = Real.exp (u + 1) - 1 by linarith, Real.exp_add]; ring]
    simp only [Real.logb]; field_simp [hlog2.ne', h1ϑ.ne', hg.ne', hσ.ne']
  have hlam_iff : (Real.exp 1 * (u * Real.exp u) + 1) * (ν n * sys.noisePSD n / sys.channelGain n) =
      lam / β n ↔ u * Real.exp u = sys.psiArg β ν n lam := by
    have he1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    rw [psiArg_def, Real.exp_neg 1]; constructor <;> intro h
    · rw [← inv_mul_cancel_left₀ he1 (u * Real.exp u), show Real.exp 1 * (u * Real.exp u) =
        sys.channelGain n * lam / (ν n * β n * sys.noisePSD n) - 1 by
          field_simp [hg.ne', hσ.ne', hν.ne', hβ.ne'] at h ⊢; linarith]
    · have hmul := congrArg (Real.exp 1 * ·) h; rw [mul_inv_cancel_left₀ he1] at hmul
      rw [show Real.exp 1 * (u * Real.exp u) + 1 =
        sys.channelGain n * lam / (ν n * β n * sys.noisePSD n) by linarith]
      field_simp [hg.ne', hσ.ne', hν.ne', hβ.ne']
  rw [hstep1, hlam_iff, ← Real.lambertW_eq_iff harg.le hu_ge, psiSNR_def]; constructor <;> intro h
  · rw [show 1 + Real.lambertW (sys.psiArg β ν n lam) = Real.log (1 + ϑ) by rw [h]; ring,
      Real.exp_log h1ϑ]; ring
  · have h2 := congrArg Real.log (show Real.exp (1 + Real.lambertW (sys.psiArg β ν n lam)) = 1 + ϑ
      by linarith)
    rw [Real.log_exp] at h2; linarith

theorem psiSNR_kkt_identity (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    ((Real.logb 2 (1 + sys.psiSNR β ν n lam) -
        sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)) * ν n) /
      (sys.channelGain n / (sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2)) =
      lam / β n :=
  (sys.vartheta_eq_psiSNR_iff hwf n hβ hν (sys.psiSNR_pos hwf n hβ hν hlam) hlam).mpr rfl

theorem logb_sub_div_psiSNR_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 < Real.logb 2 (1 + sys.psiSNR β ν n lam) -
      sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2) :=
  logb_two_one_add_sub_div_pos (sys.psiSNR_pos hwf n hβ hν hlam)

/-! ### 2. Inverse Marginal Utility and Target Rate $\gamma_n(\lambda)$ (Eqs. 24–26, 28) -/

/-- Inverse marginal utility $(f_n')^{-1}(y)$ on $(0, \infty)$ with fallback $0$. -/
def marginalUtilityInv (sys : FDMANetwork N) (n : Fin N) (y : ℝ) : ℝ := by
  classical exact if h : ∃ ξ > 0, deriv (sys.utilityFun n) ξ = y then Classical.choose h else 0

theorem marginalUtilityInv_of_exists (sys : FDMANetwork N) (n : Fin N) {y : ℝ}
    (h : ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y) :
    0 < sys.marginalUtilityInv n y ∧
      deriv (sys.utilityFun n) (sys.marginalUtilityInv n y) = y := by
  classical simp only [marginalUtilityInv, h, ↓reduceDIte]; exact Classical.choose_spec h
theorem marginalUtilityInv_of_not_exists (sys : FDMANetwork N) (n : Fin N) {y : ℝ}
    (h : ¬ ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y) :
    sys.marginalUtilityInv n y = 0 := by classical simp only [marginalUtilityInv, h, ↓reduceDIte]

theorem marginalUtilityInv_nonneg (sys : FDMANetwork N) (n : Fin N) (y : ℝ) :
    0 ≤ sys.marginalUtilityInv n y := by
  by_cases h : ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y
  · exact (sys.marginalUtilityInv_of_exists n h).1.le
  · rw [sys.marginalUtilityInv_of_not_exists n h]
theorem marginalUtilityInv_pos_iff (sys : FDMANetwork N) (n : Fin N) (y : ℝ) :
    0 < sys.marginalUtilityInv n y ↔ ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y :=
  ⟨fun hpos ↦ by by_contra hnot; linarith [sys.marginalUtilityInv_of_not_exists n hnot],
    fun h ↦ (sys.marginalUtilityInv_of_exists n h).1⟩
theorem marginalUtilityInv_eq_zero_iff (sys : FDMANetwork N) (n : Fin N) (y : ℝ) :
    sys.marginalUtilityInv n y = 0 ↔ ¬ ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y :=
  ⟨fun h0 hex ↦ by linarith [(sys.marginalUtilityInv_of_exists n hex).1],
    sys.marginalUtilityInv_of_not_exists n⟩

theorem marginalUtilityInv_eq_of_deriv_eq (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    {n : Fin N} (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    {ξ y : ℝ} (hξ : 0 < ξ) (hderiv : deriv (sys.utilityFun n) ξ = y) :
    sys.marginalUtilityInv n y = ξ :=
  let ⟨hpos, heq⟩ := sys.marginalUtilityInv_of_exists n ⟨ξ, hξ, hderiv⟩
  (hcond2.strictAntiOn_deriv_Ioi hstrict).injOn hpos hξ (heq.trans hderiv.symm)

private lemma continuousOn_deriv_utilityFun (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    (n : Fin N) : ContinuousOn (deriv (sys.utilityFun n)) (Ioi (0 : ℝ)) :=
  fun x hx ↦ (hcond2.second_differentiableOn_Ioi n x hx).continuousAt.continuousWithinAt

/-- Range dichotomy for `marginalUtilityInv` at $y > 0$ when $\lim_{x \to \infty} f_n'(x) = 0$. -/
theorem marginalUtilityInv_pos_or_deriv_le (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    {n : Fin N} (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    (0 < sys.marginalUtilityInv n y ∧
        deriv (sys.utilityFun n) (sys.marginalUtilityInv n y) = y) ∨
      (sys.marginalUtilityInv n y = 0 ∧ ∀ x > 0, deriv (sys.utilityFun n) x < y) := by
  by_cases hex : ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = y
  · exact Or.inl (sys.marginalUtilityInv_of_exists n hex)
  · refine Or.inr ⟨sys.marginalUtilityInv_of_not_exists n hex, fun x hx ↦ ?_⟩
    by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hlt
    · exact hex ⟨x, hx, heq.symm⟩
    · obtain ⟨M, hM⟩ := eventually_atTop.mp (htend0 (Iio_mem_nhds hy))
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' (le_max_left x M)
        ((sys.continuousOn_deriv_utilityFun hcond2 n).mono (fun _ hz ↦ lt_of_lt_of_le hx hz.1))
        ⟨(hM (max x M) (le_max_right x M)).le, hlt.le⟩
      exact hex ⟨ξ, lt_of_lt_of_le hx hξ_mem.1, hξ_eq⟩

theorem antitoneOn_marginalUtilityInv (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    {n : Fin N} (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) :
    AntitoneOn (sys.marginalUtilityInv n) (Ioi (0 : ℝ)) := fun y₁ hy₁ y₂ hy₂ hy ↦ by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0 hy₂ with ⟨hξ₂_pos, hξ₂_eq⟩ | ⟨h0, _⟩
    · rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0 hy₁ with
        ⟨hξ₁_pos, hξ₁_eq⟩ | ⟨_, hbound₁⟩
      · by_contra hgt; push Not at hgt
        linarith [hcond2.antitoneOn_deriv_Ioi n hξ₁_pos hξ₂_pos hgt.le]
      · linarith [hbound₁ (sys.marginalUtilityInv n y₂) hξ₂_pos]
    · rw [h0]; exact sys.marginalUtilityInv_nonneg n y₁

/-- Continuity of `marginalUtilityInv` at every $y_0 > 0$. -/
theorem continuousAt_marginalUtilityInv (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    {n : Fin N} (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousAt (sys.marginalUtilityInv n) y₀ := by
  rw [Metric.continuousAt_iff]; intro ε hε; have hsanti := hcond2.strictAntiOn_deriv_Ioi hstrict
  rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0 hy₀ with
    ⟨hξ₀_pos, hξ₀_eq⟩ | ⟨hξ₀_zero, hbound₀⟩
  · set ξ₀ := sys.marginalUtilityInv n y₀; set a := max (ξ₀ / 2) (ξ₀ - ε / 2); set b := ξ₀ + ε / 2
    have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hξ₀_pos) (le_max_left _ _)
    have ha_lt : a < ξ₀ := max_lt (half_lt_self hξ₀_pos) (by linarith)
    have hb_gt : ξ₀ < b := by dsimp [b]; linarith
    have hga : y₀ < deriv (sys.utilityFun n) a := hξ₀_eq ▸ hsanti ha_pos hξ₀_pos ha_lt
    have hgb : deriv (sys.utilityFun n) b < y₀ :=
      hξ₀_eq ▸ hsanti hξ₀_pos (ha_pos.trans (ha_lt.trans hb_gt)) hb_gt
    set δ := min (y₀ / 2) (min (y₀ - deriv (sys.utilityFun n) b) (deriv (sys.utilityFun n) a - y₀))
    refine ⟨δ, lt_min (half_pos hy₀) (lt_min (sub_pos.mpr hgb) (sub_pos.mpr hga)), fun {y} hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢; have hy_abs := abs_lt.mp hd
    have hδ1 : δ ≤ y₀ - deriv (sys.utilityFun n) b := (min_le_right _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ deriv (sys.utilityFun n) a - y₀ := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' (ha_lt.trans hb_gt).le
      ((sys.continuousOn_deriv_utilityFun hcond2 n).mono (fun _ hz ↦ lt_of_lt_of_le ha_pos hz.1))
      ⟨by linarith, by linarith⟩
    rw [sys.marginalUtilityInv_eq_of_deriv_eq hcond2 hstrict (lt_of_lt_of_le ha_pos hξ_mem.1) hξ_eq]
    exact abs_lt.mpr ⟨by linarith [(le_max_right (ξ₀ / 2) (ξ₀ - ε / 2)).trans hξ_mem.1],
      by have := hξ_mem.2; dsimp [b] at this; linarith⟩
  · set δ := min (y₀ / 2) (y₀ - deriv (sys.utilityFun n) (ε / 2))
    refine ⟨δ, lt_min (half_pos hy₀) (sub_pos.mpr (hbound₀ (ε / 2) (half_pos hε))), fun {y} hd ↦ ?_⟩
    rw [Real.dist_eq] at hd ⊢; have hy_abs := abs_lt.mp hd
    have hδ1 : δ ≤ y₀ / 2 := min_le_left _ _
    have hδ2 : δ ≤ y₀ - deriv (sys.utilityFun n) (ε / 2) := min_le_right _ _
    rw [hξ₀_zero, sub_zero, abs_of_nonneg (sys.marginalUtilityInv_nonneg n y)]
    rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0 (by linarith : 0 < y) with
      ⟨hξ_pos, hξ_eq⟩ | ⟨h0, _⟩
    · by_contra hge; push Not at hge
      linarith [hcond2.antitoneOn_deriv_Ioi n (half_pos hε) hξ_pos (by linarith)]
    · linarith

theorem continuousOn_marginalUtilityInv (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    {n : Fin N} (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) :
    ContinuousOn (sys.marginalUtilityInv n) (Ioi (0 : ℝ)) :=
  fun _ hy ↦ (sys.continuousAt_marginalUtilityInv hcond2 hstrict htend0 hy).continuousWithinAt

/-- Argument $\frac{\beta_n \sigma_n^2 (1 + \psi_n(\lambda)) \ln 2}{c_n g_n}$ of $(f_n')^{-1}$. -/
def gammaArg (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) : ℝ :=
  β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 /
    (sys.priorityWeight n * sys.channelGain n)
theorem gammaArg_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) :
    sys.gammaArg β ν n lam = β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 /
      (sys.priorityWeight n * sys.channelGain n) := rfl

theorem gammaArg_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < sys.gammaArg β ν n lam := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hc := hwf.priorityWeight_pos n; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hψ := sys.psiSNR_nonneg hwf n hβ hν hlam; rw [gammaArg_def]; positivity

/-- Unconstrained KKT target rate $\gamma_n(\lambda) := r_{n,\mathrm{e}} + (f_n')^{-1}(\cdot)$. -/
def gammaRate (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) : ℝ :=
  sys.eavesdropRate n + sys.marginalUtilityInv n (sys.gammaArg β ν n lam)
theorem gammaRate_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) :
    sys.gammaRate β ν n lam =
      sys.eavesdropRate n + sys.marginalUtilityInv n (sys.gammaArg β ν n lam) := rfl

theorem eavesdropRate_le_gammaRate (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N)
    (lam : ℝ) : sys.eavesdropRate n ≤ sys.gammaRate β ν n lam := by
  rw [gammaRate_def]; linarith [sys.marginalUtilityInv_nonneg n (sys.gammaArg β ν n lam)]

/-- Single-user bandwidth demand $\mathcal{B}_n(\lambda)$. -/
def bandwidthFn (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) : ℝ :=
  max (sys.gammaRate β ν n lam) (sys.minRate n) / Real.logb 2 (1 + sys.psiSNR β ν n lam)
theorem bandwidthFn_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (n : Fin N) (lam : ℝ) :
    sys.bandwidthFn β ν n lam =
      max (sys.gammaRate β ν n lam) (sys.minRate n) / Real.logb 2 (1 + sys.psiSNR β ν n lam) := rfl

/-- Total bandwidth demand $\Psi(\lambda) := \sum_{n \in \mathcal{N}} \mathcal{B}_n(\lambda)$. -/
def totalBandwidthFn (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) : ℝ :=
  ∑ n : Fin N, sys.bandwidthFn β ν n lam
theorem totalBandwidthFn_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) :
    sys.totalBandwidthFn β ν lam = ∑ n : Fin N, sys.bandwidthFn β ν n lam := rfl

/-- Closed-form optimal bandwidth $B_n^{\#}(\bm{\beta}, \bm{\nu}) := \mathcal{B}_n(\lambda)$. -/
def optBandwidthP3 (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) : ℝ :=
  sys.bandwidthFn β ν n lam
theorem optBandwidthP3_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) :
    sys.optBandwidthP3 β ν lam n = sys.bandwidthFn β ν n lam := rfl

/-- Closed-form optimal power $p_n^{\#} := \sigma_n^2 B_n^{\#} \psi_n(\lambda) / g_n$. -/
def optPowerP3 (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) : ℝ :=
  sys.noisePSD n * sys.optBandwidthP3 β ν lam n * sys.psiSNR β ν n lam / sys.channelGain n
theorem optPowerP3_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) :
    sys.optPowerP3 β ν lam n =
      sys.noisePSD n * sys.optBandwidthP3 β ν lam n * sys.psiSNR β ν n lam /
        sys.channelGain n := rfl

/-! ### 3. Repaired Theorem 2, Joint Strict Concavity, and Primal Uniqueness (Appendix B.1) -/

theorem logb_one_add_psiSNR_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 < Real.logb 2 (1 + sys.psiSNR β ν n lam) :=
  Real.logb_pos one_lt_two (by linarith [sys.psiSNR_pos hwf n hβ hν hlam])

theorem optBandwidthP3_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 < sys.optBandwidthP3 β ν lam n :=
  div_pos (lt_of_lt_of_le (hcond1 n).2.1 (le_max_right _ _))
    (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam)

theorem optPowerP3_pos (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 < sys.optPowerP3 β ν lam n := by
  have hσ := hwf.noisePSD_pos n; have hg := hwf.channelGain_pos n
  have hψ := sys.psiSNR_pos hwf n hβ hν hlam
  have hB := sys.optBandwidthP3_pos hwf hcond1 n hβ hν hlam; rw [optPowerP3_def]; positivity

theorem snr_optP3_eq_psiSNR (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    sys.channelGain n * sys.optPowerP3 β ν lam n /
        (sys.noisePSD n * sys.optBandwidthP3 β ν lam n) = sys.psiSNR β ν n lam := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hB := sys.optBandwidthP3_pos hwf hcond1 n hβ hν hlam
  rw [optPowerP3_def]; field_simp [hg.ne', hσ.ne', hB.ne']

theorem transmissionRate_optP3_eq_max (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n)
    {lam : ℝ} (hlam : 0 < lam) :
    sys.transmissionRate n (sys.optPowerP3 β ν lam n) (sys.optBandwidthP3 β ν lam n) =
      max (sys.gammaRate β ν n lam) (sys.minRate n) := by
  rw [transmissionRate_def, sys.snr_optP3_eq_psiSNR hwf hcond1 n hβ hν hlam,
    optBandwidthP3_def, bandwidthFn_def]
  exact div_mul_cancel₀ _ (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam).ne'

theorem minRate_le_transmissionRate_optP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n)
    {lam : ℝ} (hlam : 0 < lam) :
    sys.minRate n ≤
      sys.transmissionRate n (sys.optPowerP3 β ν lam n) (sys.optBandwidthP3 β ν lam n) := by
  rw [sys.transmissionRate_optP3_eq_max hwf hcond1 n hβ hν hlam]; exact le_max_right _ _

/-- Primal feasibility of $(\bm{p}^{\#}, \bm{B}^{\#})$ if $\Psi(\lambda) \le B_{\mathrm{total}}$. -/
theorem isFeasibleP1_optP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {lam : ℝ} (hlam : 0 < lam)
    (hsum : sys.totalBandwidthFn β ν lam ≤ sys.bTotal) :
    sys.IsFeasibleP1 (sys.optPowerP3 β ν lam) (sys.optBandwidthP3 β ν lam) :=
  ⟨fun n ↦ (sys.optPowerP3_pos hwf hcond1 n (hβ n) (hν n) hlam).le,
    fun n ↦ sys.optBandwidthP3_pos hwf hcond1 n (hβ n) (hν n) hlam,
    by simpa only [totalBandwidthFn_def, optBandwidthP3_def] using hsum,
    fun n ↦ sys.minRate_le_transmissionRate_optP3 hwf hcond1 n (hβ n) (hν n) hlam⟩

/-- Closed-form dual rate-constraint multiplier $\tau_n^{\#}$. -/
def muSharp (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) : ℝ :=
  ν n * (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 / sys.channelGain n -
    sys.priorityWeight n * deriv (sys.utilityFun n)
      (max (sys.gammaRate β ν n lam) (sys.minRate n) - sys.eavesdropRate n))
theorem muSharp_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (lam : ℝ) (n : Fin N) :
    sys.muSharp β ν lam n =
      ν n * (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 / sys.channelGain n -
        sys.priorityWeight n * deriv (sys.utilityFun n)
          (max (sys.gammaRate β ν n lam) (sys.minRate n) - sys.eavesdropRate n)) := rfl

theorem muSharp_nonneg (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond2 : sys.Condition2)
    {β ν : Fin N → ℝ} (n : Fin N) (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam)
    (hrs0 : 0 < max (sys.gammaRate β ν n lam) (sys.minRate n) - sys.eavesdropRate n) :
    0 ≤ sys.muSharp β ν lam n := by
  have hc := hwf.priorityWeight_pos n; have hg := hwf.channelGain_pos n
  rw [muSharp_def]; refine mul_nonneg hν.le ?_
  rw [show β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 / sys.channelGain n =
    sys.priorityWeight n * sys.gammaArg β ν n lam by rw [gammaArg_def]; field_simp [hc.ne', hg.ne']]
  rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0
      (sys.gammaArg_pos hwf n hβ hν hlam.le) with ⟨hξ_pos, hξ_eq⟩ | ⟨_, hbound⟩
  · have hderiv_le := hcond2.antitoneOn_deriv_Ioi n hξ_pos hrs0
      (by linarith [le_max_left (sys.gammaRate β ν n lam) (sys.minRate n),
        sys.gammaRate_def β ν n lam])
    rw [hξ_eq] at hderiv_le; nlinarith
  · nlinarith [hbound _ hrs0]

theorem muSharp_compl_slackness (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n)
    {lam : ℝ} (hlam : 0 < lam) :
    sys.muSharp β ν lam n * (sys.minRate n -
      sys.transmissionRate n (sys.optPowerP3 β ν lam n) (sys.optBandwidthP3 β ν lam n)) = 0 := by
  rw [sys.transmissionRate_optP3_eq_max hwf hcond1 n hβ hν hlam]
  rcases le_or_gt (sys.gammaRate β ν n lam) (sys.minRate n) with hle | hgt
  · rw [max_eq_right hle, sub_self, mul_zero]
  · have hinv_pos : 0 < sys.marginalUtilityInv n (sys.gammaArg β ν n lam) := by
      have := (hcond1 n).1; rw [gammaRate_def] at hgt; linarith
    have hderiv := (sys.marginalUtilityInv_of_exists n
      ((sys.marginalUtilityInv_pos_iff n _).mp hinv_pos)).2
    have hc := hwf.priorityWeight_pos n; have hg := hwf.channelGain_pos n
    rw [show sys.muSharp β ν lam n = 0 by
      rw [muSharp_def, max_eq_left hgt.le, gammaRate_def, add_sub_cancel_left, hderiv, gammaArg_def]
      field_simp [hc.ne', hg.ne']; ring, zero_mul]

private lemma psiSNR_kkt_B_coeff (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    ν n * (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 / sys.channelGain n) *
      (Real.logb 2 (1 + sys.psiSNR β ν n lam) -
        sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)) = lam := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ψ : 0 < 1 + sys.psiSNR β ν n lam := by linarith [sys.psiSNR_pos hwf n hβ hν hlam]
  have hid := sys.psiSNR_kkt_identity hwf n hβ hν hlam
  have hden_ne : sys.channelGain n / (sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2) ≠
      0 := by positivity
  have hid2 : (Real.logb 2 (1 + sys.psiSNR β ν n lam) -
        sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)) * ν n =
      (lam / β n) * (sys.channelGain n /
        (sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2)) := by
    field_simp [hden_ne] at hid ⊢; linarith
  calc _ = (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 / sys.channelGain n) *
          ((Real.logb 2 (1 + sys.psiSNR β ν n lam) -
            sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)) * ν n) := by ring
    _ = lam := by rw [hid2]; field_simp [hg.ne', hσ.ne', hlog2.ne', h1ψ.ne', hβ.ne']

theorem pSharp_stationarity (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    -(ν n * sys.priorityWeight n * deriv (sys.utilityFun n)
        (sys.secrecyRate n (sys.optPowerP3 β ν lam n) (sys.optBandwidthP3 β ν lam n)) +
      sys.muSharp β ν lam n) *
      (sys.channelGain n / (sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2)) +
      ν n * β n = 0 := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ψ : 0 < 1 + sys.psiSNR β ν n lam := by linarith [sys.psiSNR_pos hwf n hβ hν hlam]
  rw [secrecyRate_def, sys.transmissionRate_optP3_eq_max hwf hcond1 n hβ hν hlam, muSharp_def]
  field_simp [hg.ne', hσ.ne', hlog2.ne', h1ψ.ne']; ring

theorem BSharp_stationarity (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    -(ν n * sys.priorityWeight n * deriv (sys.utilityFun n)
        (sys.secrecyRate n (sys.optPowerP3 β ν lam n) (sys.optBandwidthP3 β ν lam n)) +
      sys.muSharp β ν lam n) *
      (Real.logb 2 (1 + sys.psiSNR β ν n lam) -
        sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)) + lam = 0 := by
  rw [secrecyRate_def, sys.transmissionRate_optP3_eq_max hwf hcond1 n hβ hν hlam]
  rw [show ν n * sys.priorityWeight n * deriv (sys.utilityFun n)
      (max (sys.gammaRate β ν n lam) (sys.minRate n) - sys.eavesdropRate n) +
      sys.muSharp β ν lam n =
      ν n * (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 /
        sys.channelGain n) by rw [muSharp_def]; ring]
  linarith [sys.psiSNR_kkt_B_coeff hwf n hβ hν hlam]

private lemma continuousOn_utilityFun_Ici (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    (n : Fin N) (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0) :
    ContinuousOn (sys.utilityFun n) (Ici (0 : ℝ)) := fun x hx ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hx_pos
  · exact (continuousWithinAt_insert_self.mpr hcont0).mono fun y hy ↦
      (eq_or_lt_of_le (mem_Ici.mp hy)).elim (fun h ↦ Or.inl h.symm) Or.inr
  · exact (hcond2.differentiableOn_Ioi n x hx_pos).continuousAt.continuousWithinAt

private lemma utilityFun_sub_le_deriv_mul (sys : FDMANetwork N) (hcond2 : sys.Condition2)
    (n : Fin N) {x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 ≤ x)
    (h0 : x = 0 → ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0) :
    sys.utilityFun n x - sys.utilityFun n x₀ ≤ deriv (sys.utilityFun n) x₀ * (x - x₀) := by
  have hpos : ∀ t > 0, sys.utilityFun n t - sys.utilityFun n x₀ ≤
      deriv (sys.utilityFun n) x₀ * (t - x₀) := fun t ht ↦ by
    have hgrad := concaveOn_le_add_fderiv (hcond2.concaveOn_Ioi n) hx₀ ht
      (hcond2.differentiableOn_Ioi n x₀ hx₀)
    rw [(hcond2.differentiableOn_Ioi n x₀ hx₀).hasDerivAt.hasFDerivAt.fderiv] at hgrad
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hgrad; linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact le_of_tendsto_of_tendsto ((h0 rfl).sub tendsto_const_nhds)
      ((show Continuous (fun t : ℝ ↦ deriv (sys.utilityFun n) x₀ * (t - x₀)) by
        fun_prop).continuousWithinAt.tendsto)
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hpos t ht)
  · exact hpos x hx_pos

private lemma parametricTermP3_sub_le_lam_mul (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hbdry : sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    (hβ : 0 < β n) (hν : 0 < ν n) {lam p B : ℝ} (hlam : 0 < lam) (hp : 0 ≤ p) (hB : 0 < B)
    (hr : sys.minRate n ≤ sys.transmissionRate n p B) :
    sys.parametricTermP3 n (β n) (ν n) p B -
        sys.parametricTermP3 n (β n) (ν n) (sys.optPowerP3 β ν lam n)
          (sys.optBandwidthP3 β ν lam n) ≤ lam * (B - sys.optBandwidthP3 β ν lam n) := by
  set p0 := sys.optPowerP3 β ν lam n; set B0 := sys.optBandwidthP3 β ν lam n
  set rs0 := sys.secrecyRate n p0 B0; set rs := sys.secrecyRate n p B
  set M := sys.gammaArg β ν n lam
  set C1 := sys.channelGain n / (sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2)
  set C2 := Real.logb 2 (1 + sys.psiSNR β ν n lam) -
    sys.psiSNR β ν n lam / ((1 + sys.psiSNR β ν n lam) * Real.log 2)
  have hM_pos : 0 < M := sys.gammaArg_pos hwf n hβ hν hlam.le
  have hp0 := sys.optPowerP3_pos hwf hcond1 n hβ hν hlam
  have hB0 := sys.optBandwidthP3_pos hwf hcond1 n hβ hν hlam
  have hr_fderiv := sys.hasFDerivAt_transmissionRate hwf n hp0.le hB0
  have hr_grad := concaveOn_le_add_fderiv (sys.concaveOn_transmissionRate hwf n)
    (x₁ := (p0, B0)) (x₂ := (p, B)) ⟨hp0.le, hB0⟩ ⟨hp, hB⟩ hr_fderiv.differentiableAt
  rw [hr_fderiv.fderiv, show sys.channelGain n * p0 / (sys.noisePSD n * B0) = sys.psiSNR β ν n lam
    from sys.snr_optP3_eq_psiSNR hwf hcond1 n hβ hν hlam] at hr_grad
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, add_apply, smul_apply] at hr_grad
  have hrs_sub : rs - rs0 ≤ C1 * (p - p0) + C2 * (B - B0) := by
    linarith [show rs - rs0 = sys.transmissionRate n p B - sys.transmissionRate n p0 B0 by
      dsimp [rs, rs0]; rw [secrecyRate_def, secrecyRate_def]; ring]
  have hrs0_eq : rs0 = max (sys.gammaRate β ν n lam) (sys.minRate n) - sys.eavesdropRate n := by
    dsimp [rs0, p0, B0]
    rw [secrecyRate_def, sys.transmissionRate_optP3_eq_max hwf hcond1 n hβ hν hlam]
  have hrs_nonneg : 0 ≤ rs := (sys.secrecyRate_nonneg_of_condition1 hcond1 n hr).2
  have hfn_sub : sys.utilityFun n rs - sys.utilityFun n rs0 ≤ M * (rs - rs0) := by
    rcases lt_or_ge (sys.minRate n) (sys.gammaRate β ν n lam) with hgt | hle
    · have hrs0_xi : rs0 = sys.marginalUtilityInv n M := by
        rw [hrs0_eq, max_eq_left hgt.le, gammaRate_def, add_sub_cancel_left]
      have hinv_pos : 0 < sys.marginalUtilityInv n M := by
        have := (hcond1 n).1; rw [gammaRate_def] at hgt; linarith
      obtain ⟨_, hderiv_eq⟩ := sys.marginalUtilityInv_of_exists n
        ((sys.marginalUtilityInv_pos_iff n M).mp hinv_pos)
      have hsub := sys.utilityFun_sub_le_deriv_mul hcond2 n (hrs0_xi ▸ hinv_pos) hrs_nonneg
        fun hrs0' ↦ hbdry.resolve_left (not_lt.mpr (by
          dsimp [rs] at hrs0'; rw [secrecyRate_def] at hrs0'; linarith))
      rwa [hrs0_xi, hderiv_eq, ← hrs0_xi] at hsub
    · have hrs0_rmin : rs0 = sys.minRate n - sys.eavesdropRate n := by
        rw [hrs0_eq, max_eq_right hle]
      have hrs0_nonneg : 0 ≤ rs0 := by linarith [(hcond1 n).1]
      have hrs0_le : rs0 ≤ rs := by dsimp [rs]; rw [secrecyRate_def, hrs0_rmin]; linarith
      rcases eq_or_lt_of_le hrs0_le with heq | _
      · rw [heq]; simp
      · have hf_cont : ContinuousOn (sys.utilityFun n) (Icc rs0 rs) := by
          rcases eq_or_lt_of_le hrs0_nonneg with _ | hrs0_pos
          · exact (sys.continuousOn_utilityFun_Ici hcond2 n
              (hbdry.resolve_left (not_lt.mpr (by linarith)))).mono
              fun _ hy ↦ hrs0_nonneg.trans hy.1
          · exact fun z hz ↦ (hcond2.differentiableOn_Ioi n z
              (lt_of_lt_of_le hrs0_pos hz.1)).continuousAt.continuousWithinAt
        have hf_diff : DifferentiableOn ℝ (sys.utilityFun n) (interior (Icc rs0 rs)) := by
          rw [interior_Icc]; exact fun z hz ↦ (hcond2.differentiableOn_Ioi n z
            (lt_of_le_of_lt hrs0_nonneg hz.1)).differentiableWithinAt
        have hderiv_le : ∀ z ∈ interior (Icc rs0 rs), deriv (sys.utilityFun n) z ≤ M := by
          rw [interior_Icc]; intro z hz
          rcases sys.marginalUtilityInv_pos_or_deriv_le hcond2 htend0 hM_pos with
            ⟨hξ_pos, hξ_eq⟩ | ⟨_, hlt_M⟩
          · rw [gammaRate_def] at hle
            exact hξ_eq ▸ hcond2.antitoneOn_deriv_Ioi n hξ_pos
              (lt_of_le_of_lt hrs0_nonneg hz.1) (by linarith [hz.1])
          · exact (hlt_M z (lt_of_le_of_lt hrs0_nonneg hz.1)).le
        exact (convex_Icc rs0 rs).image_sub_le_mul_sub_of_deriv_le hf_cont hf_diff hderiv_le
          rs0 (left_mem_Icc.mpr hrs0_le) rs (right_mem_Icc.mpr hrs0_le) hrs0_le
  have hc := hwf.priorityWeight_pos n; have hg := hwf.channelGain_pos n
  have hσ := hwf.noisePSD_pos n; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1ψ : 0 < 1 + sys.psiSNR β ν n lam := by linarith [sys.psiSNR_pos hwf n hβ hν hlam]
  have hcoeff_eq : ν n * sys.priorityWeight n * M =
      ν n * (β n * sys.noisePSD n * (1 + sys.psiSNR β ν n lam) * Real.log 2 /
        sys.channelGain n) := by dsimp [M]; rw [gammaArg_def]; field_simp [hc.ne', hg.ne']
  have hC1 : ν n * sys.priorityWeight n * M * C1 = ν n * β n := by
    rw [hcoeff_eq]; dsimp [C1]; field_simp [hg.ne', hσ.ne', h1ψ.ne', hlog2.ne']
  have hC2 : ν n * sys.priorityWeight n * M * C2 = lam := by
    rw [hcoeff_eq]; exact sys.psiSNR_kkt_B_coeff hwf n hβ hν hlam
  have h1 := mul_le_mul_of_nonneg_left
    (hfn_sub.trans (mul_le_mul_of_nonneg_left hrs_sub hM_pos.le)) (mul_pos hν hc).le
  rw [show ν n * sys.priorityWeight n * (M * (C1 * (p - p0) + C2 * (B - B0))) =
      (ν n * sys.priorityWeight n * M * C1) * (p - p0) +
        (ν n * sys.priorityWeight n * M * C2) * (B - B0) by ring, hC1, hC2] at h1
  simp only [parametricTermP3_def, weightedUtility_def]
  change ν n * (sys.priorityWeight n * sys.utilityFun n rs - β n * (p + sys.circuitPower n)) -
      ν n * (sys.priorityWeight n * sys.utilityFun n rs0 - β n * (p0 + sys.circuitPower n)) ≤ _
  linarith

/-- Repaired sufficiency of Theorem 2 for Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$. -/
theorem theorem2_isGlobalOptP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {lam : ℝ}
    (hlam : 0 < lam) (hsum : sys.totalBandwidthFn β ν lam = sys.bTotal) :
    sys.IsGlobalOptP3 β ν (sys.optPowerP3 β ν lam) (sys.optBandwidthP3 β ν lam) := by
  refine ⟨sys.isFeasibleP1_optP3 hwf hcond1 hβ hν hlam hsum.le,
    fun p' B' ⟨hp', hB', hsum', hr'⟩ ↦ ?_⟩
  have hsum_ineq :
      sys.objP3 β ν p' B' - sys.objP3 β ν (sys.optPowerP3 β ν lam) (sys.optBandwidthP3 β ν lam) ≤
        ∑ n : Fin N, lam * (B' n - sys.optBandwidthP3 β ν lam n) := by
    simp only [objP3_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun n _ ↦ sys.parametricTermP3_sub_le_lam_mul hwf hcond1 hcond2 n
      (htend0 n) (hbdry n) (hβ n) (hν n) hlam (hp' n) (hB' n) (hr' n)
  have hsum_B0 : ∑ n : Fin N, sys.optBandwidthP3 β ν lam n = sys.bTotal := by
    simpa only [optBandwidthP3_def, totalBandwidthFn_def] using hsum
  have hsum_lam_nonpos : ∑ n : Fin N, lam * (B' n - sys.optBandwidthP3 β ν lam n) ≤ 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_B0]
    exact mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith)
  linarith

private lemma strictConcaveOn_logb_one_add_mul {c : ℝ} (hc : 0 < c) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ Real.logb 2 (1 + c * x)) := by
  refine ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  simp only [mem_Ici] at hx hy
  have hlt := strictConcaveOn_log_Ioi.2 (show 1 + c * x ∈ Ioi 0 by simp only [mem_Ioi]; positivity)
    (show 1 + c * y ∈ Ioi 0 by simp only [mem_Ioi]; positivity)
    (fun h ↦ hne (mul_left_cancel₀ hc.ne' (by linarith))) ha hb hab
  rw [show a • (1 + c * x) + b • (1 + c * y) = 1 + c * (a • x + b • y) by
    simp only [smul_eq_mul]; linear_combination hab] at hlt
  simp only [Real.logb, smul_eq_mul] at hlt ⊢
  linarith [div_lt_div_of_pos_right hlt (Real.log_pos one_lt_two),
    show (a * Real.log (1 + c * x) + b * Real.log (1 + c * y)) / Real.log 2 =
      a * (Real.log (1 + c * x) / Real.log 2) + b * (Real.log (1 + c * y) / Real.log 2) by ring]

private lemma strictConcave_utility_secrecyRate_step (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (n : Fin N) {S : Set ℝ} (hf_sc : StrictConcaveOn ℝ S (sys.utilityFun n))
    (hf_mono : StrictMonoOn (sys.utilityFun n) S) {z₁ z₂ : ℝ × ℝ}
    (hp₁ : 0 < z₁.1) (hB₁ : 0 < z₁.2) (hs₁ : sys.secrecyRate n z₁.1 z₁.2 ∈ S)
    (hp₂ : 0 < z₂.1) (hB₂ : 0 < z₂.2) (hs₂ : sys.secrecyRate n z₂.1 z₂.2 ∈ S)
    (hne : z₁ ≠ z₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs_mid : sys.secrecyRate n (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2 ∈ S) :
    a * sys.utilityFun n (sys.secrecyRate n z₁.1 z₁.2) +
        b * sys.utilityFun n (sys.secrecyRate n z₂.1 z₂.2) <
      sys.utilityFun n (sys.secrecyRate n (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2) := by
  have hrs_comb_mem := hf_sc.1 hs₁ hs₂ ha.le hb.le hab
  by_cases hray : z₁.2⁻¹ • z₁.1 = z₂.2⁻¹ • z₂.1
  · simp only [smul_eq_mul] at hray
    have hB_ne : z₁.2 ≠ z₂.2 := fun hBeq ↦ hne (Prod.ext (by
      have h1 := congrArg (z₁.2 * ·) hray
      rwa [mul_inv_cancel_left₀ hB₁.ne', hBeq, mul_inv_cancel_left₀ hB₂.ne'] at h1) hBeq)
    have hlog_eq : Real.logb 2 (1 + sys.channelGain n * z₁.1 / (sys.noisePSD n * z₁.2)) =
        Real.logb 2 (1 + sys.channelGain n * z₂.1 / (sys.noisePSD n * z₂.2)) := by
      congr 2; rw [show sys.channelGain n * z₁.1 / (sys.noisePSD n * z₁.2) =
          (sys.channelGain n / sys.noisePSD n) * (z₁.2⁻¹ * z₁.1) by ring,
        show sys.channelGain n * z₂.1 / (sys.noisePSD n * z₂.2) =
          (sys.channelGain n / sys.noisePSD n) * (z₂.2⁻¹ * z₂.1) by ring, hray]
    have hlog_pos : 0 < Real.logb 2 (1 + sys.channelGain n * z₁.1 / (sys.noisePSD n * z₁.2)) :=
      Real.logb_pos one_lt_two (by
        linarith [div_pos (mul_pos (hwf.channelGain_pos n) hp₁) (mul_pos (hwf.noisePSD_pos n) hB₁)])
    have hrs_ne : sys.secrecyRate n z₁.1 z₁.2 ≠ sys.secrecyRate n z₂.1 z₂.2 := fun heq ↦ by
      apply hB_ne; simp only [secrecyRate_def, transmissionRate_def] at heq
      rw [← hlog_eq] at heq; exact mul_right_cancel₀ hlog_pos.ne' (by linarith)
    exact (hf_sc.2 hs₁ hs₂ hrs_ne ha hb hab).trans_le (hf_mono.monotoneOn hrs_comb_mem hs_mid
      ((sys.concaveOn_secrecyRate hwf n).2 ⟨hp₁.le, hB₁⟩ ⟨hp₂.le, hB₂⟩ ha.le hb.le hab))
  · set c := sys.channelGain n / sys.noisePSD n
    have hc : 0 < c := div_pos (hwf.channelGain_pos n) (hwf.noisePSD_pos n)
    have hcone : ∀ {z : ℝ × ℝ}, 0 < z.1 → 0 < z.2 →
        z ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} := fun {z} hp hB ↦
      ⟨hB, by simp only [mem_Ici, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hB.le) hp.le⟩
    have hpersp_lt := TauCeti.strictConvex_realPerspective_of_ne
      (neg_strictConvexOn_iff.mpr (strictConcaveOn_logb_one_add_mul hc))
      (hcone hp₁ hB₁) (hcone hp₂ hB₂) hray ha hb hab
    have hpersp_eq : ∀ {z : ℝ × ℝ}, 0 < z.2 →
        TauCeti.realPerspective (-fun x : ℝ ↦ Real.logb 2 (1 + c * x)) z =
          -sys.transmissionRate n z.1 z.2 := fun {z} hB ↦ by
      rw [TauCeti.realPerspective_of_pos _ hB]
      simp only [Pi.neg_apply, c, transmissionRate_def, smul_eq_mul]
      rw [show (sys.channelGain n / sys.noisePSD n) * (z.2⁻¹ * z.1) =
        sys.channelGain n * z.1 / (sys.noisePSD n * z.2) by ring]; ring
    have hB_mid : 0 < (a • z₁ + b • z₂).2 := by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact add_pos (mul_pos ha hB₁) (mul_pos hb hB₂)
    rw [hpersp_eq hB_mid, hpersp_eq hB₁, hpersp_eq hB₂, mul_neg, mul_neg] at hpersp_lt
    have hrs_strict : a • sys.secrecyRate n z₁.1 z₁.2 + b • sys.secrecyRate n z₂.1 z₂.2 <
        sys.secrecyRate n (a • z₁ + b • z₂).1 (a • z₁ + b • z₂).2 := by
      simp only [secrecyRate_def, smul_eq_mul]
      linarith [show a * sys.eavesdropRate n + b * sys.eavesdropRate n = sys.eavesdropRate n by
        linear_combination sys.eavesdropRate n * hab]
    exact (hf_sc.concaveOn.2 hs₁ hs₂ ha.le hb.le hab).trans_lt
      (hf_mono hrs_comb_mem hs_mid hrs_strict)

/-- Joint strict concavity of $(p_n, B_n) \mapsto f_n(r_{n,\mathrm{s}}(p_n, B_n))$. -/
theorem strictConcaveOn_utility_secrecyRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) (n : Fin N)
    (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (hcont0 : ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0) :
    StrictConcaveOn ℝ {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2}
      (fun z : ℝ × ℝ ↦ sys.utilityFun n (sys.secrecyRate n z.1 z.2)) := by
  let D : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ 0 ≤ sys.secrecyRate n z.1 z.2}
  have hD_conv : Convex ℝ D := fun z₁ ⟨hp₁, hB₁, hrs₁⟩ z₂ ⟨hp₂, hB₂, hrs₂⟩ a b ha hb hab ↦ by
    have hpos_comb : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := fun {u v} hu hv ↦
      (eq_or_lt_of_le ha).elim (fun h ↦ by simpa [← h, show b = 1 by linarith] using hv) fun h ↦
        add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
    have hineq := (sys.concaveOn_secrecyRate hwf n).2 ⟨hp₁.le, hB₁⟩ ⟨hp₂.le, hB₂⟩ ha hb hab
    simp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hineq ⊢
    exact ⟨hpos_comb hp₁ hp₂, hpos_comb hB₁ hB₂,
      (add_nonneg (mul_nonneg ha hrs₁) (mul_nonneg hb hrs₂)).trans hineq⟩
  have hf_cont := sys.continuousOn_utilityFun_Ici hcond2 n hcont0
  have hanti : StrictAntiOn (deriv (sys.utilityFun n)) (interior (Ici 0)) := by
    simpa only [interior_Ici] using hcond2.strictAntiOn_deriv_Ioi hstrict
  have hf_mono := strictMonoOn_of_deriv_pos (convex_Ici 0) hf_cont
    (by rw [interior_Ici]; exact fun x hx ↦ hcond2.deriv_pos n x hx)
  exact ⟨hD_conv, fun z₁ hz₁ z₂ hz₂ hne a b ha hb hab ↦
    sys.strictConcave_utility_secrecyRate_step hwf n
      (hanti.strictConcaveOn_of_deriv (convex_Ici 0) hf_cont) hf_mono
      hz₁.1 hz₁.2.1 hz₁.2.2 hz₂.1 hz₂.2.1 hz₂.2.2 hne ha hb hab
      (hD_conv hz₁ hz₂ ha.le hb.le hab).2.2⟩

/-- Strict joint concavity of `sys.objP3 β ν` on `sys.feasibleSetP1`. -/
theorem strictConcaveOn_objP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    (β : Fin N → ℝ) {ν : Fin N → ℝ} (hν : ∀ n, 0 < ν n) :
    StrictConcaveOn ℝ sys.feasibleSetP1
      (fun x : (Fin N → ℝ) × (Fin N → ℝ) ↦ sys.objP3 β ν x.1 x.2) := by
  refine ⟨sys.convex_feasibleSetP1 hwf, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hterm_lt : ∀ {n : Fin N}, (x₁.1 n, x₁.2 n) ≠ (x₂.1 n, x₂.2 n) →
      a * sys.parametricTermP3 n (β n) (ν n) (x₁.1 n) (x₁.2 n) +
          b * sys.parametricTermP3 n (β n) (ν n) (x₂.1 n) (x₂.2 n) <
        sys.parametricTermP3 n (β n) (ν n) ((a • x₁ + b • x₂).1 n)
          ((a • x₁ + b • x₂).2 n) := fun {n} hn ↦ by
    have hp₁ := sys.power_pos_of_rate_ge_minRate hcond1 n (hx₁.1 n) (hx₁.2.2.2 n)
    have hp₂ := sys.power_pos_of_rate_ge_minRate hcond1 n (hx₂.1 n) (hx₂.2.2.2 n)
    have hfu_lt : a * sys.utilityFun n (sys.secrecyRate n (x₁.1 n) (x₁.2 n)) +
          b * sys.utilityFun n (sys.secrecyRate n (x₂.1 n) (x₂.2 n)) <
        sys.utilityFun n (sys.secrecyRate n (a * x₁.1 n + b * x₂.1 n)
          (a * x₁.2 n + b * x₂.2 n)) := by
      rcases hbdry n with hlt | hcont0
      · have h1 : 0 < sys.secrecyRate n (x₁.1 n) (x₁.2 n) := by
          rw [secrecyRate_def]; linarith [hx₁.2.2.2 n]
        have h2 : 0 < sys.secrecyRate n (x₂.1 n) (x₂.2 n) := by
          rw [secrecyRate_def]; linarith [hx₂.2.2.2 n]
        have hmid_pos := (sys.convex_posSecrecyDomain hwf n
          (x := (x₁.1 n, x₁.2 n)) ⟨hx₁.1 n, hx₁.2.1 n, h1⟩
          (y := (x₂.1 n, x₂.2 n)) ⟨hx₂.1 n, hx₂.2.1 n, h2⟩ ha.le hb.le hab).2.2
        simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
          sys.strictConcave_utility_secrecyRate_step hwf n (hstrict n) (hcond2.strictMonoOn_Ioi n)
            (z₁ := (x₁.1 n, x₁.2 n)) (z₂ := (x₂.1 n, x₂.2 n))
            hp₁ (hx₁.2.1 n) h1 hp₂ (hx₂.2.1 n) h2 hn ha hb hab hmid_pos
      · simpa only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
          (sys.strictConcaveOn_utility_secrecyRate hwf hcond2 n (hstrict n) hcont0).2
            (x := (x₁.1 n, x₁.2 n))
            ⟨hp₁, hx₁.2.1 n, (sys.secrecyRate_nonneg_of_condition1 hcond1 n (hx₁.2.2.2 n)).2⟩
            (y := (x₂.1 n, x₂.2 n))
            ⟨hp₂, hx₂.2.1 n, (sys.secrecyRate_nonneg_of_condition1 hcond1 n (hx₂.2.2.2 n)).2⟩
            hn ha hb hab
    have hmul := mul_lt_mul_of_pos_left hfu_lt (mul_pos (hν n) (hwf.priorityWeight_pos n))
    simp only [parametricTermP3_def, weightedUtility_def, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [show a * (ν n * (β n * (x₁.1 n + sys.circuitPower n))) +
        b * (ν n * (β n * (x₂.1 n + sys.circuitPower n))) =
        ν n * (β n * (a * x₁.1 n + b * x₂.1 n + sys.circuitPower n)) by
      linear_combination ν n * β n * sys.circuitPower n * hab]
  have hterm_le : ∀ n : Fin N,
      a * sys.parametricTermP3 n (β n) (ν n) (x₁.1 n) (x₁.2 n) +
          b * sys.parametricTermP3 n (β n) (ν n) (x₂.1 n) (x₂.2 n) ≤
        sys.parametricTermP3 n (β n) (ν n) ((a • x₁ + b • x₂).1 n)
          ((a • x₁ + b • x₂).2 n) := fun n ↦ by
    by_cases heq : (x₁.1 n, x₁.2 n) = (x₂.1 n, x₂.2 n)
    · obtain ⟨hp, hB⟩ := Prod.mk.inj heq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ← hp, ← hB,
        show a * x₁.1 n + b * x₁.1 n = x₁.1 n by linear_combination x₁.1 n * hab,
        show a * x₁.2 n + b * x₁.2 n = x₁.2 n by linear_combination x₁.2 n * hab]
      exact (by linear_combination sys.parametricTermP3 n (β n) (ν n) (x₁.1 n) (x₁.2 n) * hab :
        _ = _).le
    · exact (hterm_lt heq).le
  obtain ⟨n₀, hn₀⟩ : ∃ n : Fin N, (x₁.1 n, x₁.2 n) ≠ (x₂.1 n, x₂.2 n) := by
    by_contra hall; push Not at hall
    exact hne (Prod.ext (funext fun n ↦ congrArg Prod.fst (hall n))
      (funext fun n ↦ congrArg Prod.snd (hall n)))
  change a * sys.objP3 β ν x₁.1 x₁.2 + b * sys.objP3 β ν x₂.1 x₂.2 <
    sys.objP3 β ν (a • x₁ + b • x₂).1 (a • x₁ + b • x₂).2
  simp only [objP3_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun n _ ↦ hterm_le n) ⟨n₀, Finset.mem_univ n₀, hterm_lt hn₀⟩

theorem isGlobalOptP3_unique (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    {β ν p₁ B₁ p₂ B₂ : Fin N → ℝ} (hν : ∀ n, 0 < ν n)
    (hopt₁ : sys.IsGlobalOptP3 β ν p₁ B₁) (hopt₂ : sys.IsGlobalOptP3 β ν p₂ B₂) :
    p₁ = p₂ ∧ B₁ = B₂ := by
  by_contra hne
  have hsc := sys.strictConcaveOn_objP3 hwf hcond1 hcond2 hstrict hbdry β hν
  have hmid_feas := hsc.1 (x := (p₁, B₁)) hopt₁.1 (y := (p₂, B₂)) hopt₂.1
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid_gt := hsc.2 (x := (p₁, B₁)) hopt₁.1 (y := (p₂, B₂)) hopt₂.1
    (fun h ↦ hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid_gt
  linarith [le_antisymm (hopt₂.2 p₁ B₁ hopt₁.1) (hopt₁.2 p₂ B₂ hopt₂.1), hopt₁.2 _ _ hmid_feas]

theorem eq_optP3_of_isGlobalOptP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    {β ν p B : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {lam : ℝ}
    (hlam : 0 < lam) (hsum : sys.totalBandwidthFn β ν lam = sys.bTotal)
    (hopt : sys.IsGlobalOptP3 β ν p B) :
    p = sys.optPowerP3 β ν lam ∧ B = sys.optBandwidthP3 β ν lam :=
  sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν hopt
    (sys.theorem2_isGlobalOptP3 hwf hcond1 hcond2 htend0 hbdry hβ hν hlam hsum)

/-- Exact characterization of global optimality for Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$. -/
theorem isGlobalOptP3_iff_eq_optP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    {β ν p B : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {lam : ℝ}
    (hlam : 0 < lam) (hsum : sys.totalBandwidthFn β ν lam = sys.bTotal) :
    sys.IsGlobalOptP3 β ν p B ↔ p = sys.optPowerP3 β ν lam ∧ B = sys.optBandwidthP3 β ν lam :=
  ⟨sys.eq_optP3_of_isGlobalOptP3 hwf hcond1 hcond2 hstrict htend0 hbdry hβ hν hlam hsum,
    fun ⟨hp, hB⟩ ↦ hp ▸ hB ▸
      sys.theorem2_isGlobalOptP3 hwf hcond1 hcond2 htend0 hbdry hβ hν hlam hsum⟩

/-! ### 4. Repaired Lemma B.1 and Appendix B.2 Doubling + Bisection Search -/

theorem antitoneOn_gammaRate_Ici (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hβ : 0 < β n) (hν : 0 < ν n) : AntitoneOn (sys.gammaRate β ν n) (Ici 0) :=
  fun x hx y hy hxy ↦ by
  have hψ_le := (sys.strictMonoOn_psiSNR_Ici hwf n hβ hν).monotoneOn hx hy hxy
  have harg_le : sys.gammaArg β ν n x ≤ sys.gammaArg β ν n y := by
    have hσ := hwf.noisePSD_pos n; have hc := hwf.priorityWeight_pos n
    have hg := hwf.channelGain_pos n; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have : 0 < β n * sys.noisePSD n * Real.log 2 := by positivity
    simp only [gammaArg_def]; exact div_le_div_of_nonneg_right (by nlinarith) (mul_pos hc hg).le
  simp only [gammaRate_def]; linarith [sys.antitoneOn_marginalUtilityInv hcond2 htend0
    (sys.gammaArg_pos hwf n hβ hν hx) (sys.gammaArg_pos hwf n hβ hν hy) harg_le]

theorem antitoneOn_gammaRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hβ : 0 < β n) (hν : 0 < ν n) : AntitoneOn (sys.gammaRate β ν n) (Ioi 0) :=
  (sys.antitoneOn_gammaRate_Ici hwf hcond2 n htend0 hβ hν).mono Ioi_subset_Ici_self

theorem continuousOn_gammaRate (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hβ : 0 < β n) (hν : 0 < ν n) : ContinuousOn (sys.gammaRate β ν n) (Ici 0) :=
  continuousOn_const.add ((sys.continuousOn_marginalUtilityInv hcond2 hstrict htend0).comp
    (((continuousOn_const.mul (continuousOn_const.add (sys.continuousOn_psiSNR hwf n hβ hν))).mul
      continuousOn_const).div_const _) (fun _ hlam ↦ sys.gammaArg_pos hwf n hβ hν hlam))

theorem strictAntiOn_bandwidthFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) (hβ : 0 < β n) (hν : 0 < ν n) :
    StrictAntiOn (sys.bandwidthFn β ν n) (Ioi 0) := fun x hx y hy hxy ↦ by
  have hnum_anti := max_le_max
    (sys.antitoneOn_gammaRate hwf hcond2 n htend0 hβ hν hx hy hxy.le) (le_refl (sys.minRate n))
  have hden_x := sys.logb_one_add_psiSNR_pos hwf n hβ hν hx
  have hden_lt : Real.logb 2 (1 + sys.psiSNR β ν n x) < Real.logb 2 (1 + sys.psiSNR β ν n y) :=
    Real.logb_lt_logb one_lt_two (by linarith [sys.psiSNR_pos hwf n hβ hν hx])
      (by linarith [sys.strictMonoOn_psiSNR hwf n hβ hν hx hy hxy])
  exact (div_lt_div_of_pos_left (lt_of_lt_of_le (hcond1 n).2.1 (le_max_right _ _))
    hden_x hden_lt).trans_le (div_le_div_of_nonneg_right hnum_anti hden_x.le)

/-- Result ① of Lemma B.1: strict antitonicity of $\Psi(\lambda)$ on $(0, \infty)$. -/
theorem strictAntiOn_totalBandwidthFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    StrictAntiOn (sys.totalBandwidthFn β ν) (Ioi 0) := fun _ hx _ hy hxy ↦
  Finset.sum_lt_sum
    (fun n _ ↦ (sys.strictAntiOn_bandwidthFn hwf hcond1 hcond2 n (htend0 n) (hβ n) (hν n)
      hx hy hxy).le)
    ⟨⟨0, hN⟩, Finset.mem_univ _, sys.strictAntiOn_bandwidthFn hwf hcond1 hcond2 ⟨0, hN⟩
      (htend0 ⟨0, hN⟩) (hβ ⟨0, hN⟩) (hν ⟨0, hN⟩) hx hy hxy⟩

theorem continuousOn_bandwidthFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (hstrict : StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) (hβ : 0 < β n) (hν : 0 < ν n) :
    ContinuousOn (sys.bandwidthFn β ν n) (Ioi 0) :=
  (((sys.continuousOn_gammaRate hwf hcond2 n hstrict htend0 hβ hν).mono Ioi_subset_Ici_self).sup
    continuousOn_const).div
    ((ContinuousOn.log (continuousOn_const.add
      ((sys.continuousOn_psiSNR hwf n hβ hν).mono Ioi_subset_Ici_self)) fun _ hlam ↦ by
      dsimp only [Pi.add_apply]; linarith [sys.psiSNR_pos hwf n hβ hν hlam]).div_const _)
    fun _ hlam ↦ (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam).ne'

theorem continuousOn_totalBandwidthFn (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    ContinuousOn (sys.totalBandwidthFn β ν) (Ioi 0) :=
  continuousOn_finsetSum Finset.univ fun n _ ↦
    sys.continuousOn_bandwidthFn hwf hcond2 n (hstrict n) (htend0 n) (hβ n) (hν n)

theorem bandwidthFn_ge_minRate_div (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    sys.minRate n / Real.logb 2 (1 + sys.psiSNR β ν n lam) ≤ sys.bandwidthFn β ν n lam :=
  div_le_div_of_nonneg_right (le_max_right _ _) (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam).le

theorem bandwidthFn_nonneg (sys : FDMANetwork N) (hwf : sys.IsWellFormed) (hcond1 : sys.Condition1)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ sys.bandwidthFn β ν n lam :=
  (div_nonneg (hcond1 n).2.1.le (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam).le).trans
    (sys.bandwidthFn_ge_minRate_div hwf n hβ hν hlam)

theorem bandwidthFn_le_zero_bound (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond2 : sys.Condition2) {β ν : Fin N → ℝ} (n : Fin N)
    (htend0 : Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) (hβ : 0 < β n) (hν : 0 < ν n)
    {lam : ℝ} (hlam : 0 < lam) :
    sys.bandwidthFn β ν n lam ≤
      max (sys.gammaRate β ν n 0) (sys.minRate n) / Real.logb 2 (1 + sys.psiSNR β ν n lam) :=
  div_le_div_of_nonneg_right
    (max_le_max (sys.antitoneOn_gammaRate_Ici hwf hcond2 n htend0 hβ hν le_rfl hlam.le hlam.le)
      (le_refl (sys.minRate n))) (sys.logb_one_add_psiSNR_pos hwf n hβ hν hlam).le

/-- Result ② of Lemma B.1: $\lim_{\lambda \to 0^+} \Psi(\lambda) = \infty$. -/
theorem tendsto_totalBandwidthFn_zero_right (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hN : 0 < N) {β ν : Fin N → ℝ}
    (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    Tendsto (sys.totalBandwidthFn β ν) (𝓝[Ioi 0] 0) atTop := by
  let n0 : Fin N := ⟨0, hN⟩; have hrmin_pos : 0 < sys.minRate n0 := (hcond1 n0).2.1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [tendsto_atTop]; intro M
  set K := max M 1; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  set eps := Real.exp (sys.minRate n0 * Real.log 2 / K) - 1
  have heps_pos : 0 < eps := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  filter_upwards [(sys.tendsto_psiSNR_zero_right hwf n0 (hβ n0) (hν n0)) (Iio_mem_nhds heps_pos),
    self_mem_nhdsWithin] with lam hψ_lt hlam_pos
  have hlog_lt : Real.logb 2 (1 + sys.psiSNR β ν n0 lam) < sys.minRate n0 / K := by
    have h1 := Real.log_lt_log (by linarith [sys.psiSNR_pos hwf n0 (hβ n0) (hν n0) hlam_pos])
      (show 1 + sys.psiSNR β ν n0 lam < Real.exp (sys.minRate n0 * Real.log 2 / K) by
        change sys.psiSNR β ν n0 lam < eps at hψ_lt; dsimp [eps] at hψ_lt; linarith)
    rw [Real.log_exp] at h1; rw [Real.logb, div_lt_iff₀ hlog2_pos]; exact h1.trans_eq (by ring)
  have hdiv_gt : K < sys.minRate n0 / Real.logb 2 (1 + sys.psiSNR β ν n0 lam) := by
    rw [lt_div_iff₀ (sys.logb_one_add_psiSNR_pos hwf n0 (hβ n0) (hν n0) hlam_pos)]
    simpa [mul_div_cancel₀ _ hK_pos.ne'] using mul_lt_mul_of_pos_left hlog_lt hK_pos
  have hBn0_gt := hdiv_gt.trans_le (sys.bandwidthFn_ge_minRate_div hwf n0 (hβ n0) (hν n0) hlam_pos)
  have hsum_ge := Finset.single_le_sum
    (fun n _ ↦ sys.bandwidthFn_nonneg hwf hcond1 n (hβ n) (hν n) hlam_pos) (Finset.mem_univ n0)
  change sys.bandwidthFn β ν n0 lam ≤ sys.totalBandwidthFn β ν lam at hsum_ge
  linarith [le_max_left M 1]

theorem exists_totalBandwidthFn_gt (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hN : 0 < N) {β ν : Fin N → ℝ}
    (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) (M : ℝ) :
    ∃ lam_low > 0, M < sys.totalBandwidthFn β ν lam_low :=
  ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).and
    ((sys.tendsto_totalBandwidthFn_zero_right hwf hcond1 hN hβ hν).eventually
      (eventually_gt_atTop M))).exists

/-- Result ③ of Lemma B.1: $\lim_{\lambda \to \infty} \Psi(\lambda) = 0$. -/
theorem tendsto_totalBandwidthFn_atTop (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    Tendsto (sys.totalBandwidthFn β ν) atTop (𝓝 0) := by
  have huser : ∀ n : Fin N, Tendsto (sys.bandwidthFn β ν n) atTop (𝓝 0) := fun n ↦ by
    have hlog_atTop : Tendsto (fun lam : ℝ ↦ Real.logb 2 (1 + sys.psiSNR β ν n lam))
        atTop atTop := by
      have h1 := Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_left atTop 1 (sys.tendsto_psiSNR_atTop hwf n (hβ n) (hν n)))
      simpa only [Real.logb, Function.comp_def] using h1.atTop_div_const (Real.log_pos one_lt_two)
    have hupper : Tendsto (fun lam : ℝ ↦
        max (sys.gammaRate β ν n 0) (sys.minRate n) / Real.logb 2 (1 + sys.psiSNR β ν n lam))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hlog_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact sys.bandwidthFn_nonneg hwf hcond1 n (hβ n) (hν n) hlam
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact sys.bandwidthFn_le_zero_bound hwf hcond2 n (htend0 n) (hβ n) (hν n) hlam
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin N)) fun n _ ↦ huser n
  rw [Finset.sum_const_zero] at hsum; exact hsum

theorem exists_totalBandwidthFn_lt (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {M : ℝ} (hM : 0 < M) :
    ∃ lam_high > 0, sys.totalBandwidthFn β ν lam_high < M :=
  ((eventually_gt_atTop (0 : ℝ)).and
    ((sys.tendsto_totalBandwidthFn_atTop hwf hcond1 hcond2 htend0 hβ hν).eventually
      (Iio_mem_nhds hM))).exists

/-- Repaired Lemma B.1, part 1: unique positive root $\lambda^{\#}$ of Eq. (26). -/
theorem existsUnique_lambdaSharp (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    ∃! lam : ℝ, 0 < lam ∧ sys.totalBandwidthFn β ν lam = sys.bTotal := by
  obtain ⟨a, ha_pos, ha_gt⟩ := sys.exists_totalBandwidthFn_gt hwf hcond1 hN hβ hν sys.bTotal
  obtain ⟨b, hb_pos, hb_lt⟩ :=
    sys.exists_totalBandwidthFn_lt hwf hcond1 hcond2 htend0 hβ hν hwf.bTotal_pos
  have hanti := sys.strictAntiOn_totalBandwidthFn hwf hcond1 hcond2 hN htend0 hβ hν
  have hab : a < b := by
    by_contra hba; push Not at hba; linarith [hanti.antitoneOn hb_pos ha_pos hba]
  have hsub : Icc a b ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le ha_pos hx.1
  have hcont := (sys.continuousOn_totalBandwidthFn hwf hcond2 hstrict htend0 hβ hν).mono hsub
  obtain ⟨lam0, hlam0_mem, hlam0_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  exact ⟨lam0, ⟨lt_of_lt_of_le ha_pos hlam0_mem.1, hlam0_eq⟩, fun _ ⟨hpos, heq⟩ ↦
    hanti.injOn hpos (lt_of_lt_of_le ha_pos hlam0_mem.1) (heq.trans hlam0_eq.symm)⟩

/-- Repaired Lemma B.1, part 2: unique global maximizer of $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$. -/
theorem existsUnique_isGlobalOptP3 (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    (hstrict : ∀ n : Fin N, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n))
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    (hbdry : ∀ n : Fin N,
      sys.eavesdropRate n < sys.minRate n ∨ ContinuousWithinAt (sys.utilityFun n) (Ioi 0) 0)
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) :
    ∃! z : (Fin N → ℝ) × (Fin N → ℝ), sys.IsGlobalOptP3 β ν z.1 z.2 := by
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, _⟩ :=
    sys.existsUnique_lambdaSharp hwf hcond1 hcond2 hN hstrict htend0 hβ hν
  refine ⟨(sys.optPowerP3 β ν lam, sys.optBandwidthP3 β ν lam),
    sys.theorem2_isGlobalOptP3 hwf hcond1 hcond2 htend0 hbdry hβ hν hlam_pos hlam_eq, fun z hz ↦ ?_⟩
  obtain ⟨hp, hB⟩ :=
    sys.eq_optP3_of_isGlobalOptP3 hwf hcond1 hcond2 hstrict htend0 hbdry hβ hν hlam_pos hlam_eq hz
  exact Prod.ext hp hB

/-- Appendix B.2 doubling search termination. -/
theorem exists_doubling_upper_bound (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ i : ℕ, sys.totalBandwidthFn β ν ((2 : ℝ) ^ i * Λ) ≤ sys.bTotal := by
  obtain ⟨i, hi⟩ := (((sys.tendsto_totalBandwidthFn_atTop hwf hcond1 hcond2 htend0 hβ hν).comp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hΛ)).eventually
    (Iio_mem_nhds hwf.bTotal_pos)).exists
  exact ⟨i, le_of_lt hi⟩

/-- One step of the Appendix B.2 bisection search on bracket $[a, b]$. -/
def bisectionStep (sys : FDMANetwork N) (β ν : Fin N → ℝ) (a b : ℝ) : ℝ × ℝ :=
  let c := (a + b) / 2
  if sys.bTotal < sys.totalBandwidthFn β ν c then (c, b) else (a, c)
theorem bisectionStep_def (sys : FDMANetwork N) (β ν : Fin N → ℝ) (a b : ℝ) :
    sys.bisectionStep β ν a b =
      let c := (a + b) / 2
      if sys.bTotal < sys.totalBandwidthFn β ν c then (c, b) else (a, c) := rfl

/-- Appendix B.2 bisection bracket invariant preserving $\lambda^{\#} \in [a, b]$. -/
theorem bisectionStep_invariant (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    (hcond1 : sys.Condition1) (hcond2 : sys.Condition2) (hN : 0 < N)
    (htend0 : ∀ n : Fin N, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0))
    {β ν : Fin N → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n) {a b lam_star : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ha_ge : sys.bTotal ≤ sys.totalBandwidthFn β ν a)
    (hb_le : sys.totalBandwidthFn β ν b ≤ sys.bTotal) (hlam_star_pos : 0 < lam_star)
    (hlam_star_eq : sys.totalBandwidthFn β ν lam_star = sys.bTotal) :
    let p := sys.bisectionStep β ν a b
    0 < p.1 ∧ p.1 ≤ lam_star ∧ lam_star ≤ p.2 ∧ sys.bTotal ≤ sys.totalBandwidthFn β ν p.1 ∧
      sys.totalBandwidthFn β ν p.2 ≤ sys.bTotal ∧ p.2 - p.1 = (b - a) / 2 := by
  dsimp only [bisectionStep]; set c := (a + b) / 2
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab; have hc_pos : 0 < c := by dsimp [c]; linarith
  have hanti := sys.strictAntiOn_totalBandwidthFn hwf hcond1 hcond2 hN htend0 hβ hν
  have hle_of_le : ∀ {x y : ℝ}, 0 < x → 0 < y →
      sys.totalBandwidthFn β ν y ≤ sys.totalBandwidthFn β ν x → x ≤ y := fun hx hy hle ↦ by
    by_contra hgt; push Not at hgt; linarith [hanti hy hx hgt]
  have hlam_le_b := hle_of_le hlam_star_pos hb_pos (hlam_star_eq ▸ hb_le)
  have ha_le_lam := hle_of_le ha hlam_star_pos (hlam_star_eq ▸ ha_ge)
  split_ifs with hgt
  · exact ⟨hc_pos, hle_of_le hc_pos hlam_star_pos (hlam_star_eq ▸ hgt.le), hlam_le_b,
      hgt.le, hb_le, by dsimp [c]; ring⟩
  · push Not at hgt
    exact ⟨ha, ha_le_lam, hle_of_le hlam_star_pos hc_pos (hlam_star_eq ▸ hgt),
      ha_ge, hgt, by dsimp [c]; ring⟩

end FDMANetwork

/-! ### 5. Counterexamples to Unamended Theorem 2 and Lemma B.1 (`README.md#formalization-notes`) -/

private lemma one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1)
  rw [one_div, Real.log_inv] at h; linarith

private lemma exists_lam_psiSNR_eq {N : ℕ} (sys : FDMANetwork N) (hwf : sys.IsWellFormed)
    {β ν : Fin N → ℝ} (n : Fin N) (hβ : 0 < β n) (hν : 0 < ν n) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ lam > 0, sys.psiSNR β ν n lam = ϑ := by
  have hg := hwf.channelGain_pos n; have hσ := hwf.noisePSD_pos n
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two; have h1ϑ : 0 < 1 + ϑ := by linarith
  have hpos_term := logb_two_one_add_sub_div_pos hϑ
  set lam := ((Real.logb 2 (1 + ϑ) - ϑ / ((1 + ϑ) * Real.log 2)) * ν n) /
    (sys.channelGain n / (sys.noisePSD n * (1 + ϑ) * Real.log 2)) * β n
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  exact ⟨lam, hlam_pos, ((sys.vartheta_eq_psiSNR_iff hwf n hβ hν hϑ hlam_pos).mp
    (by dsimp [lam]; field_simp [hβ.ne'])).symm⟩

private lemma linear_counterexample_pointwise {Btot p B : ℝ} (hp : 0 ≤ p) (hB : 0 < B)
    (hB_le : B ≤ Btot) :
    B * Real.logb 2 (1 + p / B) - p / (2 * Real.log 2) ≤ Btot - Btot / (2 * Real.log 2) ∧
      (B * Real.logb 2 (1 + p / B) - p / (2 * Real.log 2) = Btot - Btot / (2 * Real.log 2) →
        p = Btot ∧ B = Btot) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set t := (1 + p / B) / 2; have ht_pos : 0 < t := by dsimp [t]; positivity
  have hdiff_id : B * Real.logb 2 (1 + p / B) - p / (2 * Real.log 2) =
      B * (1 - 1 / (2 * Real.log 2)) + (B / Real.log 2) * (Real.log t - (t - 1)) := by
    rw [Real.logb, show 1 + p / B = 2 * t by dsimp [t]; ring, Real.log_mul two_ne_zero ht_pos.ne']
    dsimp [t]; field_simp [hlog2.ne', hB.ne']; ring
  have hcoeff_pos : 0 < 1 - 1 / (2 * Real.log 2) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith [one_half_lt_log_two]
  have hterm2_nonpos := mul_nonpos_of_nonneg_of_nonpos (div_pos hB hlog2).le
    (sub_nonpos.mpr (Real.log_le_sub_one_of_pos ht_pos))
  have htarget : Btot * (1 - 1 / (2 * Real.log 2)) = Btot - Btot / (2 * Real.log 2) := by
    field_simp [hlog2.ne']
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hB_le hcoeff_pos.le], fun heq ↦ ?_⟩
  have hB_eq : B = Btot := by
    by_contra hne; linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne hB_le hne) hcoeff_pos]
  have hlog_eq : Real.log t = t - 1 := by
    have h0 : (B / Real.log 2) * (Real.log t - (t - 1)) = 0 := by
      linarith [show B * (1 - 1 / (2 * Real.log 2)) = Btot - Btot / (2 * Real.log 2) by
        rw [hB_eq, htarget]]
    linarith [(mul_eq_zero.mp h0).resolve_left (div_pos hB hlog2).ne']
  have ht1 : t = 1 := by by_contra hne; exact (Real.log_lt_sub_one_of_pos ht_pos hne).ne hlog_eq
  exact ⟨by dsimp [t] at ht1; rw [hB_eq] at ht1; field_simp [(hB_eq ▸ hB).ne'] at ht1; linarith,
    hB_eq⟩

/-- Counterexample showing that without $\lim_{x \to \infty} f_n'(x) = 0$, strict concavity plus
Conditions 1 and 2 are insufficient for Lemma B.1 and Theorem 2. -/
theorem exists_counterexample_lemmaB1_without_deriv_tendsto_zero :
    ∃ (sys : FDMANetwork 1) (β ν : Fin 1 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      (∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 1, Continuous (sys.utilityFun n)) ∧
      (∀ n : Fin 1, 0 < β n) ∧ (∀ n : Fin 1, 0 < ν n) ∧
      ¬ AntitoneOn (sys.totalBandwidthFn β ν) (Ioi (0 : ℝ)) ∧
      (∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ lam₁ < lam₂ ∧
        sys.totalBandwidthFn β ν lam₁ = sys.bTotal ∧ sys.totalBandwidthFn β ν lam₂ = sys.bTotal ∧
        ¬ sys.IsGlobalOptP3 β ν (sys.optPowerP3 β ν lam₁) (sys.optBandwidthP3 β ν lam₁)) := by
  let L : ℝ := 4 - Real.exp (-2); let f : ℝ → ℝ := fun x ↦ L * x + 1 - Real.exp (-x)
  let sys : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ f }
  let β : Fin 1 → ℝ := fun _ ↦ 1 / Real.log 2; let ν : Fin 1 → ℝ := fun _ ↦ 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have he2_lt1 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he3_lt_he2 : Real.exp (-3) < Real.exp (-2) := Real.exp_lt_exp.mpr (by norm_num)
  have hwf : sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 := fun _ ↦ ⟨zero_le_one, one_pos, le_rfl⟩
  have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (L + Real.exp (-x)) x := fun x ↦ by
    simpa [f, sub_neg_eq_add, Function.comp_def] using
      (((hasDerivAt_id x).const_mul L).add_const (1 : ℝ)).fun_sub
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
  have hf_deriv : deriv f = fun x : ℝ ↦ L + Real.exp (-x) := funext fun x ↦ (hf_hasDeriv x).deriv
  have hf_hasDeriv2 : ∀ x : ℝ, HasDerivAt (deriv f) (-Real.exp (-x)) x := fun x ↦ by
    rw [hf_deriv]; simpa [Function.comp_def] using
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add L
  have hf_strictConcave : StrictConcaveOn ℝ (Ioi (0 : ℝ)) f := by
    refine ⟨convex_Ioi 0, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
    have hlt := strictConvexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) (fun h ↦ hne (by linarith))
      ha hb hab
    simp only [smul_eq_mul, show a * (-x) + b * (-y) = -(a * x + b * y) by ring] at hlt
    simp only [f, smul_eq_mul]
    linarith [show a * (L * x + 1) + b * (L * y + 1) = L * (a * x + b * y) + 1 by
      linear_combination hab]
  have hcond2 : sys.Condition2 :=
    { concaveOn_Ioi := fun _ ↦ hf_strictConcave.concaveOn
      differentiableOn_Ioi := fun _ x _ ↦ (hf_hasDeriv x).differentiableAt
      second_differentiableOn_Ioi := fun _ x _ ↦ (hf_hasDeriv2 x).differentiableAt
      deriv_pos := fun _ x _ ↦ by rw [hf_deriv]; linarith [Real.exp_pos (-x)]
      deriv2_nonpos := fun _ x _ ↦ by rw [(hf_hasDeriv2 x).deriv]; linarith [Real.exp_pos (-x)] }
  have hβ_pos : ∀ n : Fin 1, 0 < β n := fun _ ↦ div_pos one_pos hlog2
  have hν_pos : ∀ n : Fin 1, 0 < ν n := fun _ ↦ one_pos
  have hlog2_2 : Real.logb 2 (1 + 1 : ℝ) = 1 := by norm_num [Real.logb_self_eq_one one_lt_two]
  have hlog2_4 : Real.logb 2 (1 + 3 : ℝ) = 2 := by
    rw [show (1 + 3 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two one_lt_two.ne']
  set ϑm : ℝ := 3 - Real.exp (-2) + Real.exp (-3)
  obtain ⟨lam₁, hlam₁_pos, hpsi₁⟩ := exists_lam_psiSNR_eq sys hwf 0 (hβ_pos 0) (hν_pos 0) one_pos
  obtain ⟨lamM, hlamM_pos, hpsiM⟩ := exists_lam_psiSNR_eq sys hwf 0 (hβ_pos 0) (hν_pos 0)
    (show 0 < ϑm by linarith [Real.exp_pos (-3)])
  obtain ⟨lam₂, hlam₂_pos, hpsi₂⟩ := exists_lam_psiSNR_eq sys hwf 0 (hβ_pos 0) (hν_pos 0)
    (by norm_num : (0 : ℝ) < 3)
  have hlt_of_psi : ∀ {x y : ℝ}, 0 < x → 0 < y → sys.psiSNR β ν 0 x < sys.psiSNR β ν 0 y → x < y :=
    fun hx hy hlt ↦ by
      by_contra hge; push Not at hge
      linarith [(sys.strictMonoOn_psiSNR hwf 0 (hβ_pos 0) (hν_pos 0)).monotoneOn hy hx hge]
  have hlam₁_lt_M := hlt_of_psi hlam₁_pos hlamM_pos
    (by rw [hpsi₁, hpsiM]; linarith [Real.exp_pos (-3)])
  have hlam₁_lt_2 := hlt_of_psi hlam₁_pos hlam₂_pos (by rw [hpsi₁, hpsi₂]; norm_num)
  have hgammaArg_eq : ∀ lam : ℝ, sys.gammaArg β ν 0 lam = 1 + sys.psiSNR β ν 0 lam := fun lam ↦ by
    simp only [FDMANetwork.gammaArg_def, sys, β]; field_simp [hlog2.ne']
  have hpsi₁_total : sys.totalBandwidthFn β ν lam₁ = 1 := by
    have hinv₁ : sys.marginalUtilityInv 0 (sys.gammaArg β ν 0 lam₁) = 0 := by
      rw [hgammaArg_eq, hpsi₁]; refine sys.marginalUtilityInv_of_not_exists 0 fun ⟨ξ, _, hξ_eq⟩ ↦ ?_
      change deriv f ξ = 1 + 1 at hξ_eq; rw [hf_deriv] at hξ_eq; linarith [Real.exp_pos (-ξ)]
    simp only [FDMANetwork.totalBandwidthFn_def, Fin.sum_univ_one, FDMANetwork.bandwidthFn_def,
      FDMANetwork.gammaRate_def, hinv₁, hpsi₁, sys, zero_add, hlog2_2]; norm_num
  have hpsiM_total : 1 < sys.totalBandwidthFn β ν lamM := by
    have hinvM : sys.marginalUtilityInv 0 (sys.gammaArg β ν 0 lamM) = 3 := by
      rw [hgammaArg_eq, hpsiM]
      refine sys.marginalUtilityInv_eq_of_deriv_eq hcond2 hf_strictConcave (by norm_num) ?_
      change deriv f 3 = 1 + ϑm; rw [hf_deriv]; ring
    simp only [FDMANetwork.totalBandwidthFn_def, Fin.sum_univ_one, FDMANetwork.bandwidthFn_def,
      FDMANetwork.gammaRate_def, hinvM, hpsiM, sys, zero_add,
      max_eq_left (by norm_num : (1 : ℝ) ≤ 3)]
    have hlog_pos := Real.logb_pos one_lt_two (by linarith [Real.exp_pos (-3)] : 1 < 1 + ϑm)
    have hlog_lt2 : Real.logb 2 (1 + ϑm) < 2 :=
      (Real.logb_lt_logb one_lt_two (by linarith [Real.exp_pos (-3)])
        (show 1 + ϑm < 1 + 3 by linarith)).trans_eq hlog2_4
    exact (one_lt_div hlog_pos).mpr (hlog_lt2.trans (by norm_num))
  have hpsi₂_total : sys.totalBandwidthFn β ν lam₂ = 1 := by
    have hinv₂ : sys.marginalUtilityInv 0 (sys.gammaArg β ν 0 lam₂) = 2 := by
      rw [hgammaArg_eq, hpsi₂]
      refine sys.marginalUtilityInv_eq_of_deriv_eq hcond2 hf_strictConcave (by norm_num) ?_
      change deriv f 2 = 1 + 3; rw [hf_deriv]; ring
    simp only [FDMANetwork.totalBandwidthFn_def, Fin.sum_univ_one, FDMANetwork.bandwidthFn_def,
      FDMANetwork.gammaRate_def, hinv₂, hpsi₂, sys, zero_add, hlog2_4]; norm_num
  have hnot_opt : ¬ sys.IsGlobalOptP3 β ν (sys.optPowerP3 β ν lam₁)
      (sys.optBandwidthP3 β ν lam₁) := fun hopt ↦ by
    have hB0 : sys.optBandwidthP3 β ν lam₁ 0 = 1 := by
      simpa only [FDMANetwork.totalBandwidthFn_def, Fin.sum_univ_one,
        FDMANetwork.optBandwidthP3_def] using hpsi₁_total
    have hp0 : sys.optPowerP3 β ν lam₁ 0 = 1 := by
      simp only [FDMANetwork.optPowerP3_def, hB0, hpsi₁, sys]; norm_num
    have hle := hopt.2 (fun _ ↦ 3) (fun _ ↦ 1) ⟨fun _ ↦ by norm_num, fun _ ↦ one_pos, by simp [sys],
      fun _ ↦ by
        simp only [FDMANetwork.transmissionRate_def, sys, one_mul, div_one, hlog2_4]; norm_num⟩
    simp only [FDMANetwork.objP3_def, Fin.sum_univ_one, FDMANetwork.parametricTermP3_def,
      FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
      FDMANetwork.transmissionRate_def, hp0, hB0, sys, β, ν, one_mul, div_one, sub_zero,
      hlog2_2, hlog2_4] at hle
    have he1_gt2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_mul : Real.exp (-2) * Real.exp 1 = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    have hf_diff : 4 < f 2 - f 1 := by dsimp [f]; nlinarith [Real.exp_pos (-2), he1_gt2, hexp_mul]
    have hdiv_lt4 : 2 / Real.log 2 < 4 :=
      (div_lt_iff₀ hlog2).mpr (by linarith [one_half_lt_log_two])
    linarith [show 1 / Real.log 2 * (3 + 1) - 1 / Real.log 2 * (1 + 1) = 2 / Real.log 2 by ring]
  exact ⟨sys, β, ν, hwf, hcond1, hcond2, fun _ ↦ hf_strictConcave,
    fun _ ↦ by dsimp [sys, f]; fun_prop, hβ_pos, hν_pos,
    fun hanti ↦ by linarith [hanti hlam₁_pos hlamM_pos hlam₁_lt_M.le],
    ⟨lam₁, lam₂, hlam₁_pos, hlam₁_lt_2, hpsi₁_total, hpsi₂_total, hnot_opt⟩⟩

/-- Counterexample showing that strict concavity cannot be omitted in Theorem 2: on a 1-user
network with linear utility $f_0(x) = x$, Problem $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ admits a
unique global maximum that Eq. (24) fails to recover for any $\lambda > 0$. -/
theorem exists_counterexample_theorem2_linear_utility :
    ∃ (sys : FDMANetwork 1) (β ν pOpt BOpt : Fin 1 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧
      (∀ n : Fin 1, Continuous (sys.utilityFun n)) ∧
      (∀ n : Fin 1, 0 < β n) ∧ (∀ n : Fin 1, 0 < ν n) ∧
      (∀ p B : Fin 1 → ℝ, sys.IsGlobalOptP3 β ν p B ↔ p = pOpt ∧ B = BOpt) ∧
      (∀ lam > 0, (sys.optPowerP3 β ν lam, sys.optBandwidthP3 β ν lam) ≠ (pOpt, BOpt)) := by
  let sys₀ : FDMANetwork 1 :=
    { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ id }
  let ξ₀ : ℝ := sys₀.marginalUtilityInv 0 1; let Btot : ℝ := max (ξ₀ + 1) 2
  have hBtot_ge2 : 2 ≤ Btot := le_max_right _ _
  have hBtot_gt_ξ₀ : ξ₀ < Btot := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let sys : FDMANetwork 1 := { sys₀ with bTotal := Btot }
  let β : Fin 1 → ℝ := fun _ ↦ 1 / (2 * Real.log 2); let ν : Fin 1 → ℝ := fun _ ↦ 1
  let pOpt : Fin 1 → ℝ := fun _ ↦ Btot; let BOpt : Fin 1 → ℝ := fun _ ↦ Btot
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hwf : sys.IsWellFormed :=
    ⟨by linarith, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 := fun _ ↦ ⟨zero_le_one, one_pos, le_rfl⟩
  have hderiv_id : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun x ↦ (hasDerivAt_id x).deriv
  have hcond2 : sys.Condition2 :=
    { concaveOn_Ioi := fun _ ↦ concaveOn_id (convex_Ioi 0)
      differentiableOn_Ioi := fun _ _ _ ↦ differentiableAt_id
      second_differentiableOn_Ioi := fun _ _ _ ↦ by rw [hderiv_id]; exact differentiableAt_const 1
      deriv_pos := fun _ _ _ ↦ by rw [hderiv_id]; exact one_pos
      deriv2_nonpos := fun _ _ _ ↦ by rw [hderiv_id, deriv_const] }
  have hβ_pos : ∀ n : Fin 1, 0 < β n := fun _ ↦ div_pos one_pos (by positivity)
  have hν_pos : ∀ n : Fin 1, 0 < ν n := fun _ ↦ one_pos
  have hlog2_2 : Real.logb 2 (1 + 1 : ℝ) = 1 := by norm_num [Real.logb_self_eq_one one_lt_two]
  have hopt_feas : sys.IsFeasibleP1 pOpt BOpt := ⟨fun _ ↦ by dsimp [pOpt]; linarith,
    fun _ ↦ by dsimp [BOpt]; linarith, by simp [BOpt, sys], fun _ ↦ by
      simp only [FDMANetwork.transmissionRate_def, pOpt, BOpt, sys, sys₀, one_mul]
      rw [div_self (by linarith : Btot ≠ 0), hlog2_2, mul_one]; linarith⟩
  have hobj_eq : ∀ p' B' : Fin 1 → ℝ, sys.objP3 β ν p' B' =
      (B' 0 * Real.logb 2 (1 + p' 0 / B' 0) - p' 0 / (2 * Real.log 2)) - 1 / (2 * Real.log 2) :=
    fun p' B' ↦ by
      simp only [FDMANetwork.objP3_def, Fin.sum_univ_one, FDMANetwork.parametricTermP3_def,
        FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
        FDMANetwork.transmissionRate_def, sys, sys₀, β, ν, id_eq, one_mul, sub_zero]; ring
  have hobj_opt : sys.objP3 β ν pOpt BOpt =
      (Btot - Btot / (2 * Real.log 2)) - 1 / (2 * Real.log 2) := by
    rw [hobj_eq pOpt BOpt]
    simp only [pOpt, BOpt, div_self (by linarith : Btot ≠ 0), hlog2_2, mul_one]
  have hopt_is_opt : sys.IsGlobalOptP3 β ν pOpt BOpt :=
    ⟨hopt_feas, fun p' B' ⟨hp', hB', hsum', _⟩ ↦ by
      simp only [Fin.sum_univ_one, sys] at hsum'; rw [hobj_eq p' B', hobj_opt]
      linarith [(linear_counterexample_pointwise (hp' 0) (hB' 0) hsum').1]⟩
  have hopt_iff : ∀ p B : Fin 1 → ℝ, sys.IsGlobalOptP3 β ν p B ↔ p = pOpt ∧ B = BOpt := fun p B ↦
    ⟨fun hopt ↦ by
      have heq_obj := le_antisymm (hopt_is_opt.2 p B hopt.1) (hopt.2 pOpt BOpt hopt_feas)
      rw [hobj_eq p B, hobj_opt] at heq_obj
      obtain ⟨hp0, hB0⟩ := (linear_counterexample_pointwise (hopt.1.1 0) (hopt.1.2.1 0)
        (by simpa [Fin.sum_univ_one, sys] using hopt.1.2.2.1)).2 (by linarith)
      exact ⟨funext fun i ↦ by fin_cases i; exact hp0, funext fun i ↦ by fin_cases i; exact hB0⟩,
     fun ⟨hp, hB⟩ ↦ hp ▸ hB ▸ hopt_is_opt⟩
  have hnever_hits : ∀ lam > 0,
      (sys.optPowerP3 β ν lam, sys.optBandwidthP3 β ν lam) ≠ (pOpt, BOpt) := fun lam hlam heq ↦ by
    have hp_eq : sys.optPowerP3 β ν lam 0 = Btot := congrFun (congrArg Prod.fst heq) 0
    have hB_eq : sys.optBandwidthP3 β ν lam 0 = Btot := congrFun (congrArg Prod.snd heq) 0
    have hpsi_eq1 : sys.psiSNR β ν 0 lam = 1 := by
      have hsnr := sys.snr_optP3_eq_psiSNR hwf hcond1 0 (hβ_pos 0) (hν_pos 0) hlam
      simp only [hp_eq, hB_eq, sys, sys₀, one_mul] at hsnr
      rw [div_self (by linarith : Btot ≠ 0)] at hsnr; exact hsnr.symm
    have harg_eq1 : sys.gammaArg β ν 0 lam = 1 := by
      simp only [FDMANetwork.gammaArg_def, hpsi_eq1, sys, sys₀, β]; field_simp [hlog2.ne']; norm_num
    have hB_val : sys.optBandwidthP3 β ν lam 0 = max ξ₀ 1 := by
      simp only [FDMANetwork.optBandwidthP3_def, FDMANetwork.bandwidthFn_def,
        FDMANetwork.gammaRate_def, harg_eq1, hpsi_eq1, sys, sys₀, zero_add, hlog2_2, div_one]; rfl
    linarith [max_lt hBtot_gt_ξ₀ (show (1 : ℝ) < Btot by linarith)]
  exact ⟨sys, β, ν, pOpt, BOpt, hwf, hcond1, hcond2, fun _ ↦ continuous_id, hβ_pos, hν_pos,
    hopt_iff, hnever_hits⟩

end Papers.arxiv_2303_04683
