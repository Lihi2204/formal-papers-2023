module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.FiniteDiff

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Agnostic Smoothing Failure, Explicit Mollified Minimum, and Reversibility

Formalizes Section 6 (`sec:smoothing`, lines 1319–1541) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`):
1. `rmk:agnostic_smoothing`: `heaviside_flux_algebraic`, `agnostic_smoothing_vertical_flux_deriv`,
   `agnostic_smoothing_principal_part`, `agnostic_smoothing_loses_ellipticity`.
2. `lemma:explicit_form_min_epsilon`: `minEps`, `FEps`, `minEps_eq_intervalIntegral`,
   `minEps_eq_FEps_of_centered`, `minEps_eq_ite`, `hasDerivAt_minEps`,
   `deriv_minEps_eq_integral_heavisideUnsat`, `deriv_minEps_eq_one_sub_integral`,
   `lipschitzWith_minEps`, `deriv_deriv_minEps`, `contDiff_minEps`.
3. `lemma:prop_F` & `rmk:demistify_rel_F_varphi`: `refSmoothMin`, `FEps_rescale`,
   `IsAdmissibleSmoothMin`, `lemma_prop_F`, `taylor_integral_remainder`, `taylor_avg_identity`,
   `eq_FEps_of_prop_F`.
4. `thm:reversibility`: `exists_centeredMollifier`, `exists_admissibleSmoothMin`,
   `isCenteredMollifier_neg_deriv_deriv`, `reversibility`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Agnostic Smoothing of Heavisides (`rmk:agnostic_smoothing`) -/

/-- Algebraic rewrite when $H_u + H_s = 1$ (`eq:PV_M_Heavi_only_Hu`). -/
theorem heaviside_flux_algebraic (hu hs m dp : ℝ) (hsum : hu + hs = 1) :
    (1 / 2 : ℝ) * (m + dp) * hu + dp * hs = dp + (1 / 2 : ℝ) * (m - dp) * hu := by
  rw [show hs = 1 - hu by linarith]; ring

/-- Vertical chain-rule expansion of $\partial_3((M - \partial_3 p) H(M, \partial_3 p))$. -/
theorem agnostic_smoothing_vertical_flux_deriv {p M : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hM : ContDiff ℝ 1 M) (hH : ContDiff ℝ 1 (Function.uncurry H))
    (z : ℝ) :
    deriv (fun w : ℝ ↦ (M w - deriv p w) * H (M w) (deriv p w)) z =
      (deriv M z - deriv (deriv p) z) * H (M z) (deriv p z) + (M z - deriv p z) *
        (deriv (fun m : ℝ ↦ H m (deriv p z)) (M z) * deriv M z +
          deriv (fun s : ℝ ↦ H (M z) s) (deriv p z) * deriv (deriv p) z) := by
  have hM_d : HasDerivAt M (deriv M z) z :=
    (hM.differentiable one_ne_zero).differentiableAt.hasDerivAt
  have hp1 : ContDiff ℝ 1 (deriv p) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv] at hp; exact hp.2.2
  have hp3_d : HasDerivAt (deriv p) (deriv (deriv p) z) z :=
    (hp1.differentiable one_ne_zero).differentiableAt.hasDerivAt
  set L := fderiv ℝ (Function.uncurry H) (M z, deriv p z)
  have hL : HasFDerivAt (Function.uncurry H) L (M z, deriv p z) :=
    (hH.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hc1 := hL.comp_hasDerivAt (M z)
    ((hasDerivAt_id (M z)).prodMk (hasDerivAt_const (M z) (deriv p z)))
  have hc2 := hL.comp_hasDerivAt (deriv p z)
    ((hasDerivAt_const (deriv p z) (M z)).prodMk (hasDerivAt_id (deriv p z)))
  have hc3 := hL.comp_hasDerivAt z (hM_d.prodMk hp3_d)
  have hc1' : HasDerivAt (fun m : ℝ ↦ H m (deriv p z)) (L (1, 0)) (M z) := hc1
  have hc2' : HasDerivAt (fun s : ℝ ↦ H (M z) s) (L (0, 1)) (deriv p z) := hc2
  have hc3' : HasDerivAt (fun w : ℝ ↦ H (M w) (deriv p w))
      (L (deriv M z, deriv (deriv p) z)) z := hc3
  have hL_split : L (deriv M z, deriv (deriv p) z) =
      L (1, 0) * deriv M z + L (0, 1) * deriv (deriv p) z := by
    have hv : (deriv M z, deriv (deriv p) z) =
        deriv M z • ((1 : ℝ), (0 : ℝ)) + deriv (deriv p) z • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (deriv M z),
      mul_comm (deriv (deriv p) z)]
  have hprod : HasDerivAt (fun w : ℝ ↦ (M w - deriv p w) * H (M w) (deriv p w))
      ((deriv M z - deriv (deriv p) z) * H (M z) (deriv p z) +
        (M z - deriv p z) * L (deriv M z, deriv (deriv p) z)) z := (hM_d.sub hp3_d).mul hc3'
  rw [hprod.deriv, hL_split, hc1'.deriv, hc2'.deriv]

/-- Principal-part rearrangement isolating the $\partial_3^2 p$ coefficient
(`rmk:agnostic_smoothing`). -/
theorem agnostic_smoothing_principal_part {p M : ℝ → ℝ} {H : ℝ → ℝ → ℝ}
    (hp : ContDiff ℝ 2 p) (hM : ContDiff ℝ 1 M) (hH : ContDiff ℝ 1 (Function.uncurry H))
    (z : ℝ) :
    deriv (deriv p) z +
        (1 / 2 : ℝ) * deriv (fun w : ℝ ↦ (M w - deriv p w) * H (M w) (deriv p w)) z =
      (1 - (1 / 2 : ℝ) * H (M z) (deriv p z) +
          (1 / 2 : ℝ) * (M z - deriv p z) * deriv (fun s : ℝ ↦ H (M z) s) (deriv p z)) *
        deriv (deriv p) z + (1 / 2 : ℝ) * deriv M z * H (M z) (deriv p z) +
      (1 / 2 : ℝ) * (M z - deriv p z) *
        deriv (fun m : ℝ ↦ H m (deriv p z)) (M z) * deriv M z := by
  rw [agnostic_smoothing_vertical_flux_deriv hp hM hH z]; ring

private def agnosticBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
private def agnosticBumpPhi : ℝ → ℝ := agnosticBump.normed (volume : Measure ℝ)
private def agnosticStep (t : ℝ) : ℝ := ∫ y in (0 : ℝ)..t, agnosticBumpPhi y
private lemma agnosticBumpPhi_eq_zero {y : ℝ} (hy : y ∉ Ioo (7 / 16 : ℝ) (9 / 16)) :
    agnosticBumpPhi y = 0 := by
  have hsupp : Function.support agnosticBumpPhi = Ioo (7 / 16 : ℝ) (9 / 16) := by
    rw [agnosticBumpPhi, agnosticBump.support_normed_eq]; ext x
    simp only [agnosticBump, Metric.mem_ball, Real.dist_eq, mem_Ioo, abs_sub_lt_iff]
    constructor <;> intro h <;> constructor <;> linarith
  exact Function.notMem_support.1 (hsupp.symm ▸ hy)
private lemma hasDerivAt_agnosticStep (t : ℝ) : HasDerivAt agnosticStep (agnosticBumpPhi t) t :=
  intervalIntegral.integral_hasDerivAt_right (agnosticBump.continuous_normed.intervalIntegrable 0 t)
    agnosticBump.continuous_normed.aestronglyMeasurable.stronglyMeasurableAtFilter
    agnosticBump.continuous_normed.continuousAt
private lemma agnosticStep_eq_zero {t : ℝ} (ht : t ≤ 0) : agnosticStep t = 0 :=
  intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ agnosticBumpPhi_eq_zero
    fun hm ↦ by rw [Set.mem_uIoc] at hy; rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hm.1])
private lemma agnosticStep_eq_one {t : ℝ} (ht : 1 ≤ t) : agnosticStep t = 1 := by
  have hset : ∫ y in Ioc (0 : ℝ) t, agnosticBumpPhi y = ∫ y : ℝ, agnosticBumpPhi y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      agnosticBumpPhi_eq_zero fun hm ↦ hy ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [agnosticStep, intervalIntegral.integral_of_le (by linarith), hset,
    agnosticBumpPhi, agnosticBump.integral_normed]
private lemma monotone_agnosticStep : Monotone agnosticStep := fun a b hab ↦ by
  have hc : Continuous agnosticBumpPhi := agnosticBump.continuous_normed
  rw [← sub_nonneg, agnosticStep, agnosticStep, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a b), add_sub_cancel_left]
  exact intervalIntegral.integral_nonneg hab fun y _ ↦ agnosticBump.nonneg_normed y

/-- Explicit counterexample to ellipticity under agnostic smoothing (`rmk:agnostic_smoothing`). -/
theorem agnostic_smoothing_loses_ellipticity :
    ∃ (H_u : ℝ → ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry H_u) ∧
      (∀ m s : ℝ, 0 ≤ H_u m s ∧ H_u m s ≤ 1) ∧ (∀ m : ℝ, Monotone (H_u m)) ∧
      (∀ m s : ℝ, 0 ≤ m - s → H_u m s = 0) ∧ (∀ m s : ℝ, m - s ≤ -1 → H_u m s = 1) ∧
      (∃ m s : ℝ, 1 - (1 / 2 : ℝ) * H_u m s +
        (1 / 2 : ℝ) * (m - s) * deriv (fun p ↦ H_u m p) s < 0) := by
  have hstep_cd : ContDiff ℝ (⊤ : ℕ∞) agnosticStep := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_agnosticStep t).differentiableAt, ?_⟩
    rw [show deriv agnosticStep = agnosticBumpPhi from
      funext fun t ↦ (hasDerivAt_agnosticStep t).deriv]
    exact agnosticBump.contDiff_normed
  let H_u : ℝ → ℝ → ℝ := fun m s ↦ agnosticStep (s - m)
  have hmem : ∀ t : ℝ, 0 ≤ agnosticStep t ∧ agnosticStep t ≤ 1 := fun t ↦
    ⟨by rcases le_total t 0 with h | h
        · rw [agnosticStep_eq_zero h]
        · rw [← agnosticStep_eq_zero le_rfl]; exact monotone_agnosticStep h,
     by rcases le_total t 1 with h | h
        · rw [← agnosticStep_eq_one le_rfl]; exact monotone_agnosticStep h
        · rw [agnosticStep_eq_one h]⟩
  refine ⟨H_u, hstep_cd.comp (contDiff_snd.sub contDiff_fst), fun m s ↦ hmem (s - m),
    fun m _ _ hab ↦ monotone_agnosticStep (sub_le_sub_right hab m),
    fun m s hms ↦ agnosticStep_eq_zero (by linarith),
    fun m s hms ↦ agnosticStep_eq_one (by linarith), ?_⟩
  have hpeak : ∃ t₀ ∈ Ioo (7 / 16 : ℝ) (9 / 16), 7 < agnosticBumpPhi t₀ := by
    by_contra h; push Not at h
    have hset : ∫ y in Ioc (7 / 16 : ℝ) (9 / 16), agnosticBumpPhi y =
        ∫ y : ℝ, agnosticBumpPhi y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
        agnosticBumpPhi_eq_zero fun hm ↦ hy ⟨hm.1, hm.2.le⟩
    have hint_eq : ∫ y in (7 / 16 : ℝ)..(9 / 16), agnosticBumpPhi y = 1 := by
      rw [intervalIntegral.integral_of_le (by norm_num), hset,
        agnosticBumpPhi, agnosticBump.integral_normed]
    have hint_le : (1 : ℝ) ≤ ∫ _y in (7 / 16 : ℝ)..(9 / 16), (7 : ℝ) := by
      rw [← hint_eq]
      exact intervalIntegral.integral_mono_on (by norm_num)
        (agnosticBump.continuous_normed.intervalIntegrable _ _) intervalIntegrable_const
        fun y _ ↦ if hy : y ∈ Ioo (7 / 16 : ℝ) (9 / 16) then h y hy else by
          rw [agnosticBumpPhi_eq_zero hy]; norm_num
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le; norm_num at hint_le
  obtain ⟨t₀, ht₀, hphi⟩ := hpeak; refine ⟨0, t₀, ?_⟩
  have hd := (hasDerivAt_agnosticStep (t₀ - 0)).comp t₀
    ((hasDerivAt_id t₀).sub (hasDerivAt_const t₀ 0))
  have hderiv : deriv (fun p : ℝ ↦ H_u 0 p) t₀ = agnosticBumpPhi t₀ := by
    simpa [H_u, Function.comp_def] using hd.deriv
  have hstep_nn : 0 ≤ H_u 0 t₀ := (hmem (t₀ - 0)).1
  have ht₀_lo : (7 / 16 : ℝ) < t₀ := ht₀.1
  rw [hderiv]; nlinarith

/-! ### 2. Explicit Formula and Smoothness of `minEps` (`lemma:explicit_form_min_epsilon`) -/

/-- Mollified negative-part cutoff $\min_\varepsilon := \min_0 * \varphi_\varepsilon$. -/
def minEps (φ : ℝ → ℝ) (ε x : ℝ) : ℝ := ∫ y : ℝ, min0 (x - y) * mollifierScale φ ε y
/-- Definitional unfolding of `minEps`. -/
theorem minEps_def (φ : ℝ → ℝ) (ε : ℝ) :
    minEps φ ε = fun x : ℝ ↦ ∫ y : ℝ, min0 (x - y) * mollifierScale φ ε y := by rfl
/-- Pointwise evaluation of `minEps`. -/
@[simp] theorem minEps_apply (φ : ℝ → ℝ) (ε x : ℝ) :
    minEps φ ε x = ∫ y : ℝ, min0 (x - y) * mollifierScale φ ε y := by rfl
/-- Explicit symmetrized integral representation $F_\varepsilon$ (`eq:explicit_form_min_epsilon_F`).
-/
def FEps (φ : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  x / 2 + (1 / 2 : ℝ) * (∫ y in x..ε, (x - y) * mollifierScale φ ε y) -
    (1 / 2 : ℝ) * (∫ y in (-ε)..x, (x - y) * mollifierScale φ ε y)
/-- Definitional unfolding of `FEps`. -/
theorem FEps_def (φ : ℝ → ℝ) (ε : ℝ) : FEps φ ε = fun x : ℝ ↦
    x / 2 + (1 / 2 : ℝ) * (∫ y in x..ε, (x - y) * mollifierScale φ ε y) -
      (1 / 2 : ℝ) * (∫ y in (-ε)..x, (x - y) * mollifierScale φ ε y) := by rfl
/-- Pointwise evaluation of `FEps`. -/
@[simp] theorem FEps_apply (φ : ℝ → ℝ) (ε x : ℝ) :
    FEps φ ε x = x / 2 + (1 / 2 : ℝ) * (∫ y in x..ε, (x - y) * mollifierScale φ ε y) -
      (1 / 2 : ℝ) * (∫ y in (-ε)..x, (x - y) * mollifierScale φ ε y) := by rfl

private lemma mollifierScale_eq_zero_of_notMem {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) {y : ℝ} (hy : y ∉ Ioo (-ε) ε) : mollifierScale φ ε y = 0 := by
  have hy_div : y / ε ∉ Function.support φ := fun hm ↦ by
    have hioo := ((isStandardMollifier_iff φ).1 hφ).2.2.1 hm
    exact hy ⟨by linarith [(lt_div_iff₀ hε).1 hioo.1], by linarith [(div_lt_iff₀ hε).1 hioo.2]⟩
  rw [mollifierScale_apply, Function.notMem_support.1 hy_div, mul_zero]
private lemma continuous_mollifierScale_sm {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) (ε : ℝ) :
    Continuous (mollifierScale φ ε) := by
  rw [mollifierScale_def]
  exact continuous_const.mul (hφ.continuous.comp (continuous_id.div_const ε))
private lemma intervalIntegrable_sub_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    (ε x a b : ℝ) : IntervalIntegrable (fun y ↦ (x - y) * mollifierScale φ ε y) volume a b :=
  ((continuous_const.sub continuous_id).mul (continuous_mollifierScale_sm hφ ε)).intervalIntegrable
    a b
private lemma mollifierScale_nonneg {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (y : ℝ) : 0 ≤ mollifierScale φ ε y :=
  mollifierScale_apply φ ε y ▸
    mul_nonneg (inv_nonneg.2 hε.le) (((isStandardMollifier_iff φ).1 hφ).2.1 _)
private lemma intervalIntegral_mul_mollifierScale_eq_zero {φ : ℝ → ℝ}
    (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) {a b : ℝ}
    (hdisj : (a ≤ -ε ∧ b ≤ -ε) ∨ (ε ≤ a ∧ ε ≤ b)) :
    ∫ y in a..b, g y * mollifierScale φ ε y = 0 :=
  intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ by
    rw [Set.mem_uIoc] at hy
    rw [mollifierScale_eq_zero_of_notMem hφ hε fun hm ↦ by
      rcases hdisj with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [hm.1, hm.2], mul_zero])
private lemma setIntegral_Ioc_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (g : ℝ → ℝ) {a b : ℝ} (ha : a ≤ -ε) (hb : ε ≤ b) :
    ∫ y in Ioc a b, g y * mollifierScale φ ε y = ∫ y : ℝ, g y * mollifierScale φ ε y :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
    rw [mollifierScale_eq_zero_of_notMem hφ hε fun hm ↦ hy ⟨by linarith [hm.1], by linarith [hm.2]⟩,
      mul_zero]

/-- Integrability of $y \mapsto \min_0(x - y)\varphi_\varepsilon(y)$ on $\mathbb{R}$. -/
theorem integrable_min0_sub_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ min0 (x - y) * mollifierScale φ ε y) :=
  integrable_comp_sub_mul_mollifierScale hφ lipschitzWith_min0.continuous hε x
/-- First moment of a centered scaled mollifier vanishes. -/
theorem integral_mul_mollifierScale_eq_zero {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ)
    {ε : ℝ} (hε : 0 < ε) : ∫ y : ℝ, y * mollifierScale φ ε y = 0 := by
  rw [show (fun y : ℝ ↦ y * mollifierScale φ ε y) = fun y ↦ (ε⁻¹ * y) * φ (ε⁻¹ * y) from
      funext fun y ↦ by rw [mollifierScale_apply, div_eq_inv_mul]; ring,
    Measure.integral_comp_mul_left (fun z : ℝ ↦ z * φ z) ε⁻¹, inv_inv, abs_of_pos hε,
    smul_eq_mul, ((isCenteredMollifier_iff φ).1 hφ).2, mul_zero]
private lemma integral_sub_mul_mollifierScale_eq_self {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ∫ y in (-ε)..ε, (x - y) * mollifierScale φ ε y = x := by
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  have h2 : Integrable (fun y : ℝ ↦ y * mollifierScale φ ε y) :=
    (continuous_id.mul (continuous_mollifierScale_sm hstd ε)).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScale hstd hε).mul_left
  rw [intervalIntegral.integral_of_le (by linarith),
    setIntegral_Ioc_mul_mollifierScale hstd hε (fun y ↦ x - y) le_rfl le_rfl,
    show (fun y : ℝ ↦ (x - y) * mollifierScale φ ε y) =
      fun y ↦ x * mollifierScale φ ε y - y * mollifierScale φ ε y from funext fun _ ↦ by ring,
    integral_sub ((integrable_mollifierScale hstd hε).const_mul x) h2, integral_const_mul,
    integral_mollifierScale hstd hε, mul_one, integral_mul_mollifierScale_eq_zero hφ hε, sub_zero]
/-- Rescaling $\min_\varepsilon(x) = \varepsilon \min_1(x / \varepsilon)$ for $\varepsilon > 0$. -/
theorem minEps_rescale {φ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    minEps φ ε x = ε * minEps φ 1 (x / ε) := by
  simp only [minEps_apply, mollifierScale_apply, inv_one, one_mul, div_eq_inv_mul]
  have hmin : ∀ s : ℝ, min0 (ε * s) = ε * min0 s := fun s ↦ by
    simp only [min0_apply]; rcases le_total s 0 with hs | hs
    · rw [min_eq_left hs, min_eq_left (mul_nonpos_of_nonneg_of_nonpos hε.le hs)]
    · rw [min_eq_right hs, min_eq_right (mul_nonneg hε.le hs), mul_zero]
  rw [show (fun y : ℝ ↦ min0 (x - y) * (ε⁻¹ * φ (ε⁻¹ * y))) =
      fun y ↦ min0 (ε⁻¹ * x - ε⁻¹ * y) * φ (ε⁻¹ * y) from funext fun y ↦ by
      rw [show x - y = ε * (ε⁻¹ * x - ε⁻¹ * y) by field_simp [hε.ne'], hmin]; field_simp [hε.ne'],
    Measure.integral_comp_mul_left (fun z : ℝ ↦ min0 (ε⁻¹ * x - z) * φ z) ε⁻¹,
    inv_inv, abs_of_pos hε, smul_eq_mul]
/-- Rescaling $F_\varepsilon(x) = \varepsilon F_1(x / \varepsilon)$ for $\varepsilon > 0$. -/
theorem FEps_rescale_eq (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    FEps φ ε x = ε * FEps φ 1 (x / ε) := by
  simp only [FEps_apply, mollifierScale_apply, inv_one, one_mul, div_eq_inv_mul]
  simp_rw [show ∀ y : ℝ, (x - y) * (ε⁻¹ * φ (ε⁻¹ * y)) = (ε⁻¹ * x - ε⁻¹ * y) * φ (ε⁻¹ * y) from
    fun _ ↦ by ring]
  rw [intervalIntegral.integral_comp_mul_left (fun z ↦ (ε⁻¹ * x - z) * φ z) (inv_ne_zero hε.ne'),
    intervalIntegral.integral_comp_mul_left (fun z ↦ (ε⁻¹ * x - z) * φ z) (inv_ne_zero hε.ne'),
    inv_inv, smul_eq_mul, inv_mul_cancel₀ hε.ne', mul_neg, inv_mul_cancel₀ hε.ne']
  field_simp [hε.ne']; ring
/-- Uniform approximation rate $|\min_0(x) - \min_\varepsilon(x)| \le C_\varphi \varepsilon$. -/
theorem abs_min0_sub_minEps_le {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : |min0 x - minEps φ ε x| ≤ (∫ y : ℝ, |y| * φ y) * ε := by
  simpa using abs_sub_mollify_le hφ lipschitzWith_min0 hε x

/-- Interval integral representation of `minEps` (`lemma:explicit_form_min_epsilon`). -/
theorem minEps_eq_intervalIntegral {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : minEps φ ε x = ∫ y in (max (-ε) x)..ε, (x - y) * mollifierScale φ ε y := by
  have hc_min : Continuous (fun y : ℝ ↦ min0 (x - y) * mollifierScale φ ε y) :=
    (lipschitzWith_min0.continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_mollifierScale_sm hφ ε)
  have hfull : minEps φ ε x = ∫ y in (-ε)..ε, min0 (x - y) * mollifierScale φ ε y := by
    rw [minEps_apply, intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_Ioc_mul_mollifierScale hφ hε (fun y ↦ min0 (x - y)) le_rfl le_rfl).symm
  rw [hfull]; rcases le_total x (-ε) with hx_le | hx_ge
  · rw [max_eq_left hx_le]; exact intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le (by linarith)] at hy; rw [min0_apply, min_eq_left (by linarith [hy.1])]
  · have hzero : ∀ a b, b ≤ x → a ≤ b →
        ∫ y in a..b, min0 (x - y) * mollifierScale φ ε y = 0 := fun a b hbx hab ↦
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ by
        rw [Set.mem_uIoc] at hy; rcases hy with ⟨_, h2⟩ | ⟨h1, h2⟩
        · rw [min0_apply, min_eq_right (by linarith), zero_mul]
        · exact absurd (h1.trans_le h2) (not_lt.mpr hab))
    rcases le_total ε x with hx_top | hx_lt
    · rw [max_eq_right hx_ge, intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun y ↦ x - y)
        (Or.inr ⟨hx_top, le_rfl⟩), hzero (-ε) ε hx_top (by linarith)]
    · rw [max_eq_right hx_ge, ← intervalIntegral.integral_add_adjacent_intervals
        (hc_min.intervalIntegrable (-ε) x) (hc_min.intervalIntegrable x ε),
        hzero (-ε) x le_rfl hx_ge, zero_add]
      exact intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hx_lt] at hy; rw [min0_apply, min_eq_left (by linarith [hy.1])]
/-- For a centered mollifier and $x \le -\varepsilon$, $\min_\varepsilon(x) = x$. -/
theorem minEps_eq_self_of_le_neg {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ≤ -ε) : minEps φ ε x = x := by
  rw [minEps_eq_intervalIntegral ((isCenteredMollifier_iff φ).1 hφ).1 hε x, max_eq_left hx,
    integral_sub_mul_mollifierScale_eq_self hφ hε x]
/-- For a standard mollifier and $\varepsilon \le x$, $\min_\varepsilon(x) = 0$. -/
theorem minEps_eq_zero_of_le {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : ε ≤ x) : minEps φ ε x = 0 := by
  rw [minEps_eq_intervalIntegral hφ hε x, max_eq_right (by linarith)]
  exact intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun y ↦ x - y) (Or.inr ⟨hx, le_rfl⟩)
private lemma integral_sub_mul_mollifierScale_split {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∫ y in (-ε)..x, (x - y) * mollifierScale φ ε y) +
      (∫ y in x..ε, (x - y) * mollifierScale φ ε y) = x := by
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  rw [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sub_mul_mollifierScale hstd ε x (-ε) x)
    (intervalIntegrable_sub_mul_mollifierScale hstd ε x x ε)]
  exact integral_sub_mul_mollifierScale_eq_self hφ hε x
/-- For a centered mollifier and $|x| < \varepsilon$, $\min_\varepsilon(x) = F_\varepsilon(x)$. -/
theorem minEps_eq_FEps_of_abs_lt {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : |x| < ε) : minEps φ ε x = FEps φ ε x := by
  rw [minEps_eq_intervalIntegral ((isCenteredMollifier_iff φ).1 hφ).1 hε x,
    max_eq_right (abs_lt.1 hx).1.le, FEps_apply]
  linarith [integral_sub_mul_mollifierScale_split hφ hε x]
/-- Global identity $\min_\varepsilon(x) = F_\varepsilon(x)$ on $\mathbb{R}$ for centered $\varphi$.
-/
theorem minEps_eq_FEps_of_centered {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : minEps φ ε x = FEps φ ε x := by
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  have hsplit := integral_sub_mul_mollifierScale_split hφ hε x
  rcases le_or_gt x (-ε) with h1 | h1
  · have hz := intervalIntegral_mul_mollifierScale_eq_zero hstd hε (fun y ↦ x - y)
      (a := -ε) (b := x) (Or.inl ⟨le_rfl, h1⟩)
    rw [minEps_eq_self_of_le_neg hφ hε h1, FEps_apply, hz]; linarith
  · rcases lt_or_ge x ε with h2 | h2
    · exact minEps_eq_FEps_of_abs_lt hφ hε (abs_lt.2 ⟨h1, h2⟩)
    · have hz := intervalIntegral_mul_mollifierScale_eq_zero hstd hε (fun y ↦ x - y)
        (a := x) (b := ε) (Or.inr ⟨h2, le_rfl⟩)
      rw [minEps_eq_zero_of_le hstd hε h2, FEps_apply, hz]; linarith
/-- Three-branch piecewise formula for $\min_\varepsilon$ (`eq:explicit_form_min_epsilon`). -/
theorem minEps_eq_ite {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    minEps φ ε x = if x ≤ -ε then x else if x < ε then FEps φ ε x else 0 := by
  split_ifs with h1 h2
  · exact minEps_eq_self_of_le_neg hφ hε h1
  · exact minEps_eq_FEps_of_centered hφ hε x
  · exact minEps_eq_zero_of_le ((isCenteredMollifier_iff φ).1 hφ).1 hε (not_lt.1 h2)

private lemma minEps_eq_intervalIntegral_add_one {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    minEps φ ε x = ∫ y in x..(ε + 1), (x - y) * mollifierScale φ ε y := by
  rw [minEps_eq_intervalIntegral hφ hε x]
  have hi := intervalIntegrable_sub_mul_mollifierScale hφ ε x
  have htail := intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun y ↦ x - y)
    (a := ε) (b := ε + 1) (Or.inr ⟨le_rfl, by linarith⟩)
  rcases le_total x (-ε) with hx_le | hx_ge
  · rw [max_eq_left hx_le, ← intervalIntegral.integral_add_adjacent_intervals
        (hi x (-ε)) (hi (-ε) (ε + 1)),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-ε) ε) (hi ε (ε + 1)),
      intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun y ↦ x - y)
        (a := x) (b := -ε) (Or.inl ⟨hx_le, le_rfl⟩), htail, zero_add, add_zero]
  · rw [max_eq_right hx_ge, ← intervalIntegral.integral_add_adjacent_intervals
      (hi x ε) (hi ε (ε + 1)), htail, add_zero]
private lemma integrable_heavisideUnsat_mul_mollifierScale {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Integrable (fun y : ℝ ↦ heavisideUnsat (x - y) * mollifierScale φ ε y) := by
  have hmeas : Measurable (fun y : ℝ ↦ if x - y < 0 then (1 : ℝ) else 0) := Measurable.ite
    (measurableSet_lt (measurable_const.sub measurable_id) measurable_const)
    measurable_const measurable_const
  have hb : ∀ᵐ y : ℝ, ‖heavisideUnsat (x - y)‖ ≤ (1 : ℝ) := Eventually.of_forall fun y ↦ by
    rw [heavisideUnsat_apply, Real.norm_eq_abs]; split_ifs <;> norm_num
  simpa only [mul_comm] using (integrable_mollifierScale hφ hε).bdd_mul
    (by simpa only [heavisideUnsat_def] using hmeas.aestronglyMeasurable) hb
private lemma integral_heavisideUnsat_eq_intervalIntegral {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y =
      ∫ y in x..(ε + 1), mollifierScale φ ε y := by
  rcases lt_or_ge x (ε + 1) with hx | hx
  · have hset : ∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y =
        ∫ y in Ioc x (ε + 1), heavisideUnsat (x - y) * mollifierScale φ ε y :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        by_cases hxy : x < y
        · rw [mollifierScale_eq_zero_of_notMem hφ hε fun hm ↦
            not_lt.mpr (by linarith [hm.2]) (not_le.1 fun hle ↦ hy ⟨hxy, hle⟩), mul_zero]
        · rw [heavisideUnsat_apply]; split_ifs with h <;> [linarith; simp]).symm
    have hcongr : ∫ y in Ioc x (ε + 1), heavisideUnsat (x - y) * mollifierScale φ ε y =
        ∫ y in Ioc x (ε + 1), mollifierScale φ ε y :=
      setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ by
        rw [heavisideUnsat_apply]
        split_ifs with h
        · ring
        · linarith [hy.1]
    rw [hset, hcongr, intervalIntegral.integral_of_le hx.le]
  · have hzero1 : ∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ by
        rw [Pi.zero_apply]; dsimp only; by_cases hxy : x < y
        · rw [mollifierScale_eq_zero_of_notMem hφ hε fun hm ↦
            not_lt.mpr (by linarith [hm.2]) hxy, mul_zero]
        · rw [heavisideUnsat_apply]; split_ifs with h <;> [linarith; simp])
    rw [hzero1]; simpa using (intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun _ ↦ 1)
      (a := x) (b := ε + 1) (Or.inr ⟨by linarith, by linarith⟩)).symm

/-- Derivative of `minEps φ ε` everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_minEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (minEps φ ε) (∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y) x := by
  have hc1 := continuous_mollifierScale_sm hφ ε
  have hc2 : Continuous (fun y : ℝ ↦ y * mollifierScale φ ε y) := continuous_id.mul hc1
  have hd1 := intervalIntegral.integral_hasDerivAt_left (hc1.intervalIntegrable x (ε + 1))
    hc1.aestronglyMeasurable.stronglyMeasurableAtFilter hc1.continuousAt
  have hd2 := intervalIntegral.integral_hasDerivAt_left (hc2.intervalIntegrable x (ε + 1))
    hc2.aestronglyMeasurable.stronglyMeasurableAtFilter hc2.continuousAt
  have hd_sub : HasDerivAt (fun u : ℝ ↦ u * (∫ y in u..(ε + 1), mollifierScale φ ε y) -
        ∫ y in u..(ε + 1), y * mollifierScale φ ε y)
      (1 * (∫ y in x..(ε + 1), mollifierScale φ ε y) + x * (-mollifierScale φ ε x) -
        (-(x * mollifierScale φ ε x))) x := ((hasDerivAt_id x).mul hd1).sub hd2
  rw [show 1 * (∫ y in x..(ε + 1), mollifierScale φ ε y) + x * (-mollifierScale φ ε x) -
      (-(x * mollifierScale φ ε x)) = ∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y by
      rw [integral_heavisideUnsat_eq_intervalIntegral hφ hε x]; ring] at hd_sub
  refine hd_sub.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
  rw [minEps_eq_intervalIntegral_add_one hφ hε u,
    show (fun y : ℝ ↦ (u - y) * mollifierScale φ ε y) =
      fun y ↦ u * mollifierScale φ ε y - y * mollifierScale φ ε y from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub ((hc1.intervalIntegrable u (ε + 1)).const_mul u)
      (hc2.intervalIntegrable u (ε + 1)), intervalIntegral.integral_const_mul]
/-- Derivative formula $\min_\varepsilon'(x) = \int H_u(x - y)\varphi_\varepsilon(y)\,dy$. -/
theorem deriv_minEps_eq_integral_heavisideUnsat {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (minEps φ ε) x = ∫ y : ℝ, heavisideUnsat (x - y) * mollifierScale φ ε y :=
  (hasDerivAt_minEps hφ hε x).deriv
/-- Derivative formula $\min_\varepsilon'(x) = 1 - \int_{-\varepsilon}^x \varphi_\varepsilon$. -/
theorem deriv_minEps_eq_one_sub_integral {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (minEps φ ε) x = 1 - ∫ y in (-ε)..x, mollifierScale φ ε y := by
  have hset : ∫ y in Ioc (-ε) (ε + 1), mollifierScale φ ε y = ∫ y : ℝ, mollifierScale φ ε y := by
    simpa using setIntegral_Ioc_mul_mollifierScale hφ hε (fun _ ↦ 1) le_rfl (by linarith)
  have hfull : ∫ y in (-ε)..(ε + 1), mollifierScale φ ε y = 1 := by
    rw [intervalIntegral.integral_of_le (by linarith), hset, integral_mollifierScale hφ hε]
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((continuous_mollifierScale_sm hφ ε).intervalIntegrable (-ε) x)
    ((continuous_mollifierScale_sm hφ ε).intervalIntegrable x (ε + 1))
  rw [deriv_minEps_eq_integral_heavisideUnsat hφ hε x,
    integral_heavisideUnsat_eq_intervalIntegral hφ hε x]; linarith
/-- Nonnegativity $0 \le \min_\varepsilon'(x)$. -/
theorem deriv_minEps_nonneg {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : 0 ≤ deriv (minEps φ ε) x := by
  rw [deriv_minEps_eq_integral_heavisideUnsat hφ hε x]
  exact integral_nonneg fun y ↦ mul_nonneg (by rw [heavisideUnsat_apply]; split_ifs <;> norm_num)
    (mollifierScale_nonneg hφ hε y)
/-- Upper bound $\min_\varepsilon'(x) \le 1$. -/
theorem deriv_minEps_le_one {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : deriv (minEps φ ε) x ≤ 1 := by
  rw [deriv_minEps_eq_integral_heavisideUnsat hφ hε x, ← integral_mollifierScale hφ hε]
  exact integral_mono (integrable_heavisideUnsat_mul_mollifierScale hφ hε x)
    (integrable_mollifierScale hφ hε) fun y ↦ mul_le_of_le_one_left
      (mollifierScale_nonneg hφ hε y) (by rw [heavisideUnsat_apply]; split_ifs <;> norm_num)
/-- `minEps φ ε` is 1-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_minEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (minEps φ ε) := by
  refine LipschitzWith.of_dist_le_mul fun x z ↦ ?_
  have hi := integrable_min0_sub_mul_mollifierScale hφ hε
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, minEps_apply, minEps_apply,
    ← integral_sub (hi x) (hi z),
    show ∫ y : ℝ, min0 (x - y) * mollifierScale φ ε y - min0 (z - y) * mollifierScale φ ε y =
      ∫ y : ℝ, (min0 (x - y) - min0 (z - y)) * mollifierScale φ ε y from
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring), ← Real.norm_eq_abs]
  have hd : Integrable (fun y : ℝ ↦ (min0 (x - y) - min0 (z - y)) * mollifierScale φ ε y) :=
    ((hi x).sub (hi z)).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hd.norm
    ((integrable_mollifierScale hφ hε).const_mul |x - z|) fun y ↦ ?_).trans_eq
    (by rw [integral_const_mul, integral_mollifierScale hφ hε, mul_one]))
  have hm := mollifierScale_nonneg hφ hε y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hm]
  refine mul_le_mul_of_nonneg_right ?_ hm
  simpa [Real.dist_eq, sub_sub_sub_cancel_right] using
    lipschitzWith_min0.dist_le_mul (x - y) (z - y)
/-- Value $\min_\varepsilon'(x) = 1$ for $x \le -\varepsilon$. -/
theorem deriv_minEps_eq_one_of_le_neg {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : x ≤ -ε) : deriv (minEps φ ε) x = 1 := by
  have hz : ∫ y in (-ε)..x, mollifierScale φ ε y = 0 := by
    simpa using intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun _ ↦ 1)
      (a := -ε) (b := x) (Or.inl ⟨le_rfl, hx⟩)
  rw [deriv_minEps_eq_one_sub_integral hφ hε x, hz, sub_zero]
/-- Value $\min_\varepsilon'(x) = 0$ for $\varepsilon \le x$. -/
theorem deriv_minEps_eq_zero_of_le {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    {x : ℝ} (hx : ε ≤ x) : deriv (minEps φ ε) x = 0 := by
  rw [deriv_minEps_eq_integral_heavisideUnsat hφ hε x,
    integral_heavisideUnsat_eq_intervalIntegral hφ hε x]
  simpa using intervalIntegral_mul_mollifierScale_eq_zero hφ hε (fun _ ↦ 1)
    (a := x) (b := ε + 1) (Or.inr ⟨hx, by linarith⟩)
/-- Second derivative of `minEps φ ε`: $\min_\varepsilon''(x) = -\varphi_\varepsilon(x)$. -/
theorem hasDerivAt_deriv_minEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : HasDerivAt (deriv (minEps φ ε)) (-mollifierScale φ ε x) x := by
  have hc := continuous_mollifierScale_sm hφ ε
  refine (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable x (ε + 1))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ ?_)
  rw [deriv_minEps_eq_integral_heavisideUnsat hφ hε u,
    integral_heavisideUnsat_eq_intervalIntegral hφ hε u]
/-- Pointwise second derivative $\min_\varepsilon''(x) = -\varphi_\varepsilon(x)$. -/
theorem deriv_deriv_minEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : deriv (deriv (minEps φ ε)) x = -mollifierScale φ ε x :=
  (hasDerivAt_deriv_minEps hφ hε x).deriv
/-- Smoothness of $\min_\varepsilon$: `ContDiff ℝ (⊤ : ℕ∞) (minEps φ ε)`. -/
theorem contDiff_minEps {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (minEps φ ε) := by
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ -mollifierScale φ ε x) := by
    rw [mollifierScale_def]
    exact (contDiff_const.mul (((isStandardMollifier_iff φ).1 hφ).1.comp
      (contDiff_id.div_const ε))).neg
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_minEps hφ hε x).differentiableAt, ?_⟩
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_minEps hφ hε x).differentiableAt, ?_⟩
  rw [show deriv (deriv (minEps φ ε)) = fun x ↦ -mollifierScale φ ε x from
    funext (deriv_deriv_minEps hφ hε)]
  exact hφ_cd

/-! ### 3. Reference Smooth Minimum $F = F_1$ (`lemma:prop_F`) -/

/-- Reference smooth minimum $F := F_1$ associated to a mollifier $\varphi$. -/
def refSmoothMin (φ : ℝ → ℝ) : ℝ → ℝ := FEps φ 1
/-- Definitional unfolding of `refSmoothMin`. -/
theorem refSmoothMin_def (φ : ℝ → ℝ) : refSmoothMin φ = FEps φ 1 := by rfl
/-- Pointwise evaluation of `refSmoothMin`. -/
@[simp] theorem refSmoothMin_apply (φ : ℝ → ℝ) (x : ℝ) : refSmoothMin φ x = FEps φ 1 x := by rfl
/-- Rescaling $F_\varepsilon(x) = \varepsilon F(x / \varepsilon)$ for $\varepsilon > 0$. -/
theorem FEps_rescale (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    FEps φ ε x = ε * refSmoothMin φ (x / ε) := FEps_rescale_eq φ hε x
/-- For a centered mollifier $\varphi$, $F = F_1 = \min_1$ globally on $\mathbb{R}$. -/
theorem refSmoothMin_eq_minEps {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) (x : ℝ) :
    refSmoothMin φ x = minEps φ 1 x := (minEps_eq_FEps_of_centered hφ zero_lt_one x).symm
private lemma refSmoothMin_eq_fun {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    refSmoothMin φ = minEps φ 1 := funext (refSmoothMin_eq_minEps hφ)

/-- Admissibility predicate for a smooth reference minimum `F` (`eq:prop_F`). -/
def IsAdmissibleSmoothMin (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) F ∧ F (-1) = -1 ∧ deriv F (-1) = 1 ∧ F 1 = 0 ∧ deriv F 1 = 0 ∧
    (∀ x : ℝ, deriv (deriv F) x ≤ 0) ∧ Function.support (deriv (deriv F)) ⊆ Ioo (-1) 1
/-- Definitional unfolding of `IsAdmissibleSmoothMin`. -/
theorem isAdmissibleSmoothMin_def (F : ℝ → ℝ) :
    IsAdmissibleSmoothMin F ↔
      ContDiff ℝ (⊤ : ℕ∞) F ∧ F (-1) = -1 ∧ deriv F (-1) = 1 ∧ F 1 = 0 ∧ deriv F 1 = 0 ∧
        (∀ x : ℝ, deriv (deriv F) x ≤ 0) ∧ Function.support (deriv (deriv F)) ⊆ Ioo (-1) 1 :=
  Iff.rfl
/-- Unfolding lemma for `IsAdmissibleSmoothMin`. -/
@[simp] theorem isAdmissibleSmoothMin_iff (F : ℝ → ℝ) :
    IsAdmissibleSmoothMin F ↔
      ContDiff ℝ (⊤ : ℕ∞) F ∧ F (-1) = -1 ∧ deriv F (-1) = 1 ∧ F 1 = 0 ∧ deriv F 1 = 0 ∧
        (∀ x : ℝ, deriv (deriv F) x ≤ 0) ∧ Function.support (deriv (deriv F)) ⊆ Ioo (-1) 1 :=
  Iff.rfl

/-- Smoothness of `refSmoothMin φ` for a centered mollifier. -/
theorem contDiff_refSmoothMin {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    ContDiff ℝ (⊤ : ℕ∞) (refSmoothMin φ) :=
  refSmoothMin_eq_fun hφ ▸ contDiff_minEps ((isCenteredMollifier_iff φ).1 hφ).1 zero_lt_one
/-- Second derivative identity $F''(x) = -\varphi(x)$ for a centered mollifier. -/
theorem deriv_deriv_refSmoothMin {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) (x : ℝ) :
    deriv (deriv (refSmoothMin φ)) x = -φ x := by
  rw [refSmoothMin_eq_fun hφ, deriv_deriv_minEps ((isCenteredMollifier_iff φ).1 hφ).1 zero_lt_one x,
    mollifierScale_apply, inv_one, one_mul, div_one]
/-- Left boundary value $F(-1) = -1$. -/
theorem refSmoothMin_neg_one {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) : refSmoothMin φ (-1) = -1 :=
  (refSmoothMin_eq_minEps hφ (-1)).trans (minEps_eq_self_of_le_neg hφ zero_lt_one le_rfl)
/-- Left boundary derivative $F'(-1) = 1$. -/
theorem deriv_refSmoothMin_neg_one {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    deriv (refSmoothMin φ) (-1) = 1 :=
  refSmoothMin_eq_fun hφ ▸
    deriv_minEps_eq_one_of_le_neg ((isCenteredMollifier_iff φ).1 hφ).1 zero_lt_one le_rfl
/-- Right boundary value $F(1) = 0$. -/
theorem refSmoothMin_one {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) : refSmoothMin φ 1 = 0 :=
  (refSmoothMin_eq_minEps hφ 1).trans
    (minEps_eq_zero_of_le ((isCenteredMollifier_iff φ).1 hφ).1 zero_lt_one le_rfl)
/-- Right boundary derivative $F'(1) = 0$. -/
theorem deriv_refSmoothMin_one {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    deriv (refSmoothMin φ) 1 = 0 :=
  refSmoothMin_eq_fun hφ ▸
    deriv_minEps_eq_zero_of_le ((isCenteredMollifier_iff φ).1 hφ).1 zero_lt_one le_rfl
/-- Concavity $F''(x) \le 0$. -/
theorem deriv_deriv_refSmoothMin_nonpos {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) (x : ℝ) :
    deriv (deriv (refSmoothMin φ)) x ≤ 0 :=
  (deriv_deriv_refSmoothMin hφ x).symm ▸
    neg_nonpos.2 (((isStandardMollifier_iff φ).1 ((isCenteredMollifier_iff φ).1 hφ).1).2.1 x)
/-- Support inclusion $\mathrm{supp}(F'') \subseteq (-1, 1)$. -/
theorem support_deriv_deriv_refSmoothMin_subset {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    Function.support (deriv (deriv (refSmoothMin φ))) ⊆ Ioo (-1) 1 := fun x hx ↦ by
  rw [Function.mem_support, deriv_deriv_refSmoothMin hφ x, neg_ne_zero] at hx
  exact ((isStandardMollifier_iff φ).1 ((isCenteredMollifier_iff φ).1 hφ).1).2.2.1
    (Function.mem_support.2 hx)
/-- Properties of $F = F_1$ (`lemma:prop_F` / `eq:prop_F`). -/
theorem lemma_prop_F {φ : ℝ → ℝ} (hφ : IsCenteredMollifier φ) :
    IsAdmissibleSmoothMin (refSmoothMin φ) :=
  (isAdmissibleSmoothMin_iff _).2 ⟨contDiff_refSmoothMin hφ, refSmoothMin_neg_one hφ,
    deriv_refSmoothMin_neg_one hφ, refSmoothMin_one hφ, deriv_refSmoothMin_one hφ,
    deriv_deriv_refSmoothMin_nonpos hφ, support_deriv_deriv_refSmoothMin_subset hφ⟩

/-! ### 4. Averaged Taylor Representation (`rmk:demistify_rel_F_varphi`) -/

/-- First-order Taylor formula with integral remainder for any $C^2$ function. -/
theorem taylor_integral_remainder {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (a x : ℝ) :
    F x = F a + (x - a) * deriv F a + ∫ y in a..x, (x - y) * deriv (deriv F) y := by
  have hF1 : ContDiff ℝ 1 (deriv F) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv] at hF; exact hF.2.2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun y _ ↦ (hasDerivAt_id y).const_sub x)
    (fun y _ ↦ (hF1.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    intervalIntegrable_const ((hF1.continuous_deriv le_rfl).intervalIntegrable a x)
  dsimp only [id_eq] at hibp
  have hftc : ∫ y in a..x, (-1 : ℝ) * deriv F y = -(F x - F a) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ (hF.differentiable (by norm_num)).differentiableAt.hasDerivAt)
      (hF1.continuous.intervalIntegrable a x)]
  rw [hftc] at hibp; linarith
/-- Averaged Taylor identity about $-1$ and $1$ (`rmk:demistify_rel_F_varphi`). -/
theorem taylor_avg_identity {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (x : ℝ) :
    F x = (F (-1) + F 1) / 2 + (deriv F (-1) - deriv F 1) / 2 +
        ((deriv F (-1) + deriv F 1) / 2) * x +
        (1 / 2 : ℝ) * (∫ y in (-1)..x, (x - y) * deriv (deriv F) y) -
        (1 / 2 : ℝ) * (∫ y in x..1, (x - y) * deriv (deriv F) y) := by
  have h1 := taylor_integral_remainder hF (-1) x
  have h2 := taylor_integral_remainder hF 1 x
  rw [intervalIntegral.integral_symm x 1] at h2; linarith
/-- Corollary: any $C^2$ function satisfying `eq:prop_F` boundary values equals `FEps (-F'') 1`. -/
theorem eq_FEps_of_prop_F {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hF_neg : F (-1) = -1)
    (hF'_neg : deriv F (-1) = 1) (hF_pos : F 1 = 0) (hF'_pos : deriv F 1 = 0) (x : ℝ) :
    F x = FEps (fun y ↦ -deriv (deriv F) y) 1 x := by
  rw [taylor_avg_identity hF x, hF_neg, hF'_neg, hF_pos, hF'_pos, FEps_apply,
    show (fun y : ℝ ↦ (x - y) * mollifierScale (fun z ↦ -deriv (deriv F) z) 1 y) =
      fun y ↦ -((x - y) * deriv (deriv F) y) from funext fun y ↦ by
      simp only [mollifierScale_apply, inv_one, one_mul, div_one]; ring,
    intervalIntegral.integral_neg, intervalIntegral.integral_neg]; ring

/-! ### 5. Inhabitation and Reversibility (`thm:reversibility`) -/

/-- Non-vacuity of `IsCenteredMollifier` via a symmetric `ContDiffBump (0 : ℝ)`. -/
theorem exists_centeredMollifier : ∃ φ : ℝ → ℝ, IsCenteredMollifier φ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := b.normed (volume : Measure ℝ)
  refine ⟨φ, (isCenteredMollifier_iff _).2 ⟨(isStandardMollifier_iff _).2
    ⟨b.contDiff_normed, b.nonneg_normed, fun x hx ↦ by
      rw [b.support_normed_eq] at hx; simpa [Metric.mem_ball, Real.dist_eq, abs_lt, b] using hx,
    b.integral_normed⟩, ?_⟩⟩
  have hcomp := Measure.integral_comp_mul_left (fun y : ℝ ↦ y * φ y) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hcomp
  have hneg : ∫ y : ℝ, (-y) * φ (-y) = -(∫ y : ℝ, y * φ y) := by
    rw [show (fun y : ℝ ↦ (-y) * φ (-y)) = fun y ↦ -(y * φ y) from
      funext fun y ↦ by dsimp only [φ]; rw [b.normed_neg]; ring]
    exact integral_neg _
  linarith
/-- Non-vacuity of `IsAdmissibleSmoothMin` via `lemma_prop_F`. -/
theorem exists_admissibleSmoothMin : ∃ F : ℝ → ℝ, IsAdmissibleSmoothMin F := by
  obtain ⟨φ, hφ⟩ := exists_centeredMollifier
  exact ⟨refSmoothMin φ, lemma_prop_F hφ⟩
private lemma integral_eq_Icc_of_support_Ioo {g : ℝ → ℝ} (hg : Function.support g ⊆ Ioo (-1) 1) :
    ∫ x : ℝ, g x = ∫ x in (-1 : ℝ)..1, g x := by
  have hset : ∫ x in Ioc (-1 : ℝ) 1, g x = ∫ x : ℝ, g x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.1 fun hm ↦ hx ⟨(hg hm).1, (hg hm).2.le⟩
  rw [intervalIntegral.integral_of_le (by norm_num), hset]

/-- Given an admissible smooth minimum $F$, $\varphi := -F''$ is a centered standard mollifier. -/
theorem isCenteredMollifier_neg_deriv_deriv {F : ℝ → ℝ} (hF : IsAdmissibleSmoothMin F) :
    IsCenteredMollifier (fun x : ℝ ↦ -deriv (deriv F) x) := by
  rcases (isAdmissibleSmoothMin_iff F).1 hF with
    ⟨hF_cd, hF_neg, hF'_neg, hF_pos, hF'_pos, hF''_nonpos, hF''_supp⟩
  have hF1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := (contDiff_infty_iff_deriv.1 hF_cd).2
  have hF2_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv F)) := (contDiff_infty_iff_deriv.1 hF1_cd).2
  have hF''_int : IntervalIntegrable (deriv (deriv F)) volume (-1) 1 :=
    hF2_cd.continuous.intervalIntegrable (-1) 1
  have hF'_diff : ∀ y ∈ [[-1, (1 : ℝ)]], HasDerivAt (deriv F) (deriv (deriv F) y) y := fun y _ ↦
    (hF1_cd.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [isCenteredMollifier_iff, isStandardMollifier_iff]
  refine ⟨⟨hF2_cd.neg, fun x ↦ neg_nonneg.2 (hF''_nonpos x), fun x hx ↦ ?_, ?_⟩, ?_⟩
  · rw [Function.mem_support, neg_ne_zero] at hx; exact hF''_supp (Function.mem_support.2 hx)
  · rw [integral_eq_Icc_of_support_Ioo (g := fun x ↦ -deriv (deriv F) x) fun x hx ↦ by
        rw [Function.mem_support, neg_ne_zero] at hx; exact hF''_supp (Function.mem_support.2 hx),
      intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hF'_diff hF''_int, hF'_pos, hF'_neg]; norm_num
  · have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun y _ ↦ hasDerivAt_id y) hF'_diff intervalIntegrable_const hF''_int
    dsimp only [id_eq] at hibp
    have hftc : ∫ y in (-1 : ℝ)..1, (1 : ℝ) * deriv F y = F 1 - F (-1) := by
      simp_rw [one_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ ↦ (hF_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
        (hF1_cd.continuous.intervalIntegrable (-1) 1)
    rw [integral_eq_Icc_of_support_Ioo (g := fun y ↦ y * (-deriv (deriv F) y)) fun y hy ↦
        hF''_supp (Function.mem_support.2 fun h0 ↦ by simp [h0] at hy),
      show (fun y : ℝ ↦ y * (-deriv (deriv F) y)) = fun y ↦ -(y * deriv (deriv F) y) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_neg, hibp, hftc, hF'_pos, hF'_neg, hF_pos, hF_neg]; norm_num

/-- **Reversibility theorem** (`thm:reversibility`, `JMFM_resubmission.tex:1526–1541`):
given any admissible smooth
minimum $F$, $\varphi := -F''$ is a centered standard mollifier whose rescaled smoothing matches
$F_\varepsilon(x) = \varepsilon F(x / \varepsilon)$ and $\min_\varepsilon$. -/
theorem reversibility {F : ℝ → ℝ} (hF : IsAdmissibleSmoothMin F) :
    let φ : ℝ → ℝ := fun x ↦ -deriv (deriv F) x
    IsCenteredMollifier φ ∧ (∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ, FEps φ ε x = ε * F (x / ε)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ,
      minEps φ ε x = if x ≤ -ε then x else if x < ε then ε * F (x / ε) else 0) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ, minEps φ ε x = ε * F (x / ε)) := by
  intro φ
  have hφ := isCenteredMollifier_neg_deriv_deriv hF
  rcases (isAdmissibleSmoothMin_iff F).1 hF with ⟨hF_cd, hF_neg, hF'_neg, hF_pos, hF'_pos, _, _⟩
  have hFEps : ∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ, FEps φ ε x = ε * F (x / ε) := fun {ε} hε x ↦ by
    rw [FEps_rescale_eq φ hε x,
      ← eq_FEps_of_prop_F (hF_cd.of_le (by simp)) hF_neg hF'_neg hF_pos hF'_pos (x / ε)]
  exact ⟨hφ, hFEps, fun {ε} hε x ↦ by rw [minEps_eq_ite hφ hε x, hFEps hε x],
    fun {ε} hε x ↦ by rw [minEps_eq_FEps_of_centered hφ hε x, hFEps hε x]⟩

end Papers.arxiv_2301_07611
